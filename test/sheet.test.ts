import test from "node:test"
import assert from "node:assert/strict"
import {
  MAX_SAFE_INT,
  MIN_SAFE_INT,
  evalFromScratch,
  evalFromScratchDetail,
  numVal,
} from "../src/index.js"
import {
  DEFAULT_GRID_BOUNDS,
  applySheetPlan,
  cellKey,
  colToLetters,
  collectStaticRefs,
  createSheet,
  deleteCols,
  deleteRows,
  deserializeSheet,
  fillRange,
  formatCellInput,
  getCellContent,
  insertCols,
  insertRows,
  lettersToCol,
  parseCellAddress,
  parseCellInput,
  parseCellKey,
  parseFormula,
  planFill,
  planSetCell,
  planStructuralEdit,
  printFormula,
  readCell,
  reloadSheet,
  serializeSheet,
  setCell,
  setCells,
  type CellCoord,
  type CellRef,
  type FormulaExpr,
  type GridBounds,
  type RangeRef,
  type SheetState,
  type StructuralOp,
  type SumArg,
} from "../src/sheet.js"

function mustOk<T extends { ok: boolean }>(res: T, label: string): Extract<T, { ok: true }> {
  if (!res.ok) {
    assert.fail(`${label} failed unexpectedly: ${JSON.stringify(res)}`)
  }
  return res as Extract<T, { ok: true }>
}

function makeRng(seed: number): () => number {
  let s = seed >>> 0
  return () => {
    s = (Math.imul(1664525, s) + 1013904223) >>> 0
    return s >>> 16
  }
}

// ═══════════════════════════════════════════════════════════════════════════
// 1. A1 Column / Address Bijection & Parse/Print Round Trips
// ═══════════════════════════════════════════════════════════════════════════

test("M3 A1 column letters bijection across A..ZZZ (0..18,277)", () => {
  assert.equal(colToLetters(0), "A")
  assert.equal(colToLetters(25), "Z")
  assert.equal(colToLetters(26), "AA")
  assert.equal(colToLetters(51), "AZ")
  assert.equal(colToLetters(52), "BA")
  assert.equal(colToLetters(701), "ZZ")
  assert.equal(colToLetters(702), "AAA")
  assert.equal(colToLetters(18_277), "ZZZ")

  for (let c = 0; c < 18_278; c++) {
    const letters = colToLetters(c)
    assert.equal(lettersToCol(letters), c)
    assert.equal(lettersToCol(letters.toLowerCase()), c)
  }
  assert.equal(lettersToCol(""), -1)
  assert.equal(lettersToCol("A1"), -1)
  assert.equal(lettersToCol("AAAA"), -1)

  assert.deepEqual(parseCellKey("A1"), { row: 0, col: 0 })
  assert.deepEqual(parseCellKey("AA12"), { row: 11, col: 26 })
  assert.equal(parseCellKey("a1"), null)
  assert.equal(parseCellKey("A0"), null)
  assert.equal(parseCellKey("A01"), null)
  assert.equal(parseCellKey("$A$1"), null)
  assert.deepEqual(parseCellAddress(" b$2 ".replace("$", "")), { row: 1, col: 1 })
})

test("M3 parse/print round-trips on supported formula syntax, mixed refs, precedence, and errors", () => {
  const bounds: GridBounds = { maxRows: 500, maxCols: 18_278, maxRangeCells: 1000 }
  const cases: Array<[string, string]> = [
    ["=A1", "=A1"],
    ["=$a1", "=$A1"],
    ["=a$1", "=A$1"],
    ["=$A$1", "=$A$1"],
    ["=if1 + sum2 + or3", "=IF1 + SUM2 + OR3"],
    ["=1 + 2 + 3", "=1 + 2 + 3"],
    ["=1 + (2 + 3)", "=1 + (2 + 3)"],
    ["=(1 + 2) + 3", "=1 + 2 + 3"],
    ["=A1 + B1 > C1 + D1", "=A1 + B1 > C1 + D1"],
    ["=(A1 > B1) + C1", "=(A1 > B1) + C1"],
    ["=A1 > (B1 > C1)", "=A1 > (B1 > C1)"],
    ["=(A1 > B1) > C1", "=A1 > B1 > C1"],
    ["=-7 + -0 + 9007199254740991 + -9007199254740991", "=-7 + 0 + 9007199254740991 + -9007199254740991"],
    ['="hello ""world"""', '="hello ""world"""'],
    ['=""', '=""'],
    ["=true", "=TRUE"],
    ["=FALSE", "=FALSE"],
    ["=#DIV/0!", "=#DIV/0!"],
    ["=#VALUE!", "=#VALUE!"],
    ["=#REF!", "=#REF!"],
    ["=#NUM!", "=#NUM!"],
    ["=#NAME?", "=#NAME?"],
    ["=#N/A", "=#N/A"],
    ["=if(A1>0, $B$1+1, IFERROR(C$2, 99))", "=IF(A1 > 0, $B$1 + 1, IFERROR(C$2, 99))"],
    ["=sum($A$1:B$3, C1, D2 + 5, #REF!, B2:A1)", "=SUM($A$1:B$3, C1, D2 + 5, #REF!, B2:A1)"],
  ]

  for (const [raw, expectedCanonical] of cases) {
    const p1 = mustOk(parseFormula(raw, bounds), `parseFormula(${raw})`)
    const printed = printFormula(p1.expr)
    assert.equal(printed, expectedCanonical, `canonical print mismatch for ${raw}`)
    const p2 = mustOk(parseFormula(printed, bounds), `reparse(${printed})`)
    assert.deepEqual(p2.expr, p1.expr, `AST round-trip mismatch for ${raw}`)
  }

  // Verify -0 is normalized to +0
  const negZero = mustOk(parseFormula("=-0", bounds), "=-0")
  assert.equal(negZero.expr.tag, "FLit")
  if (negZero.expr.tag === "FLit" && negZero.expr.value.tag === "Num") {
    assert.ok(Object.is(negZero.expr.value.value, 0))
  }

  // Randomized formula AST round-trip fuzzer (500 ASTs)
  const rng = makeRng(202603)
  const errCodes = ["DIV0", "VALUE", "NUM", "NAME", "NA"] as const
  const genRef = (): CellRef => ({
    row: rng() % 30,
    col: rng() % 30,
    absRow: (rng() & 1) === 1,
    absCol: (rng() & 1) === 1,
  })
  const genFormula = (depth: number): FormulaExpr => {
    const roll = rng() % (depth <= 0 ? 5 : 11)
    if (roll === 0) return { tag: "FLit", value: { tag: "Num", value: (rng() % 21) - 10 } }
    if (roll === 1) return { tag: "FLit", value: { tag: "Bool", value: (rng() & 1) === 0 } }
    if (roll === 2) return { tag: "FLit", value: { tag: "Str", value: rng() % 2 === 0 ? 'a"b' : "" } }
    if (roll === 3) return { tag: "FLit", value: { tag: "Err", code: errCodes[rng() % errCodes.length] } }
    if (roll === 4) {
      return rng() % 5 === 0
        ? { tag: "FCellRef", target: { tag: "BrokenRef" } }
        : { tag: "FCellRef", target: { tag: "Valid", ref: genRef() } }
    }
    if (roll === 5) return { tag: "FAdd", left: genFormula(depth - 1), right: genFormula(depth - 1) }
    if (roll === 6) return { tag: "FGreater", left: genFormula(depth - 1), right: genFormula(depth - 1) }
    if (roll === 7) {
      return { tag: "FIf", test: genFormula(depth - 1), yes: genFormula(depth - 1), no: genFormula(depth - 1) }
    }
    if (roll === 8) {
      return { tag: "FIfError", tryExpr: genFormula(depth - 1), fallback: genFormula(depth - 1) }
    }
    const nArgs = 1 + (rng() % 3)
    const args: SumArg[] = []
    for (let k = 0; k < nArgs; k++) {
      if (rng() % 2 === 0) {
        const s = genRef()
        const e: CellRef = {
          row: Math.min(29, s.row + (rng() % 4)),
          col: Math.min(29, s.col + (rng() % 4)),
          absRow: (rng() & 1) === 1,
          absCol: (rng() & 1) === 1,
        }
        args.push({ tag: "SumRange", range: rng() % 3 === 0 ? { start: e, end: s } : { start: s, end: e } })
      } else {
        args.push({ tag: "SumExpr", expr: genFormula(depth - 1) })
      }
    }
    return { tag: "FSum", args }
  }

  for (let i = 0; i < 500; i++) {
    const ast = genFormula(3)
    const printed = printFormula(ast)
    const parsed = mustOk(parseFormula(printed, bounds), `fuzz AST #${i}: ${printed}`)
    assert.deepEqual(parsed.expr, ast, `fuzz AST #${i} mismatch: ${printed}`)
  }
})

test("M3 cell input parse/format round-trips and strict rejection of unsupported inputs", () => {
  const bounds: GridBounds = { maxRows: 100, maxCols: 26, maxRangeCells: 500 }
  const roundTripInputs = [
    "",
    "0",
    "-42",
    String(MAX_SAFE_INT),
    String(MIN_SAFE_INT),
    "TRUE",
    "FALSE",
    "#DIV/0!",
    "#REF!",
    "hello",
    "'=A1",
    "'123",
    "'3.14",
    "'TRUE",
    "'#REF!",
    "'   ",
    "''quoted",
    "=IF($A1 > 0, B$2 + 1, SUM(A1:B2))",
  ]
  for (const raw of roundTripInputs) {
    const p1 = mustOk(parseCellInput(raw, bounds), `parseCellInput(${raw})`)
    const formatted = formatCellInput(p1.content)
    const p2 = mustOk(parseCellInput(formatted, bounds), `reparseCellInput(${formatted})`)
    assert.deepEqual(p2.content, p1.content, `cell input round-trip mismatch for ${raw}`)
  }

  // Reject unsupported/invalid inputs cleanly
  const badFormulas: Array<[string, string]> = [
    ["=3.14", "UNSUPPORTED_NUMBER"],
    ["=1e5", "UNSUPPORTED_NUMBER"],
    ["=9007199254740992", "UNSAFE_NUMBER"],
    ["=-9007199254740992", "UNSAFE_NUMBER"],
    ["=A0", "SYNTAX_ERROR"],
    ["=A01", "SYNTAX_ERROR"],
    ["=A101", "OUT_OF_BOUNDS_REF"],
    ["=AA1", "OUT_OF_BOUNDS_REF"],
    ["=SUM()", "INVALID_ARITY"],
    ["=IF(TRUE, 1)", "INVALID_ARITY"],
    ["=IFERROR(1)", "INVALID_ARITY"],
    ["=INDIRECT(\"A1\")", "UNKNOWN_FUNCTION"],
    ["=SUM(A1:Z25)", "RANGE_LIMIT_EXCEEDED"], // 26 * 25 = 650 > 500
    ["=SUM(A1:Z15, A1:Z15)", "RANGE_LIMIT_EXCEEDED"], // 390 + 390 = 780 > 500
    ["=SUM(A1:B2 + 1)", "SYNTAX_ERROR"],
    ["=A1:B2", "SYNTAX_ERROR"],
    ["=\"unterminated", "SYNTAX_ERROR"],
    [`=${"(".repeat(300)}1${")".repeat(300)}`, "DEPTH_LIMIT_EXCEEDED"],
  ]
  for (const [f, expectedCode] of badFormulas) {
    const res = parseFormula(f, bounds)
    assert.equal(res.ok, false, `expected parseFormula(${f}) to fail`)
    if (!res.ok) assert.equal(res.code, expectedCode, `wrong error code for ${f}`)
  }

  // Reject floats and unsafe integers as scalar cell inputs
  for (const bad of ["3.14", "-0.5", "1e10", "9007199254740992", "-9007199254740992"]) {
    const res = parseCellInput(bad, bounds)
    assert.equal(res.ok, false, `expected parseCellInput(${bad}) to fail`)
  }
})

// ═══════════════════════════════════════════════════════════════════════════
// 2. Fill Binding Bug Across Save & Reload + Mixed References (DESIGN.md §6)
// ═══════════════════════════════════════════════════════════════════════════

test("M3 DESIGN.md §6 fill binding example across save and reload (A1=7, A2=7, B1==A1 -> fill B2 -> reload -> A2=9)", () => {
  let state = createSheet({ maxRows: 20, maxCols: 10, maxRangeCells: 100 })
  state = mustOk(
    setCells(state, [
      { coord: { row: 0, col: 0 }, input: "7" }, // A1 = 7
      { coord: { row: 1, col: 0 }, input: "7" }, // A2 = 7
      { coord: { row: 0, col: 1 }, input: "=A1" }, // B1 = =A1
    ]),
    "init fill example",
  ).state

  // Fill B1 down into B2
  state = mustOk(
    fillRange(state, { row: 0, col: 1 }, { row: 1, col: 1 }, { row: 1, col: 1 }),
    "fill B1 -> B2",
  ).state

  // 1. Check the SOURCE AST binding immediately (not just the value 7!)
  const b2Content = getCellContent(state.sheet, { row: 1, col: 1 })
  assert.equal(formatCellInput(b2Content), "=A2")
  assert.deepEqual(b2Content, {
    tag: "Formula",
    expr: { tag: "FCellRef", target: { tag: "Valid", ref: { row: 1, col: 0, absRow: false, absCol: false } } },
  })
  const b2Before = readCell(state, { row: 1, col: 1 })
  state = b2Before.state
  assert.deepEqual(b2Before.outcome, { tag: "Value", value: numVal(7) })

  // 2. Save to JSON and reload into a brand-new engine with empty memos
  const json = JSON.stringify(serializeSheet(state.sheet))
  const reloaded = mustOk(reloadSheet(JSON.parse(json), state.engine.revision), "reloadSheet")
  let state2 = reloaded.state
  assert.equal(state2.engine.memos.size, 0)
  assert.equal(formatCellInput(getCellContent(state2.sheet, { row: 1, col: 1 })), "=A2")

  // 3. Change A2 to 9 on the reloaded sheet: B2 MUST become 9 while B1 stays 7!
  state2 = mustOk(setCell(state2, { row: 1, col: 0 }, "9"), "set A2 = 9").state
  const rB1 = readCell(state2, { row: 0, col: 1 })
  state2 = rB1.state
  const rB2 = readCell(state2, { row: 1, col: 1 })
  assert.deepEqual(rB1.outcome, { tag: "Value", value: numVal(7) })
  assert.deepEqual(rB2.outcome, { tag: "Value", value: numVal(9) })
})

test("M3 mixed-reference fill table (=A1, =$A1, =A$1, =$A$1), signed directions, overlapping fills, and running SUM", () => {
  let state = createSheet({ maxRows: 20, maxCols: 10, maxRangeCells: 100 })
  // Put distinct values in A1=10, B1=20, A2=30, B2=40
  state = mustOk(
    setCells(state, [
      { coord: { row: 0, col: 0 }, input: "10" },
      { coord: { row: 0, col: 1 }, input: "20" },
      { coord: { row: 1, col: 0 }, input: "30" },
      { coord: { row: 1, col: 1 }, input: "40" },
      // Sources in row 3 (D4..G4? Put them at C1..F1 or row 4)
      { coord: { row: 4, col: 0 }, input: "=A1" }, // A5
      { coord: { row: 4, col: 2 }, input: "=$A1" }, // C5
      { coord: { row: 4, col: 4 }, input: "=A$1" }, // E5
      { coord: { row: 4, col: 6 }, input: "=$A$1" }, // G5
    ]),
    "init mixed refs",
  ).state

  // Fill each source 1 row down and 1 column right
  state = mustOk(fillRange(state, { row: 4, col: 0 }, { row: 5, col: 1 }, { row: 5, col: 1 }), "fill =A1").state
  state = mustOk(fillRange(state, { row: 4, col: 2 }, { row: 5, col: 3 }, { row: 5, col: 3 }), "fill =$A1").state
  state = mustOk(fillRange(state, { row: 4, col: 4 }, { row: 5, col: 5 }, { row: 5, col: 5 }), "fill =A$1").state
  state = mustOk(fillRange(state, { row: 4, col: 6 }, { row: 5, col: 7 }, { row: 5, col: 7 }), "fill =$A$1").state

  assert.equal(formatCellInput(getCellContent(state.sheet, { row: 5, col: 1 })), "=B2")
  assert.equal(formatCellInput(getCellContent(state.sheet, { row: 5, col: 3 })), "=$A2")
  assert.equal(formatCellInput(getCellContent(state.sheet, { row: 5, col: 5 })), "=B$1")
  assert.equal(formatCellInput(getCellContent(state.sheet, { row: 5, col: 7 })), "=$A$1")

  assert.deepEqual(readCell(state, { row: 5, col: 1 }).outcome, { tag: "Value", value: numVal(40) }) // B2
  assert.deepEqual(readCell(state, { row: 5, col: 3 }).outcome, { tag: "Value", value: numVal(30) }) // A2
  assert.deepEqual(readCell(state, { row: 5, col: 5 }).outcome, { tag: "Value", value: numVal(20) }) // B1
  assert.deepEqual(readCell(state, { row: 5, col: 7 }).outcome, { tag: "Value", value: numVal(10) }) // A1

  // Fill UP & LEFT with overlapping target range including the source cell (row 5 col 1 has =B2 -> fill A5:B6)
  state = mustOk(fillRange(state, { row: 5, col: 1 }, { row: 4, col: 0 }, { row: 5, col: 1 }), "fill up-left overlap").state
  assert.equal(formatCellInput(getCellContent(state.sheet, { row: 4, col: 0 })), "=A1") // dRow=-1, dCol=-1
  assert.equal(formatCellInput(getCellContent(state.sheet, { row: 4, col: 1 })), "=B1") // dRow=-1, dCol=0
  assert.equal(formatCellInput(getCellContent(state.sheet, { row: 5, col: 0 })), "=A2") // dRow=0, dCol=-1
  assert.equal(formatCellInput(getCellContent(state.sheet, { row: 5, col: 1 })), "=B2") // dRow=0, dCol=0

  // Out-of-bounds fill (fill A5 = =A1 up to A4? Wait: dRow=-1 from A5 to A4 shifts A1 -> row -1 -> #REF!)
  state = mustOk(fillRange(state, { row: 4, col: 0 }, { row: 3, col: 0 }, { row: 3, col: 0 }), "fill OOB -> #REF!").state
  assert.equal(formatCellInput(getCellContent(state.sheet, { row: 3, col: 0 })), "=#REF!")
  assert.deepEqual(readCell(state, { row: 3, col: 0 }).outcome, {
    tag: "Value",
    value: { tag: "Err", code: "REF" },
  })

  // Running total =SUM($A$1:A1) filled down across rows 0..3 in col 2 (C1:C4)
  state = mustOk(
    setCells(state, [
      { coord: { row: 0, col: 0 }, input: "1" },
      { coord: { row: 1, col: 0 }, input: "2" },
      { coord: { row: 2, col: 0 }, input: "3" },
      { coord: { row: 3, col: 0 }, input: "4" },
      { coord: { row: 0, col: 2 }, input: "=SUM($A$1:A1)" },
    ]),
    "init running sum",
  ).state
  state = mustOk(fillRange(state, { row: 0, col: 2 }, { row: 0, col: 2 }, { row: 3, col: 2 }), "fill running sum").state
  assert.equal(formatCellInput(getCellContent(state.sheet, { row: 0, col: 2 })), "=SUM($A$1:A1)")
  assert.equal(formatCellInput(getCellContent(state.sheet, { row: 1, col: 2 })), "=SUM($A$1:A2)")
  assert.equal(formatCellInput(getCellContent(state.sheet, { row: 2, col: 2 })), "=SUM($A$1:A3)")
  assert.equal(formatCellInput(getCellContent(state.sheet, { row: 3, col: 2 })), "=SUM($A$1:A4)")
  assert.deepEqual(readCell(state, { row: 3, col: 2 }).outcome, { tag: "Value", value: numVal(10) })
})

// ═══════════════════════════════════════════════════════════════════════════
// 3. Independent Physical Labeled-Grid Oracle for Structural Edits
// ═══════════════════════════════════════════════════════════════════════════

interface PhysicalCell {
  readonly tag: string
  readonly kind: "empty" | "value" | "singleRef" | "rangeSum"
  readonly numValue?: number
  readonly targetTag?: string
  readonly absRow?: boolean
  readonly absCol?: boolean
  readonly rangeTags?: readonly string[]
  readonly startAbsRow?: boolean
  readonly startAbsCol?: boolean
  readonly endAbsRow?: boolean
  readonly endAbsCol?: boolean
}

function makePhysicalGrid(rows: number, cols: number): PhysicalCell[][] {
  const g: PhysicalCell[][] = []
  for (let r = 0; r < rows; r++) {
    const row: PhysicalCell[] = []
    for (let c = 0; c < cols; c++) {
      row.push({ tag: `T_${r}_${c}`, kind: "empty" })
    }
    g.push(row)
  }
  return g
}

let globalTagSeq = 0

function applyPhysicalOp(
  grid: PhysicalCell[][],
  op: StructuralOp,
  maxRows: number,
  maxCols: number,
): { ok: true; grid: PhysicalCell[][] } | { ok: false; overflow: boolean } {
  const fresh = (prefix: string): PhysicalCell => ({ tag: `NEW_${prefix}_${globalTagSeq++}`, kind: "empty" })

  if (op.tag === "InsertRows") {
    // Reject if any populated cell would be pushed past maxRows - 1
    for (let r = op.at; r < maxRows; r++) {
      if (r + op.count >= maxRows) {
        for (let c = 0; c < maxCols; c++) {
          if (grid[r][c].kind !== "empty") return { ok: false, overflow: true }
        }
      }
    }
    const next: PhysicalCell[][] = []
    for (let r = 0; r < op.at; r++) next.push(grid[r].slice())
    for (let k = 0; k < op.count; k++) {
      const blankRow: PhysicalCell[] = []
      for (let c = 0; c < maxCols; c++) blankRow.push(fresh("R"))
      next.push(blankRow)
    }
    for (let r = op.at; r < maxRows - op.count; r++) next.push(grid[r].slice())
    return { ok: true, grid: next.slice(0, maxRows) }
  }

  if (op.tag === "DeleteRows") {
    const next: PhysicalCell[][] = []
    for (let r = 0; r < maxRows; r++) {
      if (r >= op.at && r < op.at + op.count) continue
      next.push(grid[r].slice())
    }
    while (next.length < maxRows) {
      const blankRow: PhysicalCell[] = []
      for (let c = 0; c < maxCols; c++) blankRow.push(fresh("DR"))
      next.push(blankRow)
    }
    return { ok: true, grid: next }
  }

  if (op.tag === "InsertCols") {
    for (let r = 0; r < maxRows; r++) {
      for (let c = op.at; c < maxCols; c++) {
        if (c + op.count >= maxCols && grid[r][c].kind !== "empty") {
          return { ok: false, overflow: true }
        }
      }
    }
    const next: PhysicalCell[][] = []
    for (let r = 0; r < maxRows; r++) {
      const row: PhysicalCell[] = []
      for (let c = 0; c < op.at; c++) row.push(grid[r][c])
      for (let k = 0; k < op.count; k++) row.push(fresh("C"))
      for (let c = op.at; c < maxCols - op.count; c++) row.push(grid[r][c])
      next.push(row.slice(0, maxCols))
    }
    return { ok: true, grid: next }
  }

  // DeleteCols
  const next: PhysicalCell[][] = []
  for (let r = 0; r < maxRows; r++) {
    const row: PhysicalCell[] = []
    for (let c = 0; c < maxCols; c++) {
      if (c >= op.at && c < op.at + op.count) continue
      row.push(grid[r][c])
    }
    while (row.length < maxCols) row.push(fresh("DC"))
    next.push(row)
  }
  return { ok: true, grid: next }
}

function findTag(grid: PhysicalCell[][], tag: string): CellCoord | null {
  for (let r = 0; r < grid.length; r++) {
    for (let c = 0; c < grid[r].length; c++) {
      if (grid[r][c].tag === tag) return { row: r, col: c }
    }
  }
  return null
}

test("M3 independent physical labeled-grid oracle across 200 seeded structural edit sequences", () => {
  const MAX_R = 8
  const MAX_C = 8
  const bounds: GridBounds = { maxRows: MAX_R, maxCols: MAX_C, maxRangeCells: 64 }

  for (let seed = 1; seed <= 200; seed++) {
    const rng = makeRng(seed * 7919)
    let grid = makePhysicalGrid(MAX_R, MAX_C)
    let state = createSheet(bounds)

    // Populate 6..10 cells with values, single refs (all $ flag combos), and ranges (including reversed!)
    const edits: Array<{ coord: CellCoord; input: string }> = []
    const used = new Set<string>()
    const pickUnused = (): CellCoord => {
      for (let tries = 0; tries < 50; tries++) {
        const r = rng() % MAX_R
        const c = rng() % MAX_C
        const k = `${r},${c}`
        if (!used.has(k)) {
          used.add(k)
          return { row: r, col: c }
        }
      }
      throw new Error("exhausted")
    }

    // 4 numeric value cells
    const valCoords: CellCoord[] = []
    for (let i = 0; i < 4; i++) {
      const coord = pickUnused()
      valCoords.push(coord)
      const val = (rng() % 50) + 1
      grid[coord.row][coord.col] = { tag: grid[coord.row][coord.col].tag, kind: "value", numValue: val }
      edits.push({ coord, input: String(val) })
    }

    // 3 single-ref formula cells with arbitrary $ flags pointing to existing cells (even absolute $A$1!)
    for (let i = 0; i < 3; i++) {
      const coord = pickUnused()
      const target = rng() % 2 === 0 ? valCoords[rng() % valCoords.length] : { row: rng() % MAX_R, col: rng() % MAX_C }
      const absRow = (rng() & 1) === 1
      const absCol = (rng() & 1) === 1
      const refStr = `${absCol ? "$" : ""}${colToLetters(target.col)}${absRow ? "$" : ""}${target.row + 1}`
      grid[coord.row][coord.col] = {
        tag: grid[coord.row][coord.col].tag,
        kind: "singleRef",
        targetTag: grid[target.row][target.col].tag,
        absRow,
        absCol,
      }
      edits.push({ coord, input: `=${refStr}` })
    }

    // 2 range SUM formula cells (with arbitrary $ flags and sometimes reversed corners!)
    for (let i = 0; i < 2; i++) {
      const coord = pickUnused()
      const r1 = rng() % MAX_R
      const r2 = rng() % MAX_R
      const c1 = rng() % MAX_C
      const c2 = rng() % MAX_C
      const sAbsR = (rng() & 1) === 1
      const sAbsC = (rng() & 1) === 1
      const eAbsR = (rng() & 1) === 1
      const eAbsC = (rng() & 1) === 1
      const tags: string[] = []
      for (let r = Math.min(r1, r2); r <= Math.max(r1, r2); r++) {
        for (let c = Math.min(c1, c2); c <= Math.max(c1, c2); c++) {
          tags.push(grid[r][c].tag)
        }
      }
      const startStr = `${sAbsC ? "$" : ""}${colToLetters(c1)}${sAbsR ? "$" : ""}${r1 + 1}`
      const endStr = `${eAbsC ? "$" : ""}${colToLetters(c2)}${eAbsR ? "$" : ""}${r2 + 1}`
      grid[coord.row][coord.col] = {
        tag: grid[coord.row][coord.col].tag,
        kind: "rangeSum",
        rangeTags: tags,
        startAbsRow: sAbsR,
        startAbsCol: sAbsC,
        endAbsRow: eAbsR,
        endAbsCol: eAbsC,
      }
      edits.push({ coord, input: `=SUM(${startStr}:${endStr})` })
    }

    state = mustOk(setCells(state, edits), `seed=${seed} init`).state

    // Apply 6 sequential structural operations (insert/delete rows/cols)
    for (let step = 0; step < 6; step++) {
      const kind = rng() % 4
      let op: StructuralOp
      if (kind === 0) {
        const at = rng() % (MAX_R + 1)
        const count = 1 + (rng() % 3)
        op = { tag: "InsertRows", at, count }
      } else if (kind === 1) {
        const at = rng() % MAX_R
        const count = 1 + (rng() % (MAX_R - at))
        op = { tag: "DeleteRows", at, count }
      } else if (kind === 2) {
        const at = rng() % (MAX_C + 1)
        const count = 1 + (rng() % 3)
        op = { tag: "InsertCols", at, count }
      } else {
        const at = rng() % MAX_C
        const count = 1 + (rng() % (MAX_C - at))
        op = { tag: "DeleteCols", at, count }
      }

      const physRes = applyPhysicalOp(grid, op, MAX_R, MAX_C)
      const planRes = planStructuralEdit(state.sheet, op)

      assert.equal(
        planRes.ok,
        physRes.ok,
        `seed=${seed} step=${step} ${JSON.stringify(op)}: accept/reject mismatch (sheet=${planRes.ok}, phys=${physRes.ok})`,
      )

      if (!physRes.ok) {
        if (!planRes.ok) assert.equal(planRes.code, "GRID_OVERFLOW")
        continue
      }

      grid = physRes.grid
      const applied =
        op.tag === "InsertRows"
          ? insertRows(state, op.at, op.count)
          : op.tag === "DeleteRows"
            ? deleteRows(state, op.at, op.count)
            : op.tag === "InsertCols"
              ? insertCols(state, op.at, op.count)
              : deleteCols(state, op.at, op.count)
      const okApplied = mustOk(applied, `seed=${seed} step=${step} apply`)
      assert.equal(okApplied.requiresReset, true)
      assert.equal(okApplied.state.engine.memos.size, 0, "structural edit must clear memos")
      state = okApplied.state

      // Compare EVERY cell in the sheet against the physical labeled grid!
      for (let r = 0; r < MAX_R; r++) {
        for (let c = 0; c < MAX_C; c++) {
          const phys = grid[r][c]
          const content = getCellContent(state.sheet, { row: r, col: c })
          if (phys.kind === "empty") {
            assert.equal(content.tag, "Blank", `seed=${seed} step=${step} (${r},${c}) expected Blank`)
          } else if (phys.kind === "value") {
            assert.deepEqual(content, { tag: "Literal", value: numVal(phys.numValue!) })
          } else if (phys.kind === "singleRef") {
            assert.equal(content.tag, "Formula")
            if (content.tag !== "Formula" || content.expr.tag !== "FCellRef") assert.fail("expected FCellRef")
            const movedTarget = findTag(grid, phys.targetTag!)
            if (movedTarget === null) {
              assert.equal(content.expr.target.tag, "BrokenRef", `seed=${seed} step=${step} deleted target must be #REF!`)
            } else {
              assert.equal(content.expr.target.tag, "Valid", `seed=${seed} step=${step} surviving target must remain Valid`)
              if (content.expr.target.tag === "Valid") {
                assert.equal(content.expr.target.ref.row, movedTarget.row)
                assert.equal(content.expr.target.ref.col, movedTarget.col)
                assert.equal(content.expr.target.ref.absRow, phys.absRow)
                assert.equal(content.expr.target.ref.absCol, phys.absCol)
              }
            }
          } else if (phys.kind === "rangeSum") {
            assert.equal(content.tag, "Formula")
            if (content.tag !== "Formula" || content.expr.tag !== "FSum" || content.expr.args.length !== 1) {
              assert.fail("expected 1-arg FSum")
            }
            const survivors: CellCoord[] = []
            for (const t of phys.rangeTags!) {
              const found = findTag(grid, t)
              if (found !== null) survivors.push(found)
            }
            const arg = content.expr.args[0]
            if (survivors.length === 0) {
              assert.deepEqual(
                arg,
                { tag: "SumExpr", expr: { tag: "FCellRef", target: { tag: "BrokenRef" } } },
                `seed=${seed} step=${step} fully deleted range must become #REF!`,
              )
            } else {
              const expMinR = Math.min(...survivors.map((p) => p.row))
              const expMaxR = Math.max(...survivors.map((p) => p.row))
              const expMinC = Math.min(...survivors.map((p) => p.col))
              const expMaxC = Math.max(...survivors.map((p) => p.col))
              assert.equal(arg.tag, "SumRange", `seed=${seed} step=${step} surviving range must remain SumRange`)
              if (arg.tag === "SumRange") {
                const rngRef: RangeRef = arg.range
                assert.equal(Math.min(rngRef.start.row, rngRef.end.row), expMinR)
                assert.equal(Math.max(rngRef.start.row, rngRef.end.row), expMaxR)
                assert.equal(Math.min(rngRef.start.col, rngRef.end.col), expMinC)
                assert.equal(Math.max(rngRef.start.col, rngRef.end.col), expMaxC)
                assert.equal(rngRef.start.absRow, phys.startAbsRow)
                assert.equal(rngRef.start.absCol, phys.startAbsCol)
                assert.equal(rngRef.end.absRow, phys.endAbsRow)
                assert.equal(rngRef.end.absCol, phys.endAbsCol)
                // Update rangeTags to the new rectangle's physical cells (which now include
                // any newly inserted interior rows/columns for subsequent structural edits).
                const nextTags: string[] = []
                for (let rr = expMinR; rr <= expMaxR; rr++) {
                  for (let cc = expMinC; cc <= expMaxC; cc++) {
                    nextTags.push(grid[rr][cc].tag)
                  }
                }
                grid[r][c] = { ...phys, rangeTags: nextTags }
              }
            }
          }
        }
      }

      // Also verify every populated cell evaluates identically to evalFromScratch!
      for (const [k] of state.sheet.cells) {
        const coord = parseCellKey(k)!
        const r = readCell(state, coord)
        state = r.state
        assert.deepEqual(r.outcome, evalFromScratch(state.engine.program, k))
      }
    }
  }
})

// ═══════════════════════════════════════════════════════════════════════════
// 4. Strict Bounded SUM Semantics & Row-Major Read Order (DESIGN.md §6)
// ═══════════════════════════════════════════════════════════════════════════

test("M3 strict bounded SUM: row-major order, skips blanks, rejects text/bool, stops on first error, checked overflow", () => {
  const bounds: GridBounds = { maxRows: 50, maxCols: 10, maxRangeCells: 20 }
  let state = createSheet(bounds)

  // 1. All blanks -> 0
  state = mustOk(setCell(state, { row: 0, col: 2 }, "=SUM(A1:B2)"), "blank sum").state
  assert.deepEqual(readCell(state, { row: 0, col: 2 }).outcome, { tag: "Value", value: numVal(0) })
  assert.deepEqual(evalFromScratchDetail(state.engine.program, "C1").reads, ["A1", "B1", "A2", "B2"])

  // 2. Mixed blanks & integers in 2x2 range -> exact sum, row-major reads [A1, B1, A2, B2]
  state = mustOk(
    setCells(state, [
      { coord: { row: 0, col: 0 }, input: "10" }, // A1
      // B1 stays blank
      { coord: { row: 1, col: 0 }, input: "25" }, // A2
      { coord: { row: 1, col: 1 }, input: "-5" }, // B2
    ]),
    "populate sum range",
  ).state
  assert.deepEqual(readCell(state, { row: 0, col: 2 }).outcome, { tag: "Value", value: numVal(30) })

  // 3. Text cell inside range -> Err(VALUE) (intentional strict v0.1 policy) AND stops BEFORE later cycle!
  state = mustOk(
    setCells(state, [
      { coord: { row: 0, col: 1 }, input: "hello" }, // B1 = Str("hello")
      { coord: { row: 1, col: 1 }, input: "=B2" }, // B2 = self-cycle!
    ]),
    "text before cycle",
  ).state
  assert.deepEqual(readCell(state, { row: 0, col: 2 }).outcome, {
    tag: "Value",
    value: { tag: "Err", code: "VALUE" },
  })
  // Stopped on B1: did NOT read A2 or B2!
  assert.deepEqual(evalFromScratchDetail(state.engine.program, "C1").reads, ["A1", "B1"])

  // 4. Boolean inside range -> Err(VALUE) and stops immediately
  state = mustOk(setCell(state, { row: 0, col: 1 }, "TRUE"), "bool in range").state
  assert.deepEqual(readCell(state, { row: 0, col: 2 }).outcome, {
    tag: "Value",
    value: { tag: "Err", code: "VALUE" },
  })
  assert.deepEqual(evalFromScratchDetail(state.engine.program, "C1").reads, ["A1", "B1"])

  // 5. Ordinary error (#DIV/0!) propagates and stops before later text or cycle
  state = mustOk(
    setCells(state, [
      { coord: { row: 0, col: 0 }, input: "#DIV/0!" }, // A1
      { coord: { row: 0, col: 1 }, input: "hello" }, // B1
    ]),
    "div0 before text",
  ).state
  assert.deepEqual(readCell(state, { row: 0, col: 2 }).outcome, {
    tag: "Value",
    value: { tag: "Err", code: "DIV0" },
  })
  assert.deepEqual(evalFromScratchDetail(state.engine.program, "C1").reads, ["A1"])

  // 6. Checked addition overflow stops before later cycle
  state = mustOk(
    setCells(state, [
      { coord: { row: 0, col: 0 }, input: String(MAX_SAFE_INT) }, // A1
      { coord: { row: 0, col: 1 }, input: "1" }, // B1 -> overflow!
      { coord: { row: 1, col: 0 }, input: "=A2" }, // A2 = cycle
    ]),
    "overflow before cycle",
  ).state
  assert.deepEqual(readCell(state, { row: 0, col: 2 }).outcome, {
    tag: "Value",
    value: { tag: "Err", code: "NUM" },
  })
  assert.deepEqual(evalFromScratchDetail(state.engine.program, "C1").reads, ["A1", "B1"])

  // 7. Demanded cycle inside SUM is uncatchable even inside IFERROR
  state = mustOk(
    setCells(state, [
      { coord: { row: 0, col: 0 }, input: "1" },
      { coord: { row: 0, col: 1 }, input: "2" },
      { coord: { row: 0, col: 3 }, input: "=IFERROR(SUM(A1:B2), 99)" }, // D1
    ]),
    "cycle in sum inside iferror",
  ).state
  assert.deepEqual(readCell(state, { row: 0, col: 3 }).outcome, { tag: "Cycle" })

  // 8. Interior row insertion expands SUM range and includes newly populated interior row;
  //    inserting rows that would exceed maxRangeCells (20) is rejected cleanly!
  let s2 = createSheet(bounds)
  s2 = mustOk(
    setCells(s2, [
      { coord: { row: 0, col: 0 }, input: "10" }, // A1
      { coord: { row: 1, col: 0 }, input: "20" }, // A2
      { coord: { row: 0, col: 1 }, input: "=SUM(A1:A2)" }, // B1
    ]),
    "init sum expand",
  ).state
  s2 = mustOk(insertRows(s2, 1, 1), "insert interior row").state
  assert.equal(formatCellInput(getCellContent(s2.sheet, { row: 0, col: 1 })), "=SUM(A1:A3)")
  s2 = mustOk(setCell(s2, { row: 1, col: 0 }, "5"), "set new interior A2=5").state
  assert.deepEqual(readCell(s2, { row: 0, col: 1 }).outcome, { tag: "Value", value: numVal(35) })

  // Growing A1:A3 (3 cells) by 18 interior rows -> 21 cells > maxRangeCells=20 -> rejected!
  const tooBig = insertRows(s2, 1, 18)
  assert.equal(tooBig.ok, false)
  if (!tooBig.ok) assert.equal(tooBig.code, "RANGE_LIMIT_EXCEEDED")
})

// ═══════════════════════════════════════════════════════════════════════════
// 5. Opening 5-Node Example Through Sheet Layer + Corrupt Deserialization
// ═══════════════════════════════════════════════════════════════════════════

test("M3 opening 5-node example through sheet layer preserves early cutoff and static refs", () => {
  // A1=S, B1=L, C1=R, D1=C (=IF(A1,B1,C1)), E1=D (=IFERROR(D1,99))
  let state = createSheet(DEFAULT_GRID_BOUNDS)
  state = mustOk(
    setCells(state, [
      { coord: { row: 0, col: 0 }, input: "TRUE" },
      { coord: { row: 0, col: 1 }, input: "7" },
      { coord: { row: 0, col: 2 }, input: "7" },
      { coord: { row: 0, col: 3 }, input: "=IF(A1, B1, C1)" },
      { coord: { row: 0, col: 4 }, input: "=IFERROR(D1, 99)" },
    ]),
    "rev 1",
  ).state

  const d1Content = getCellContent(state.sheet, { row: 0, col: 3 })
  assert.equal(d1Content.tag, "Formula")
  if (d1Content.tag === "Formula") {
    // Static refs list all 3 mentioned cells, while dynamic reads only record 2!
    const staticRefs = mustOk(collectStaticRefs(d1Content.expr, state.sheet.bounds), "staticRefs")
    assert.deepEqual(staticRefs.refs, ["A1", "B1", "C1"])
  }

  let r = readCell(state, { row: 0, col: 4 })
  state = r.state
  assert.deepEqual(r.outcome, { tag: "Value", value: numVal(7) })
  assert.deepEqual(state.engine.memos.get("D1")?.deps, ["A1", "B1"])

  // Rev 2: A1 = FALSE -> D1 recomputes with [A1, C1], E1 does NOT re-execute (early cutoff!)
  state = mustOk(setCell(state, { row: 0, col: 0 }, "FALSE"), "rev 2").state
  r = readCell(state, { row: 0, col: 4 })
  state = r.state
  assert.deepEqual(r.outcome, { tag: "Value", value: numVal(7) })
  assert.deepEqual(state.engine.memos.get("D1")?.deps, ["A1", "C1"])
  assert.equal(r.stats.defsExecuted, 3) // A1 + C1 (first read) + D1; E1 cut off!
  assert.equal(state.engine.memos.get("E1")?.changedAt, 1)
  assert.equal(state.engine.memos.get("E1")?.verifiedAt, 2)

  // Rev 3: C1 = =E1 -> Cycle
  state = mustOk(setCell(state, { row: 0, col: 2 }, "=E1"), "rev 3").state
  r = readCell(state, { row: 0, col: 4 })
  state = r.state
  assert.deepEqual(r.outcome, { tag: "Cycle" })

  // Rev 4: A1 = TRUE -> back to 7
  state = mustOk(setCell(state, { row: 0, col: 0 }, "TRUE"), "rev 4").state
  r = readCell(state, { row: 0, col: 4 })
  state = r.state
  assert.deepEqual(r.outcome, { tag: "Value", value: numVal(7) })

  // Rev 5: B1 = #DIV/0! -> E1 catches ordinary error -> 99
  state = mustOk(setCell(state, { row: 0, col: 1 }, "#DIV/0!"), "rev 5").state
  r = readCell(state, { row: 0, col: 4 })
  assert.deepEqual(r.outcome, { tag: "Value", value: numVal(99) })
})

test("M3 serialization rejects corrupt payloads and preserves full AST across round-trip", () => {
  assert.equal(deserializeSheet(null).ok, false)
  assert.equal(deserializeSheet({ version: 2, bounds: DEFAULT_GRID_BOUNDS, cells: {} }).ok, false)
  assert.equal(deserializeSheet({ version: 1, bounds: { maxRows: 0, maxCols: 5, maxRangeCells: 10 }, cells: {} }).ok, false)
  assert.equal(
    deserializeSheet({
      version: 1,
      bounds: { maxRows: 5, maxCols: 5, maxRangeCells: 10 },
      cells: { A6: { tag: "Literal", value: { tag: "Num", value: 1 } } },
    }).ok,
    false,
  )
  assert.equal(
    deserializeSheet({
      version: 1,
      bounds: { maxRows: 5, maxCols: 5, maxRangeCells: 10 },
      cells: { a1: { tag: "Literal", value: { tag: "Num", value: 1 } } },
    }).ok,
    false,
  )
  assert.equal(
    deserializeSheet({
      version: 1,
      bounds: { maxRows: 5, maxCols: 5, maxRangeCells: 10 },
      cells: { A1: { tag: "Literal", value: { tag: "Num", value: 3.14 } } },
    }).ok,
    false,
  )
  assert.equal(
    reloadSheet({ version: 1, bounds: DEFAULT_GRID_BOUNDS, cells: {} }, -1).ok,
    false,
  )

  // Verify fill range limit check before expanding huge fill target
  const smallSheet = createSheet({ maxRows: 100, maxCols: 100, maxRangeCells: 50 }).sheet
  const hugeFill = planFill(smallSheet, { row: 0, col: 0 }, { row: 0, col: 0 }, { row: 10, col: 10 })
  assert.equal(hugeFill.ok, false)
  if (!hugeFill.ok) assert.equal(hugeFill.code, "RANGE_LIMIT_EXCEEDED")

  // Verify programmatic FormulaExpr validation catches unsafe numbers & empty SUM at planner boundary
  const badProg1 = setCell(createSheet(DEFAULT_GRID_BOUNDS), { row: 0, col: 0 }, {
    tag: "Formula",
    expr: { tag: "FLit", value: { tag: "Num", value: 1.5 } },
  })
  assert.equal(badProg1.ok, false)
  if (!badProg1.ok) assert.equal(badProg1.code, "UNSAFE_NUMBER")

  const badProg2 = setCell(createSheet(DEFAULT_GRID_BOUNDS), { row: 0, col: 0 }, {
    tag: "Formula",
    expr: { tag: "FSum", args: [] },
  })
  assert.equal(badProg2.ok, false)
  if (!badProg2.ok) assert.equal(badProg2.code, "INVALID_ARITY")
})

test("M3 P1 regression: parser, validator, fill, structural rewrite, and reload agree on MAX_FORMULA_DEPTH", () => {
  const bounds: GridBounds = { maxRows: 20, maxCols: 10, maxRangeCells: 100 }

  // 1. 258 chained ones (AST depth 257 > 256) MUST be rejected at parse time (never create an unloadable workbook!)
  const ones258 = `=${Array.from({ length: 258 }, () => "1").join("+")}`
  const reject258 = parseFormula(ones258, bounds)
  assert.equal(reject258.ok, false)
  if (!reject258.ok) assert.equal(reject258.code, "DEPTH_LIMIT_EXCEEDED")

  // 2. 257 chained ones (AST depth 256 == MAX_FORMULA_DEPTH) parses, evaluates to 257, saves, and reloads cleanly!
  const ones257 = `=${Array.from({ length: 257 }, () => "1").join("+")}`
  let s1 = mustOk(setCell(createSheet(bounds), { row: 0, col: 0 }, ones257), "257 ones").state
  assert.deepEqual(readCell(s1, { row: 0, col: 0 }).outcome, { tag: "Value", value: numVal(257) })
  const r1 = mustOk(reloadSheet(JSON.parse(JSON.stringify(serializeSheet(s1.sheet))), s1.engine.revision), "reload 257 ones")
  assert.deepEqual(readCell(r1.state, { row: 0, col: 0 }).outcome, { tag: "Value", value: numVal(257) })

  // 3. Depth-256 formula wrapping SUM(A1:A2) (255 nested IFERRORs -> SUM at depth 255 -> leaf at 256)
  //    MUST remain reloadable after BOTH out-of-bounds fill AND row deletion turning SUM(A1:A2) into SUM(#REF!)!
  const wrapDepth255 = (inner: string): string =>
    `=${"IFERROR(".repeat(255)}${inner}${", 0)".repeat(255)}`
  const deepSum = wrapDepth255("SUM(A1:A2)")
  let s2 = mustOk(
    setCells(createSheet(bounds), [
      { coord: { row: 0, col: 0 }, input: "10" },
      { coord: { row: 1, col: 0 }, input: "20" },
      { coord: { row: 3, col: 1 }, input: deepSum }, // B4
    ]),
    "deep SUM at exact depth 256",
  ).state
  assert.deepEqual(readCell(s2, { row: 3, col: 1 }).outcome, { tag: "Value", value: numVal(30) })
  mustOk(reloadSheet(JSON.parse(JSON.stringify(serializeSheet(s2.sheet))), s2.engine.revision), "reload before edits")

  // 3a. Fill up by 1 row (B4 -> B3) shifts A1:A2 -> row -1 -> SUM(#REF!), MUST still save and reload!
  const sFill = mustOk(fillRange(s2, { row: 3, col: 1 }, { row: 2, col: 1 }, { row: 2, col: 1 }), "fill deep SUM OOB").state
  const reloadedFill = mustOk(
    reloadSheet(JSON.parse(JSON.stringify(serializeSheet(sFill.sheet))), sFill.engine.revision),
    "reload deep SUM after OOB fill",
  )
  assert.deepEqual(readCell(reloadedFill.state, { row: 2, col: 1 }).outcome, { tag: "Value", value: numVal(0) })

  // 3b. Delete rows 1..2 turns SUM(A1:A2) into SUM(#REF!), MUST still save and reload!
  const sDel = mustOk(deleteRows(s2, 0, 2), "delete rows of deep SUM").state
  const reloadedDel = mustOk(
    reloadSheet(JSON.parse(JSON.stringify(serializeSheet(sDel.sheet))), sDel.engine.revision),
    "reload deep SUM after row delete",
  )
  assert.deepEqual(readCell(reloadedDel.state, { row: 1, col: 1 }).outcome, { tag: "Value", value: numVal(0) })

  // 4. Depth-257 formula wrapping SUM(A1:A2) (256 nested IFERRORs -> leaf at 257) is rejected upfront!
  const tooDeepSum = `=${"IFERROR(".repeat(256)}SUM(A1:A2)${", 0)".repeat(256)}`
  const rejectDeep = parseFormula(tooDeepSum, bounds)
  assert.equal(rejectDeep.ok, false)
  if (!rejectDeep.ok) assert.equal(rejectDeep.code, "DEPTH_LIMIT_EXCEEDED")
})

test("M3 P2 regression: wide SUM with 5,000 and 50,000 scalar arguments fills, rewrites, saves, and evaluates without stack overflow", () => {
  const bounds: GridBounds = { maxRows: 20, maxCols: 10, maxRangeCells: 100 }

  // 5,000 scalar arguments: evaluate, fill, deleteRows, save/reload
  const args5k = Array.from({ length: 5_000 }, (_, i) => (i === 0 ? "A1" : "1")).join(",")
  let s = mustOk(
    setCells(createSheet(bounds), [
      { coord: { row: 0, col: 0 }, input: "10" },
      { coord: { row: 1, col: 0 }, input: "20" },
      { coord: { row: 0, col: 1 }, input: `=SUM(${args5k})` }, // B1
    ]),
    "set 5k-arg SUM",
  ).state
  assert.deepEqual(readCell(s, { row: 0, col: 1 }).outcome, { tag: "Value", value: numVal(5009) })

  // Fill B1 -> B2 (previously overflowed JS stack in fillSumArgs!)
  s = mustOk(fillRange(s, { row: 0, col: 1 }, { row: 1, col: 1 }, { row: 1, col: 1 }), "fill 5k-arg SUM").state
  assert.deepEqual(readCell(s, { row: 1, col: 1 }).outcome, { tag: "Value", value: numVal(5019) })

  // Structural insertRows on 5k-arg SUM
  s = mustOk(insertRows(s, 0, 1), "insertRows on 5k-arg SUM").state
  assert.deepEqual(readCell(s, { row: 2, col: 1 }).outcome, { tag: "Value", value: numVal(5019) })

  // Save and reload 5k-arg SUM
  const r5k = mustOk(reloadSheet(JSON.parse(JSON.stringify(serializeSheet(s.sheet))), s.engine.revision), "reload 5k-arg SUM")
  assert.deepEqual(readCell(r5k.state, { row: 2, col: 1 }).outcome, { tag: "Value", value: numVal(5019) })

  // 50,000 scalar arguments: fill + structural edit + evaluate
  const args50k = Array.from({ length: 50_000 }, () => "1").join(",")
  let s50 = mustOk(setCell(createSheet(bounds), { row: 0, col: 0 }, `=SUM(${args50k})`), "set 50k-arg SUM").state
  s50 = mustOk(fillRange(s50, { row: 0, col: 0 }, { row: 1, col: 0 }, { row: 1, col: 0 }), "fill 50k-arg SUM").state
  assert.deepEqual(readCell(s50, { row: 1, col: 0 }).outcome, { tag: "Value", value: numVal(50_000) })
})

test("M3 stale plan guard rejects applying an edit plan prepared against an older sheet snapshot", () => {
  const s0 = createSheet(DEFAULT_GRID_BOUNDS)
  const stalePlan = planSetCell(s0.sheet, { row: 0, col: 0 }, "1")
  assert.equal(stalePlan.ok, true)

  // Advance s0 -> s1 with a different edit
  const s1 = mustOk(setCell(s0, { row: 0, col: 1 }, "2"), "advance to s1").state
  const staleApply = applySheetPlan(s1, stalePlan)
  assert.equal(staleApply.ok, false)
  if (!staleApply.ok) assert.equal(staleApply.code, "STALE_PLAN")
})
