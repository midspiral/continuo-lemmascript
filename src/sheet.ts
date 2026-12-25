/**
 * Spreadsheet Translation Layer (`continuo-lemmascript/sheet`, M3).
 *
 * Owns source formulas, A1 coordinates, parsing, canonical printing, single-source
 * fill planning, structural row/column insert/delete planning, bounded strict `SUM`
 * compilation into verified `continuo` engine expressions, and lossless source-AST
 * serialization (DESIGN.md §§2, 6).
 *
 * Delegates all coordinate, fill, and structural rewrite arithmetic to the
 * LemmaScript/Dafny-verified `src/sheet_core.ts` module (`proofs/sheet_laws.dfy`).
 */

import {
  MAX_REVISION,
  MAX_SAFE_INT,
  MIN_SAFE_INT,
  applyBatchFast,
  createEngine,
  getNodeFast,
  isSafeInt,
  resetProgramFast,
  zeroStats,
  type BatchUpdate,
  type EngineState,
  type ErrorCode,
  type Expr,
  type GetResult,
  type NodeId,
  type Outcome,
  type ReadStats,
  type Revision,
  type Value,
} from "./continuo.js"

import {
  cellRefInBounds,
  fillAxis,
  fillCellRef,
  fillFormula,
  fillRangeRef,
  fillSumArg,
  formulaRangesWithinLimit,
  formulaRefsInBounds,
  inBounds,
  mapRangeAxisDelete,
  mapRangeAxisInsert,
  moveAxisDelete,
  moveAxisInsert,
  moveCoordStruct,
  rangeCellCount,
  rangeMaxCol,
  rangeMaxRow,
  rangeMinCol,
  rangeMinRow,
  rangeRefInBounds,
  rewriteCellRefStruct,
  rewriteFormulaStruct,
  rewriteRangeRefStruct,
  rewriteSumArgStruct,
  structuralOpValid,
  sumArgInBounds,
  sumArgWithinLimit,
  type AxisSpanTarget,
  type CellCoord,
  type CellRef,
  type CellRefTarget,
  type CoordTarget,
  type FormulaExpr,
  type RangeRef,
  type RangeRefTarget,
  type SheetErrorCode,
  type SheetValue,
  type StructuralOp,
  type SumArg,
} from "./sheet_core.js"

export {
  cellRefInBounds,
  fillAxis,
  fillCellRef,
  fillFormula,
  fillRangeRef,
  fillSumArg,
  formulaRangesWithinLimit,
  formulaRefsInBounds,
  inBounds,
  mapRangeAxisDelete,
  mapRangeAxisInsert,
  moveAxisDelete,
  moveAxisInsert,
  moveCoordStruct,
  rangeCellCount,
  rangeMaxCol,
  rangeMaxRow,
  rangeMinCol,
  rangeMinRow,
  rangeRefInBounds,
  rewriteCellRefStruct,
  rewriteFormulaStruct,
  rewriteRangeRefStruct,
  rewriteSumArgStruct,
  structuralOpValid,
  sumArgInBounds,
  sumArgWithinLimit,
  type AxisSpanTarget,
  type CellCoord,
  type CellRef,
  type CellRefTarget,
  type CoordTarget,
  type FormulaExpr,
  type RangeRef,
  type RangeRefTarget,
  type SheetErrorCode,
  type SheetValue,
  type StructuralOp,
  type SumArg,
}

// ═══════════════════════════════════════════════════════════════
// Part 1: Grid Limits, Cell Keys, and A1 Notation
// ═══════════════════════════════════════════════════════════════

export type CellKey = NodeId

export interface GridBounds {
  readonly maxRows: number
  readonly maxCols: number
  readonly maxRangeCells: number
}

export const MAX_GRID_ROWS = 100_000
export const MAX_GRID_COLS = 18_278 // A..ZZZ
export const MAX_FORMULA_DEPTH = 256

export const DEFAULT_GRID_BOUNDS: GridBounds = {
  maxRows: 1000,
  maxCols: 26,
  maxRangeCells: 10_000,
}

export function validateGridBounds(bounds: GridBounds): string | null {
  if (!Number.isInteger(bounds.maxRows) || bounds.maxRows < 1 || bounds.maxRows > MAX_GRID_ROWS) {
    return `maxRows must be an integer in [1, ${MAX_GRID_ROWS}]`
  }
  if (!Number.isInteger(bounds.maxCols) || bounds.maxCols < 1 || bounds.maxCols > MAX_GRID_COLS) {
    return `maxCols must be an integer in [1, ${MAX_GRID_COLS}]`
  }
  if (
    !Number.isInteger(bounds.maxRangeCells) ||
    bounds.maxRangeCells < 1 ||
    bounds.maxRangeCells > 100_000
  ) {
    return "maxRangeCells must be an integer in [1, 100000]"
  }
  return null
}

/** Convert 0-based column index to uppercase Excel letters (`0 -> "A"`, `26 -> "AA"`). */
export function colToLetters(col: number): string {
  if (!Number.isInteger(col) || col < 0 || col >= MAX_GRID_COLS) {
    throw new RangeError(`Column index out of range: ${String(col)}`)
  }
  let n = col + 1
  let out = ""
  while (n > 0) {
    const rem = (n - 1) % 26
    out = String.fromCharCode(65 + rem) + out
    n = Math.floor((n - 1) / 26)
  }
  return out
}

/** Parse column letters (`"A" -> 0`, `"AA" -> 26`, case-insensitive). Returns `-1` if invalid. */
export function lettersToCol(letters: string): number {
  if (letters.length === 0 || letters.length > 4) return -1
  let n = 0
  for (let i = 0; i < letters.length; i++) {
    const code = letters.charCodeAt(i)
    let digit: number
    if (code >= 65 && code <= 90) {
      digit = code - 64
    } else if (code >= 97 && code <= 122) {
      digit = code - 96
    } else {
      return -1
    }
    n = n * 26 + digit
  }
  const col = n - 1
  return col >= 0 && col < MAX_GRID_COLS ? col : -1
}

/** Canonical A1 key for `(row, col)` (both 0-based). */
export function cellKey(row: number, col: number): CellKey {
  if (!Number.isInteger(row) || row < 0 || row >= MAX_GRID_ROWS) {
    throw new RangeError(`Row index out of range: ${String(row)}`)
  }
  return `${colToLetters(col)}${row + 1}`
}

/** Parse canonical uppercase A1 key (`"A1"`, `"AA12"`) into 0-based `CellCoord`, or `null`. */
export function parseCellKey(key: string): CellCoord | null {
  const m = /^([A-Z]{1,4})([1-9][0-9]*)$/.exec(key)
  if (!m) return null
  const col = lettersToCol(m[1])
  if (col < 0) return null
  const rowNum = Number(m[2])
  if (!Number.isSafeInteger(rowNum) || rowNum < 1 || rowNum > MAX_GRID_ROWS) return null
  const row = rowNum - 1
  if (cellKey(row, col) !== key) return null
  return { row, col }
}

/** Parse a cell coordinate from either `CellCoord` or A1 string (case-insensitive). */
export function parseCellAddress(address: string, bounds: GridBounds = DEFAULT_GRID_BOUNDS): CellCoord | null {
  const m = /^([A-Za-z]{1,4})([1-9][0-9]*)$/.exec(address.trim())
  if (!m) return null
  const col = lettersToCol(m[1])
  if (col < 0 || col >= bounds.maxCols) return null
  const rowNum = Number(m[2])
  if (!Number.isSafeInteger(rowNum) || rowNum < 1 || rowNum > bounds.maxRows) return null
  return { row: rowNum - 1, col }
}

// ═══════════════════════════════════════════════════════════════
// Part 2: Error Codes, AST Helpers, and Canonical Formula Printer
// ═══════════════════════════════════════════════════════════════

const ERROR_TO_TEXT: Record<ErrorCode, string> = {
  DIV0: "#DIV/0!",
  VALUE: "#VALUE!",
  REF: "#REF!",
  NUM: "#NUM!",
  NAME: "#NAME?",
  NA: "#N/A",
}

const TEXT_TO_ERROR: Record<string, ErrorCode> = {
  "#DIV/0!": "DIV0",
  "#VALUE!": "VALUE",
  "#REF!": "REF",
  "#NUM!": "NUM",
  "#NAME?": "NAME",
  "#N/A": "NA",
}

export function formatErrorCode(code: ErrorCode): string {
  return ERROR_TO_TEXT[code]
}

export function parseErrorCode(text: string): ErrorCode | null {
  return TEXT_TO_ERROR[text.toUpperCase()] ?? null
}

export function printCellRef(ref: CellRef): string {
  return `${ref.absCol ? "$" : ""}${colToLetters(ref.col)}${ref.absRow ? "$" : ""}${ref.row + 1}`
}

export function printRangeRef(range: RangeRef): string {
  return `${printCellRef(range.start)}:${printCellRef(range.end)}`
}

function escapeFormulaString(s: string): string {
  return `"${s.replace(/"/g, '""')}"`
}

function printFormulaInner(expr: FormulaExpr, minPrec: number): string {
  switch (expr.tag) {
    case "FLit": {
      const v = expr.value
      switch (v.tag) {
        case "Num":
          return v.value === 0 ? "0" : String(v.value)
        case "Bool":
          return v.value ? "TRUE" : "FALSE"
        case "Str":
          return escapeFormulaString(v.value)
        case "Err":
          return formatErrorCode(v.code)
        case "Empty":
          return '""'
      }
    }
    case "FCellRef":
      return expr.target.tag === "BrokenRef" ? "#REF!" : printCellRef(expr.target.ref)
    case "FAdd": {
      const prec = 2
      const s = `${printFormulaInner(expr.left, prec)} + ${printFormulaInner(expr.right, prec + 1)}`
      return prec < minPrec ? `(${s})` : s
    }
    case "FGreater": {
      const prec = 1
      const s = `${printFormulaInner(expr.left, prec)} > ${printFormulaInner(expr.right, prec + 1)}`
      return prec < minPrec ? `(${s})` : s
    }
    case "FIf":
      return `IF(${printFormulaInner(expr.test, 1)}, ${printFormulaInner(expr.yes, 1)}, ${printFormulaInner(expr.no, 1)})`
    case "FIfError":
      return `IFERROR(${printFormulaInner(expr.tryExpr, 1)}, ${printFormulaInner(expr.fallback, 1)})`
    case "FSum": {
      const parts = expr.args.map((a) =>
        a.tag === "SumRange" ? printRangeRef(a.range) : printFormulaInner(a.expr, 1),
      )
      return `SUM(${parts.join(", ")})`
    }
  }
}

/** Print a `FormulaExpr` to canonical `=...` spreadsheet syntax (exact round-trip with `parseFormula`). */
export function printFormula(expr: FormulaExpr): string {
  return `=${printFormulaInner(expr, 1)}`
}

// ═══════════════════════════════════════════════════════════════
// Part 3: Formula Parser & Cell Input Parser/Formatter
// ═══════════════════════════════════════════════════════════════

export type ParseErrorCode =
  | "SYNTAX_ERROR"
  | "UNSAFE_NUMBER"
  | "UNSUPPORTED_NUMBER"
  | "OUT_OF_BOUNDS_REF"
  | "RANGE_LIMIT_EXCEEDED"
  | "UNKNOWN_FUNCTION"
  | "INVALID_ARITY"
  | "DEPTH_LIMIT_EXCEEDED"

export type FormulaParseResult =
  | { readonly ok: true; readonly expr: FormulaExpr }
  | { readonly ok: false; readonly code: ParseErrorCode; readonly message: string }

type Token =
  | { tag: "NUM"; value: number; pos: number }
  | { tag: "STR"; value: string; pos: number }
  | { tag: "BOOL"; value: boolean; pos: number }
  | { tag: "ERR"; code: ErrorCode; pos: number }
  | { tag: "CELLREF"; ref: CellRef; pos: number }
  | { tag: "FUNC"; name: string; pos: number }
  | { tag: "PLUS"; pos: number }
  | { tag: "GT"; pos: number }
  | { tag: "LPAREN"; pos: number }
  | { tag: "RPAREN"; pos: number }
  | { tag: "COMMA"; pos: number }
  | { tag: "COLON"; pos: number }
  | { tag: "EOF"; pos: number }

const BIG_MAX_SAFE = BigInt(MAX_SAFE_INT)
const BIG_MIN_SAFE = BigInt(MIN_SAFE_INT)

function isAsciiLetter(ch: string): boolean {
  const c = ch.charCodeAt(0)
  return (c >= 65 && c <= 90) || (c >= 97 && c <= 122)
}

function isAsciiDigit(ch: string): boolean {
  const c = ch.charCodeAt(0)
  return c >= 48 && c <= 57
}

function parseSafeBigIntDigits(raw: string): { ok: true; value: number } | { ok: false; code: ParseErrorCode; message: string } {
  const big = BigInt(raw)
  if (big < BIG_MIN_SAFE || big > BIG_MAX_SAFE) {
    return {
      ok: false,
      code: "UNSAFE_NUMBER",
      message: `Integer outside safe range [${MIN_SAFE_INT}, ${MAX_SAFE_INT}]: ${raw}`,
    }
  }
  const n = Number(big)
  return { ok: true, value: n === 0 ? 0 : n }
}

function tokenizeFormula(
  body: string,
  bounds: GridBounds,
): { ok: true; tokens: Token[] } | { ok: false; code: ParseErrorCode; message: string } {
  const tokens: Token[] = []
  let i = 0
  const len = body.length

  const canStartUnaryMinus = (): boolean => {
    if (tokens.length === 0) return true
    const prev = tokens[tokens.length - 1].tag
    return prev === "PLUS" || prev === "GT" || prev === "LPAREN" || prev === "COMMA"
  }

  while (i < len) {
    const ch = body[i]
    if (ch === " " || ch === "\t" || ch === "\r" || ch === "\n") {
      i++
      continue
    }
    const startPos = i
    if (ch === "+") {
      tokens.push({ tag: "PLUS", pos: startPos })
      i++
      continue
    }
    if (ch === ">") {
      tokens.push({ tag: "GT", pos: startPos })
      i++
      continue
    }
    if (ch === "(") {
      tokens.push({ tag: "LPAREN", pos: startPos })
      i++
      continue
    }
    if (ch === ")") {
      tokens.push({ tag: "RPAREN", pos: startPos })
      i++
      continue
    }
    if (ch === ",") {
      tokens.push({ tag: "COMMA", pos: startPos })
      i++
      continue
    }
    if (ch === ":") {
      tokens.push({ tag: "COLON", pos: startPos })
      i++
      continue
    }
    if (ch === '"') {
      i++
      let str = ""
      let closed = false
      while (i < len) {
        if (body[i] === '"') {
          if (i + 1 < len && body[i + 1] === '"') {
            str += '"'
            i += 2
          } else {
            i++
            closed = true
            break
          }
        } else {
          str += body[i]
          i++
        }
      }
      if (!closed) {
        return { ok: false, code: "SYNTAX_ERROR", message: `Unterminated string literal at position ${startPos}` }
      }
      tokens.push({ tag: "STR", value: str, pos: startPos })
      continue
    }
    if (ch === "#") {
      const rem = body.slice(i)
      const errMatch = /^(#DIV\/0!|#VALUE!|#REF!|#NUM!|#NAME\?|#N\/A)/i.exec(rem)
      if (!errMatch) {
        return { ok: false, code: "SYNTAX_ERROR", message: `Unsupported error literal at position ${startPos}` }
      }
      const code = parseErrorCode(errMatch[1])
      if (!code) {
        return { ok: false, code: "SYNTAX_ERROR", message: `Unsupported error literal at position ${startPos}` }
      }
      tokens.push({ tag: "ERR", code, pos: startPos })
      i += errMatch[1].length
      continue
    }
    if (isAsciiDigit(ch) || (ch === "-" && i + 1 < len && isAsciiDigit(body[i + 1]) && canStartUnaryMinus())) {
      if (ch === "-") i++
      while (i < len && isAsciiDigit(body[i])) i++
      // Reject floating-point or scientific notation explicitly
      if (i < len && (body[i] === "." || body[i] === "e" || body[i] === "E")) {
        return {
          ok: false,
          code: "UNSUPPORTED_NUMBER",
          message: `Non-integer numeric literal at position ${startPos} (v0.1 supports safe integers only)`,
        }
      }
      const raw = body.slice(startPos, i)
      const parsed = parseSafeBigIntDigits(raw)
      if (!parsed.ok) return parsed
      tokens.push({ tag: "NUM", value: parsed.value, pos: startPos })
      continue
    }
    if (ch === "$" || isAsciiLetter(ch)) {
      let absCol = false
      if (ch === "$") {
        absCol = true
        i++
      }
      const colStart = i
      while (i < len && isAsciiLetter(body[i])) i++
      const letters = body.slice(colStart, i)
      if (letters.length === 0) {
        return { ok: false, code: "SYNTAX_ERROR", message: `Expected column letters after '$' at position ${startPos}` }
      }

      // Check for cell reference: absCol, or followed by '$' or digit
      if (absCol || (i < len && (body[i] === "$" || isAsciiDigit(body[i])))) {
        let absRow = false
        if (i < len && body[i] === "$") {
          absRow = true
          i++
        }
        const rowStart = i
        while (i < len && isAsciiDigit(body[i])) i++
        const rowDigits = body.slice(rowStart, i)
        if (rowDigits.length === 0 || rowDigits[0] === "0") {
          return {
            ok: false,
            code: "SYNTAX_ERROR",
            message: `Invalid cell reference '${body.slice(startPos, i)}' at position ${startPos}`,
          }
        }
        // Reject trailing letters attached to a cell reference (e.g. A1B)
        if (i < len && (isAsciiLetter(body[i]) || body[i] === "$" || body[i] === "_")) {
          return {
            ok: false,
            code: "SYNTAX_ERROR",
            message: `Invalid identifier/reference at position ${startPos}`,
          }
        }
        const col = lettersToCol(letters)
        const parsedRow = parseSafeBigIntDigits(rowDigits)
        if (!parsedRow.ok || col < 0 || col >= bounds.maxCols || parsedRow.value < 1 || parsedRow.value > bounds.maxRows) {
          return {
            ok: false,
            code: "OUT_OF_BOUNDS_REF",
            message: `Cell reference '${body.slice(startPos, i)}' is outside grid bounds (${bounds.maxRows}x${bounds.maxCols})`,
          }
        }
        tokens.push({
          tag: "CELLREF",
          ref: { row: parsedRow.value - 1, col, absRow, absCol },
          pos: startPos,
        })
        continue
      }

      // Function call if immediately followed by '(' (allowing optional spaces)
      let look = i
      while (look < len && (body[look] === " " || body[look] === "\t")) look++
      if (look < len && body[look] === "(") {
        tokens.push({ tag: "FUNC", name: letters.toUpperCase(), pos: startPos })
        continue
      }

      const upper = letters.toUpperCase()
      if (upper === "TRUE") {
        tokens.push({ tag: "BOOL", value: true, pos: startPos })
        continue
      }
      if (upper === "FALSE") {
        tokens.push({ tag: "BOOL", value: false, pos: startPos })
        continue
      }
      return {
        ok: false,
        code: "SYNTAX_ERROR",
        message: `Unexpected identifier '${letters}' at position ${startPos}`,
      }
    }
    return {
      ok: false,
      code: "SYNTAX_ERROR",
      message: `Unexpected character '${ch}' at position ${startPos}`,
    }
  }

  tokens.push({ tag: "EOF", pos: len })
  return { ok: true, tokens }
}

/** Count total expanded range cells across a formula AST (checked before expansion). */
export function formulaTotalRangeCells(expr: FormulaExpr): number {
  switch (expr.tag) {
    case "FLit":
    case "FCellRef":
      return 0
    case "FAdd":
    case "FGreater":
      return formulaTotalRangeCells(expr.left) + formulaTotalRangeCells(expr.right)
    case "FIf":
      return (
        formulaTotalRangeCells(expr.test) +
        formulaTotalRangeCells(expr.yes) +
        formulaTotalRangeCells(expr.no)
      )
    case "FIfError":
      return formulaTotalRangeCells(expr.tryExpr) + formulaTotalRangeCells(expr.fallback)
    case "FSum": {
      let total = 0
      for (const a of expr.args) {
        total += a.tag === "SumRange" ? rangeCellCount(a.range) : formulaTotalRangeCells(a.expr)
      }
      return total
    }
  }
}

/**
 * Canonical AST depth matching `FormulaDepth` in `proofs/sheet_laws.dfy`.
 * Leaves (`FLit`, `FCellRef`, `SumRange`) have depth 0; every compound node
 * (`FAdd`, `FGreater`, `FIf`, `FIfError`, `FSum`) adds 1.
 * Iterative (stack-safe) even on unbounded untrusted ASTs.
 */
export function formulaAstDepth(expr: FormulaExpr): number {
  const stack: Array<{ expr: FormulaExpr; depth: number }> = [{ expr, depth: 0 }]
  let maxDepth = 0
  while (stack.length > 0) {
    const item = stack.pop()!
    if (item.depth > maxDepth) maxDepth = item.depth
    const e = item.expr
    switch (e.tag) {
      case "FLit":
      case "FCellRef":
        break
      case "FAdd":
      case "FGreater":
        stack.push({ expr: e.right, depth: item.depth + 1 })
        stack.push({ expr: e.left, depth: item.depth + 1 })
        break
      case "FIf":
        stack.push({ expr: e.no, depth: item.depth + 1 })
        stack.push({ expr: e.yes, depth: item.depth + 1 })
        stack.push({ expr: e.test, depth: item.depth + 1 })
        break
      case "FIfError":
        stack.push({ expr: e.fallback, depth: item.depth + 1 })
        stack.push({ expr: e.tryExpr, depth: item.depth + 1 })
        break
      case "FSum":
        for (let i = 0; i < e.args.length; i++) {
          const a = e.args[i]
          if (a.tag === "SumRange") {
            if (item.depth + 1 > maxDepth) maxDepth = item.depth + 1
          } else {
            stack.push({ expr: a.expr, depth: item.depth + 1 })
          }
        }
        break
    }
  }
  return maxDepth
}

/** Parse a `=...` formula string into a structured `FormulaExpr`. */
export function parseFormula(
  input: string,
  bounds: GridBounds = DEFAULT_GRID_BOUNDS,
): FormulaParseResult {
  if (!input.startsWith("=")) {
    return { ok: false, code: "SYNTAX_ERROR", message: "Formula must start with '='" }
  }
  const tokRes = tokenizeFormula(input.slice(1), bounds)
  if (!tokRes.ok) return tokRes
  const tokens = tokRes.tokens
  let pos = 0

  const peek = (): Token => tokens[pos]
  const next = (): Token => tokens[pos++]

  const parseComparison = (depth: number): FormulaParseResult => {
    if (depth > MAX_FORMULA_DEPTH) {
      return { ok: false, code: "DEPTH_LIMIT_EXCEEDED", message: `Formula exceeds maximum nesting depth (${MAX_FORMULA_DEPTH})` }
    }
    const leftRes = parseAdditive(depth)
    if (!leftRes.ok) return leftRes
    let left = leftRes.expr
    let chain = 0
    while (peek().tag === "GT") {
      next()
      chain++
      if (depth + chain > MAX_FORMULA_DEPTH) {
        return { ok: false, code: "DEPTH_LIMIT_EXCEEDED", message: `Formula exceeds maximum nesting depth (${MAX_FORMULA_DEPTH})` }
      }
      const rightRes = parseAdditive(depth)
      if (!rightRes.ok) return rightRes
      left = { tag: "FGreater", left, right: rightRes.expr }
    }
    return { ok: true, expr: left }
  }

  const parseAdditive = (depth: number): FormulaParseResult => {
    if (depth > MAX_FORMULA_DEPTH) {
      return { ok: false, code: "DEPTH_LIMIT_EXCEEDED", message: `Formula exceeds maximum nesting depth (${MAX_FORMULA_DEPTH})` }
    }
    const leftRes = parsePrimary(depth)
    if (!leftRes.ok) return leftRes
    let left = leftRes.expr
    let chain = 0
    while (peek().tag === "PLUS") {
      next()
      chain++
      if (depth + chain > MAX_FORMULA_DEPTH) {
        return { ok: false, code: "DEPTH_LIMIT_EXCEEDED", message: `Formula exceeds maximum nesting depth (${MAX_FORMULA_DEPTH})` }
      }
      const rightRes = parsePrimary(depth)
      if (!rightRes.ok) return rightRes
      left = { tag: "FAdd", left, right: rightRes.expr }
    }
    return { ok: true, expr: left }
  }

  const parsePrimary = (depth: number): FormulaParseResult => {
    if (depth > MAX_FORMULA_DEPTH) {
      return { ok: false, code: "DEPTH_LIMIT_EXCEEDED", message: `Formula exceeds maximum nesting depth (${MAX_FORMULA_DEPTH})` }
    }
    const tok = peek()
    if (tok.tag === "NUM") {
      next()
      return { ok: true, expr: { tag: "FLit", value: { tag: "Num", value: tok.value } } }
    }
    if (tok.tag === "STR") {
      next()
      return { ok: true, expr: { tag: "FLit", value: { tag: "Str", value: tok.value } } }
    }
    if (tok.tag === "BOOL") {
      next()
      return { ok: true, expr: { tag: "FLit", value: { tag: "Bool", value: tok.value } } }
    }
    if (tok.tag === "ERR") {
      next()
      if (tok.code === "REF") {
        return { ok: true, expr: { tag: "FCellRef", target: { tag: "BrokenRef" } } }
      }
      return { ok: true, expr: { tag: "FLit", value: { tag: "Err", code: tok.code } } }
    }
    if (tok.tag === "CELLREF") {
      next()
      return { ok: true, expr: { tag: "FCellRef", target: { tag: "Valid", ref: tok.ref } } }
    }
    if (tok.tag === "LPAREN") {
      next()
      const inner = parseComparison(depth + 1)
      if (!inner.ok) return inner
      if (peek().tag !== "RPAREN") {
        return { ok: false, code: "SYNTAX_ERROR", message: `Expected ')' at position ${peek().pos}` }
      }
      next()
      return inner
    }
    if (tok.tag === "FUNC") {
      next()
      if (peek().tag !== "LPAREN") {
        return { ok: false, code: "SYNTAX_ERROR", message: `Expected '(' after ${tok.name}` }
      }
      next()
      if (tok.name === "IF") {
        const a1 = parseComparison(depth + 1)
        if (!a1.ok) return a1
        if (peek().tag !== "COMMA") {
          return { ok: false, code: "INVALID_ARITY", message: "IF requires 3 arguments" }
        }
        next()
        const a2 = parseComparison(depth + 1)
        if (!a2.ok) return a2
        if (peek().tag !== "COMMA") {
          return { ok: false, code: "INVALID_ARITY", message: "IF requires 3 arguments" }
        }
        next()
        const a3 = parseComparison(depth + 1)
        if (!a3.ok) return a3
        if (peek().tag !== "RPAREN") {
          return { ok: false, code: "INVALID_ARITY", message: "IF requires exactly 3 arguments" }
        }
        next()
        return { ok: true, expr: { tag: "FIf", test: a1.expr, yes: a2.expr, no: a3.expr } }
      }
      if (tok.name === "IFERROR") {
        const a1 = parseComparison(depth + 1)
        if (!a1.ok) return a1
        if (peek().tag !== "COMMA") {
          return { ok: false, code: "INVALID_ARITY", message: "IFERROR requires 2 arguments" }
        }
        next()
        const a2 = parseComparison(depth + 1)
        if (!a2.ok) return a2
        if (peek().tag !== "RPAREN") {
          return { ok: false, code: "INVALID_ARITY", message: "IFERROR requires exactly 2 arguments" }
        }
        next()
        return { ok: true, expr: { tag: "FIfError", tryExpr: a1.expr, fallback: a2.expr } }
      }
      if (tok.name === "SUM") {
        if (depth + 1 > MAX_FORMULA_DEPTH) {
          return { ok: false, code: "DEPTH_LIMIT_EXCEEDED", message: `Formula exceeds maximum nesting depth (${MAX_FORMULA_DEPTH})` }
        }
        if (peek().tag === "RPAREN") {
          return { ok: false, code: "INVALID_ARITY", message: "SUM requires at least 1 argument" }
        }
        const args: SumArg[] = []
        while (true) {
          const t0 = peek()
          if (t0.tag === "CELLREF" && tokens[pos + 1]?.tag === "COLON") {
            const startTok = next()
            next() // ':'
            const endTok = next()
            if (endTok.tag !== "CELLREF") {
              return { ok: false, code: "SYNTAX_ERROR", message: `Expected cell reference after ':' at position ${endTok.pos}` }
            }
            if (peek().tag !== "COMMA" && peek().tag !== "RPAREN") {
              return { ok: false, code: "SYNTAX_ERROR", message: `Unexpected token after range at position ${peek().pos}` }
            }
            const range: RangeRef = {
              start: (startTok as { tag: "CELLREF"; ref: CellRef }).ref,
              end: endTok.ref,
            }
            if (rangeCellCount(range) > bounds.maxRangeCells) {
              return {
                ok: false,
                code: "RANGE_LIMIT_EXCEEDED",
                message: `Range ${printRangeRef(range)} has ${rangeCellCount(range)} cells (limit ${bounds.maxRangeCells})`,
              }
            }
            args.push({ tag: "SumRange", range })
          } else {
            const argRes = parseComparison(depth + 1)
            if (!argRes.ok) return argRes
            args.push({ tag: "SumExpr", expr: argRes.expr })
          }
          if (peek().tag === "COMMA") {
            next()
            continue
          }
          if (peek().tag === "RPAREN") {
            next()
            break
          }
          return { ok: false, code: "SYNTAX_ERROR", message: `Expected ',' or ')' in SUM at position ${peek().pos}` }
        }
        return { ok: true, expr: { tag: "FSum", args } }
      }
      return { ok: false, code: "UNKNOWN_FUNCTION", message: `Unsupported function '${tok.name}'` }
    }
    return { ok: false, code: "SYNTAX_ERROR", message: `Unexpected token at position ${tok.pos}` }
  }

  const res = parseComparison(0)
  if (!res.ok) return res
  if (peek().tag !== "EOF") {
    return { ok: false, code: "SYNTAX_ERROR", message: `Unexpected trailing input at position ${peek().pos}` }
  }
  if (formulaAstDepth(res.expr) > MAX_FORMULA_DEPTH) {
    return {
      ok: false,
      code: "DEPTH_LIMIT_EXCEEDED",
      message: `Formula exceeds maximum AST depth (${MAX_FORMULA_DEPTH})`,
    }
  }
  if (
    !formulaRangesWithinLimit(res.expr, bounds.maxRangeCells) ||
    formulaTotalRangeCells(res.expr) > bounds.maxRangeCells
  ) {
    return {
      ok: false,
      code: "RANGE_LIMIT_EXCEEDED",
      message: `Total range cells in formula exceed limit (${bounds.maxRangeCells})`,
    }
  }
  return res
}

export type CellContent =
  | { readonly tag: "Blank" }
  | { readonly tag: "Literal"; readonly value: Value }
  | { readonly tag: "Formula"; readonly expr: FormulaExpr }

export type CellInputParseResult =
  | { readonly ok: true; readonly content: CellContent }
  | { readonly ok: false; readonly code: ParseErrorCode; readonly message: string }

const INT_RE = /^[+-]?[0-9]+$/
const NON_INT_NUM_RE =
  /^[+-]?(?:[0-9]+\.[0-9]*|\.[0-9]+|[0-9]+(?:\.[0-9]*)?[eE][+-]?[0-9]+|\.[0-9]+[eE][+-]?[0-9]+)$/

function isAmbiguousScalarText(raw: string): boolean {
  const trimmed = raw.trim()
  if (trimmed.length === 0) return true
  if (raw.startsWith("=") || raw.startsWith("'")) return true
  const upper = trimmed.toUpperCase()
  if (upper === "TRUE" || upper === "FALSE") return true
  if (parseErrorCode(trimmed) !== null) return true
  if (INT_RE.test(trimmed) || NON_INT_NUM_RE.test(trimmed)) return true
  return false
}

/** Parse raw user cell text into structured `CellContent` (Blank / Literal / Formula). */
export function parseCellInput(
  input: string,
  bounds: GridBounds = DEFAULT_GRID_BOUNDS,
): CellInputParseResult {
  if (input.startsWith("=")) {
    const parsed = parseFormula(input, bounds)
    if (!parsed.ok) return parsed
    return { ok: true, content: { tag: "Formula", expr: parsed.expr } }
  }
  if (input.startsWith("'")) {
    return { ok: true, content: { tag: "Literal", value: { tag: "Str", value: input.slice(1) } } }
  }
  const trimmed = input.trim()
  if (trimmed.length === 0) {
    return { ok: true, content: { tag: "Blank" } }
  }
  const errCode = parseErrorCode(trimmed)
  if (errCode !== null) {
    return { ok: true, content: { tag: "Literal", value: { tag: "Err", code: errCode } } }
  }
  const upper = trimmed.toUpperCase()
  if (upper === "TRUE") {
    return { ok: true, content: { tag: "Literal", value: { tag: "Bool", value: true } } }
  }
  if (upper === "FALSE") {
    return { ok: true, content: { tag: "Literal", value: { tag: "Bool", value: false } } }
  }
  if (INT_RE.test(trimmed)) {
    const parsed = parseSafeBigIntDigits(trimmed)
    if (!parsed.ok) return parsed
    return { ok: true, content: { tag: "Literal", value: { tag: "Num", value: parsed.value } } }
  }
  if (NON_INT_NUM_RE.test(trimmed)) {
    return {
      ok: false,
      code: "UNSUPPORTED_NUMBER",
      message: `Unsupported numeric input '${trimmed}' (v0.1 supports safe integers only; prefix with ' for text)`,
    }
  }
  return { ok: true, content: { tag: "Literal", value: { tag: "Str", value: input } } }
}

/** Format `CellContent` to canonical editor text (lossless round-trip with `parseCellInput`). */
export function formatCellInput(content: CellContent): string {
  if (content.tag === "Blank") return ""
  if (content.tag === "Formula") return printFormula(content.expr)
  const v = content.value
  switch (v.tag) {
    case "Empty":
      return ""
    case "Num":
      return v.value === 0 ? "0" : String(v.value)
    case "Bool":
      return v.value ? "TRUE" : "FALSE"
    case "Err":
      return formatErrorCode(v.code)
    case "Str":
      return isAmbiguousScalarText(v.value) ? `'${v.value}` : v.value
  }
}

// ═══════════════════════════════════════════════════════════════
// Part 4: Static References & Compilation into Verified Engine
// ═══════════════════════════════════════════════════════════════

/**
 * Collect all static cell keys referenced by a `FormulaExpr`, checking range
 * limits before expanding any `SUM` range (row-major order, deduplicated).
 */
export function collectStaticRefs(
  expr: FormulaExpr,
  bounds: GridBounds = DEFAULT_GRID_BOUNDS,
): { ok: true; refs: CellKey[] } | { ok: false; code: "RANGE_LIMIT_EXCEEDED" | "OUT_OF_BOUNDS_REF"; message: string } {
  if (!formulaRefsInBounds(expr, bounds.maxRows, bounds.maxCols)) {
    return { ok: false, code: "OUT_OF_BOUNDS_REF", message: "Formula contains an out-of-bounds reference" }
  }
  if (
    !formulaRangesWithinLimit(expr, bounds.maxRangeCells) ||
    formulaTotalRangeCells(expr) > bounds.maxRangeCells
  ) {
    return {
      ok: false,
      code: "RANGE_LIMIT_EXCEEDED",
      message: `Formula range cells exceed limit (${bounds.maxRangeCells})`,
    }
  }
  const seen = new Set<CellKey>()
  const refs: CellKey[] = []
  const record = (k: CellKey): void => {
    if (!seen.has(k)) {
      seen.add(k)
      refs.push(k)
    }
  }
  const visit = (e: FormulaExpr): void => {
    switch (e.tag) {
      case "FLit":
        return
      case "FCellRef":
        if (e.target.tag === "Valid") {
          record(cellKey(e.target.ref.row, e.target.ref.col))
        }
        return
      case "FAdd":
      case "FGreater":
        visit(e.left)
        visit(e.right)
        return
      case "FIf":
        visit(e.test)
        visit(e.yes)
        visit(e.no)
        return
      case "FIfError":
        visit(e.tryExpr)
        visit(e.fallback)
        return
      case "FSum":
        for (const a of e.args) {
          if (a.tag === "SumRange") {
            const rLo = rangeMinRow(a.range)
            const rHi = rangeMaxRow(a.range)
            const cLo = rangeMinCol(a.range)
            const cHi = rangeMaxCol(a.range)
            for (let r = rLo; r <= rHi; r++) {
              for (let c = cLo; c <= cHi; c++) {
                record(cellKey(r, c))
              }
            }
          } else {
            visit(a.expr)
          }
        }
        return
    }
  }
  visit(expr)
  return { ok: true, refs }
}

/**
 * Compile a `FormulaExpr` into a verified `continuo` engine `Expr`.
 * Checks range limits before expanding any `SUM` range in strict row-major order.
 * Strict v0.1 `SUM` semantics (DESIGN.md §6):
 *   - starts at `Num(0)` with checked addition
 *   - skips `Empty` via verified `BlankToZero`
 *   - propagates ordinary errors and rejects `Bool`/`Str` with `Err(VALUE)`
 *   - stops on the first error or `Cycle`
 */
export function compileFormulaToExpr(
  expr: FormulaExpr,
  bounds: GridBounds = DEFAULT_GRID_BOUNDS,
): { ok: true; expr: Expr } | { ok: false; code: "RANGE_LIMIT_EXCEEDED" | "OUT_OF_BOUNDS_REF"; message: string } {
  if (!formulaRefsInBounds(expr, bounds.maxRows, bounds.maxCols)) {
    return { ok: false, code: "OUT_OF_BOUNDS_REF", message: "Formula contains an out-of-bounds reference" }
  }
  if (
    !formulaRangesWithinLimit(expr, bounds.maxRangeCells) ||
    formulaTotalRangeCells(expr) > bounds.maxRangeCells
  ) {
    return {
      ok: false,
      code: "RANGE_LIMIT_EXCEEDED",
      message: `Formula range cells exceed limit (${bounds.maxRangeCells})`,
    }
  }
  const compile = (e: FormulaExpr): Expr => {
    switch (e.tag) {
      case "FLit":
        return { tag: "Lit", value: e.value }
      case "FCellRef":
        if (e.target.tag === "BrokenRef") {
          return { tag: "Lit", value: { tag: "Err", code: "REF" } }
        }
        return { tag: "Ref", id: cellKey(e.target.ref.row, e.target.ref.col) }
      case "FAdd":
        return { tag: "Add", left: compile(e.left), right: compile(e.right) }
      case "FGreater":
        return { tag: "Greater", left: compile(e.left), right: compile(e.right) }
      case "FIf":
        return { tag: "If", test: compile(e.test), yes: compile(e.yes), no: compile(e.no) }
      case "FIfError":
        return { tag: "IfError", tryExpr: compile(e.tryExpr), fallback: compile(e.fallback) }
      case "FSum": {
        let acc: Expr = { tag: "Lit", value: { tag: "Num", value: 0 } }
        for (const a of e.args) {
          if (a.tag === "SumRange") {
            const rLo = rangeMinRow(a.range)
            const rHi = rangeMaxRow(a.range)
            const cLo = rangeMinCol(a.range)
            const cHi = rangeMaxCol(a.range)
            for (let r = rLo; r <= rHi; r++) {
              for (let c = cLo; c <= cHi; c++) {
                acc = {
                  tag: "Add",
                  left: acc,
                  right: { tag: "BlankToZero", inner: { tag: "Ref", id: cellKey(r, c) } },
                }
              }
            }
          } else {
            acc = {
              tag: "Add",
              left: acc,
              right: { tag: "BlankToZero", inner: compile(a.expr) },
            }
          }
        }
        return acc
      }
    }
  }
  return { ok: true, expr: compile(expr) }
}

export function compileCellContentToExpr(
  content: CellContent,
  bounds: GridBounds = DEFAULT_GRID_BOUNDS,
): { ok: true; expr: Expr } | { ok: false; code: "RANGE_LIMIT_EXCEEDED" | "OUT_OF_BOUNDS_REF"; message: string } {
  if (content.tag === "Blank") {
    return { ok: true, expr: { tag: "Lit", value: { tag: "Empty" } } }
  }
  if (content.tag === "Literal") {
    return { ok: true, expr: { tag: "Lit", value: content.value } }
  }
  return compileFormulaToExpr(content.expr, bounds)
}

// ═══════════════════════════════════════════════════════════════
// Part 5: Sheet Model, Pure Edit Planners & Engine Integration
// ═══════════════════════════════════════════════════════════════

export interface SheetModel {
  readonly bounds: GridBounds
  /** Non-blank cells keyed by canonical A1 key (`"A1"`, `"B2"`, ...). */
  readonly cells: ReadonlyMap<CellKey, CellContent>
}

export interface SheetState {
  readonly sheet: SheetModel
  readonly engine: EngineState
}

export type SheetPlanErrorCode =
  | ParseErrorCode
  | "OUT_OF_BOUNDS_CELL"
  | "INVALID_STRUCTURAL_OP"
  | "GRID_OVERFLOW"
  | "REVISION_OVERFLOW"
  | "ENGINE_REJECTED"
  | "STALE_PLAN"

export type SheetPlanResult =
  | {
      readonly ok: true
      readonly baseSheet: SheetModel
      readonly sheet: SheetModel
      readonly changedKeys: readonly CellKey[]
      readonly requiresReset: boolean
    }
  | {
      readonly ok: false
      readonly code: SheetPlanErrorCode
      readonly message: string
    }

export type SheetApplyResult =
  | { readonly ok: true; readonly state: SheetState; readonly requiresReset: boolean }
  | { readonly ok: false; readonly code: SheetPlanErrorCode; readonly message: string }

export interface SheetReadResult {
  readonly outcome: Outcome
  readonly state: SheetState
  readonly stats: ReadStats
}

export function createSheetModel(bounds: GridBounds = DEFAULT_GRID_BOUNDS): SheetModel {
  const err = validateGridBounds(bounds)
  if (err !== null) throw new RangeError(err)
  return { bounds, cells: new Map<CellKey, CellContent>() }
}

export function createSheet(bounds: GridBounds = DEFAULT_GRID_BOUNDS): SheetState {
  return { sheet: createSheetModel(bounds), engine: createEngine() }
}

export function getCellContent(sheet: SheetModel, coord: CellCoord): CellContent {
  if (!inBounds(coord.row, coord.col, sheet.bounds.maxRows, sheet.bounds.maxCols)) {
    throw new RangeError(`Cell (${coord.row}, ${coord.col}) out of bounds`)
  }
  return sheet.cells.get(cellKey(coord.row, coord.col)) ?? { tag: "Blank" }
}

function validateFormulaAst(
  expr: FormulaExpr,
  bounds: GridBounds,
  depth: number,
): { ok: true } | { ok: false; code: SheetPlanErrorCode; message: string } {
  if (depth > MAX_FORMULA_DEPTH) {
    return {
      ok: false,
      code: "DEPTH_LIMIT_EXCEEDED",
      message: `Formula exceeds maximum nesting depth (${MAX_FORMULA_DEPTH})`,
    }
  }
  switch (expr.tag) {
    case "FLit": {
      if (expr.value.tag === "Empty") {
        return { ok: false, code: "SYNTAX_ERROR", message: "Empty literal is not valid inside FormulaExpr" }
      }
      if (
        expr.value.tag === "Num" &&
        (!Number.isSafeInteger(expr.value.value) || !isSafeInt(expr.value.value))
      ) {
        return { ok: false, code: "UNSAFE_NUMBER", message: `Unsafe integer in formula: ${String(expr.value.value)}` }
      }
      return { ok: true }
    }
    case "FCellRef": {
      if (expr.target.tag === "BrokenRef") return { ok: true }
      const r = expr.target.ref
      if (
        !Number.isInteger(r.row) ||
        !Number.isInteger(r.col) ||
        !inBounds(r.row, r.col, bounds.maxRows, bounds.maxCols)
      ) {
        return { ok: false, code: "OUT_OF_BOUNDS_REF", message: "Formula contains out-of-bounds reference" }
      }
      return { ok: true }
    }
    case "FAdd":
    case "FGreater": {
      const l = validateFormulaAst(expr.left, bounds, depth + 1)
      if (!l.ok) return l
      return validateFormulaAst(expr.right, bounds, depth + 1)
    }
    case "FIf": {
      const t = validateFormulaAst(expr.test, bounds, depth + 1)
      if (!t.ok) return t
      const y = validateFormulaAst(expr.yes, bounds, depth + 1)
      if (!y.ok) return y
      return validateFormulaAst(expr.no, bounds, depth + 1)
    }
    case "FIfError": {
      const e = validateFormulaAst(expr.tryExpr, bounds, depth + 1)
      if (!e.ok) return e
      return validateFormulaAst(expr.fallback, bounds, depth + 1)
    }
    case "FSum": {
      if (depth + 1 > MAX_FORMULA_DEPTH) {
        return {
          ok: false,
          code: "DEPTH_LIMIT_EXCEEDED",
          message: `Formula exceeds maximum nesting depth (${MAX_FORMULA_DEPTH})`,
        }
      }
      if (expr.args.length === 0) {
        return { ok: false, code: "INVALID_ARITY", message: "SUM requires at least 1 argument" }
      }
      for (const a of expr.args) {
        if (a.tag === "SumRange") {
          const s = a.range.start
          const e = a.range.end
          if (
            !Number.isInteger(s.row) ||
            !Number.isInteger(s.col) ||
            !Number.isInteger(e.row) ||
            !Number.isInteger(e.col) ||
            !rangeRefInBounds(a.range, bounds.maxRows, bounds.maxCols)
          ) {
            return { ok: false, code: "OUT_OF_BOUNDS_REF", message: "SUM range contains out-of-bounds endpoint" }
          }
          if (rangeCellCount(a.range) > bounds.maxRangeCells) {
            return {
              ok: false,
              code: "RANGE_LIMIT_EXCEEDED",
              message: `SUM range exceeds limit (${bounds.maxRangeCells})`,
            }
          }
        } else {
          const sub = validateFormulaAst(a.expr, bounds, depth + 1)
          if (!sub.ok) return sub
        }
      }
      return { ok: true }
    }
  }
}

function validateCellContent(
  content: CellContent,
  bounds: GridBounds,
): { ok: true } | { ok: false; code: SheetPlanErrorCode; message: string } {
  if (content.tag === "Blank") return { ok: true }
  if (content.tag === "Literal") {
    if (content.value.tag === "Num" && (!Number.isSafeInteger(content.value.value) || !isSafeInt(content.value.value))) {
      return { ok: false, code: "UNSAFE_NUMBER", message: `Unsafe integer value: ${String(content.value.value)}` }
    }
    return { ok: true }
  }
  const astCheck = validateFormulaAst(content.expr, bounds, 0)
  if (!astCheck.ok) return astCheck
  if (
    !formulaRangesWithinLimit(content.expr, bounds.maxRangeCells) ||
    formulaTotalRangeCells(content.expr) > bounds.maxRangeCells
  ) {
    return {
      ok: false,
      code: "RANGE_LIMIT_EXCEEDED",
      message: `Formula range exceeds limit (${bounds.maxRangeCells})`,
    }
  }
  return { ok: true }
}

export interface CellEditInput {
  readonly coord: CellCoord
  readonly input: string | CellContent
}

/** Plan setting a single cell (from raw editor string or structured `CellContent`). */
export function planSetCell(
  sheet: SheetModel,
  coord: CellCoord,
  input: string | CellContent,
): SheetPlanResult {
  return planSetCells(sheet, [{ coord, input }])
}

/** Plan an atomic multi-cell edit (e.g., paste or batch update). */
export function planSetCells(sheet: SheetModel, edits: readonly CellEditInput[]): SheetPlanResult {
  const { bounds } = sheet
  const nextCells = new Map<CellKey, CellContent>(sheet.cells)
  const changedKeys: CellKey[] = []
  const changedSet = new Set<CellKey>()

  for (const edit of edits) {
    const { row, col } = edit.coord
    if (!Number.isInteger(row) || !Number.isInteger(col) || !inBounds(row, col, bounds.maxRows, bounds.maxCols)) {
      return {
        ok: false,
        code: "OUT_OF_BOUNDS_CELL",
        message: `Target cell (${row}, ${col}) is outside grid bounds (${bounds.maxRows}x${bounds.maxCols})`,
      }
    }
    let content: CellContent
    if (typeof edit.input === "string") {
      const parsed = parseCellInput(edit.input, bounds)
      if (!parsed.ok) return parsed
      content = parsed.content
    } else {
      const check = validateCellContent(edit.input, bounds)
      if (!check.ok) return check
      content = edit.input
    }
    const key = cellKey(row, col)
    if (content.tag === "Blank" || (content.tag === "Literal" && content.value.tag === "Empty")) {
      nextCells.delete(key)
    } else {
      nextCells.set(key, content)
    }
    if (!changedSet.has(key)) {
      changedSet.add(key)
      changedKeys.push(key)
    }
  }

  return {
    ok: true,
    baseSheet: sheet,
    sheet: { bounds, cells: nextCells },
    changedKeys,
    requiresReset: false,
  }
}

/**
 * Plan single-source fill across a target rectangle (DESIGN.md §6).
 * Reads the source cell from the pre-edit sheet (safe for overlapping fills)
 * and shifts relative coordinates by signed `(r - source.row, c - source.col)`.
 */
export function planFill(
  sheet: SheetModel,
  source: CellCoord,
  targetStart: CellCoord,
  targetEnd: CellCoord,
): SheetPlanResult {
  const { bounds } = sheet
  if (
    !Number.isInteger(source.row) ||
    !Number.isInteger(source.col) ||
    !inBounds(source.row, source.col, bounds.maxRows, bounds.maxCols)
  ) {
    return {
      ok: false,
      code: "OUT_OF_BOUNDS_CELL",
      message: `Fill source (${source.row}, ${source.col}) is outside grid bounds`,
    }
  }
  if (
    !Number.isInteger(targetStart.row) ||
    !Number.isInteger(targetStart.col) ||
    !inBounds(targetStart.row, targetStart.col, bounds.maxRows, bounds.maxCols) ||
    !Number.isInteger(targetEnd.row) ||
    !Number.isInteger(targetEnd.col) ||
    !inBounds(targetEnd.row, targetEnd.col, bounds.maxRows, bounds.maxCols)
  ) {
    return {
      ok: false,
      code: "OUT_OF_BOUNDS_CELL",
      message: "Fill target range is outside grid bounds",
    }
  }

  const rLo = Math.min(targetStart.row, targetEnd.row)
  const rHi = Math.max(targetStart.row, targetEnd.row)
  const cLo = Math.min(targetStart.col, targetEnd.col)
  const cHi = Math.max(targetStart.col, targetEnd.col)
  const cellCount = (rHi - rLo + 1) * (cHi - cLo + 1)
  if (cellCount > bounds.maxRangeCells) {
    return {
      ok: false,
      code: "RANGE_LIMIT_EXCEEDED",
      message: `Fill target has ${cellCount} cells (limit ${bounds.maxRangeCells})`,
    }
  }

  // Read source from pre-edit sheet (handles overlapping fills cleanly)
  const srcContent = getCellContent(sheet, source)
  const nextCells = new Map<CellKey, CellContent>(sheet.cells)
  const changedKeys: CellKey[] = []

  for (let r = rLo; r <= rHi; r++) {
    for (let c = cLo; c <= cHi; c++) {
      const key = cellKey(r, c)
      if (srcContent.tag === "Blank") {
        nextCells.delete(key)
      } else if (srcContent.tag === "Literal") {
        nextCells.set(key, srcContent)
      } else {
        const dRow = r - source.row
        const dCol = c - source.col
        const rewritten = fillFormula(srcContent.expr, dRow, dCol, bounds.maxRows, bounds.maxCols)
        if (
          !formulaRangesWithinLimit(rewritten, bounds.maxRangeCells) ||
          formulaTotalRangeCells(rewritten) > bounds.maxRangeCells
        ) {
          return {
            ok: false,
            code: "RANGE_LIMIT_EXCEEDED",
            message: `Filled formula at ${key} exceeds range cell limit (${bounds.maxRangeCells})`,
          }
        }
        nextCells.set(key, { tag: "Formula", expr: rewritten })
      }
      changedKeys.push(key)
    }
  }

  return {
    ok: true,
    baseSheet: sheet,
    sheet: { bounds, cells: nextCells },
    changedKeys,
    requiresReset: false,
  }
}

/**
 * Plan a structural edit (insert/delete rows or columns).
 * Rejects any insert that would push a populated cell outside the supported grid.
 * Rewrites every surviving formula via verified `rewriteFormulaStruct` and requests
 * a wholesale cache reset (`requiresReset: true`).
 */
export function planStructuralEdit(sheet: SheetModel, op: StructuralOp): SheetPlanResult {
  const { bounds } = sheet
  if (
    !Number.isInteger(op.at) ||
    !Number.isInteger(op.count) ||
    !structuralOpValid(op, bounds.maxRows, bounds.maxCols)
  ) {
    return {
      ok: false,
      code: "INVALID_STRUCTURAL_OP",
      message: `Invalid structural operation ${op.tag}(at=${op.at}, count=${op.count}) for grid ${bounds.maxRows}x${bounds.maxCols}`,
    }
  }

  const nextCells = new Map<CellKey, CellContent>()
  for (const [key, content] of sheet.cells) {
    const coord = parseCellKey(key)
    if (!coord) {
      return { ok: false, code: "OUT_OF_BOUNDS_CELL", message: `Corrupt cell key '${key}'` }
    }
    const moved = moveCoordStruct(coord.row, coord.col, op, bounds.maxRows, bounds.maxCols)
    if (moved.tag === "OutOfBounds") {
      return {
        ok: false,
        code: "GRID_OVERFLOW",
        message: `${op.tag}(at=${op.at}, count=${op.count}) would push populated cell ${key} outside grid bounds (${bounds.maxRows}x${bounds.maxCols})`,
      }
    }
    if (moved.tag === "Deleted") {
      continue
    }
    const newKey = cellKey(moved.row, moved.col)
    if (content.tag === "Formula") {
      const rewritten = rewriteFormulaStruct(content.expr, op, bounds.maxRows, bounds.maxCols)
      if (
        !formulaRangesWithinLimit(rewritten, bounds.maxRangeCells) ||
        formulaTotalRangeCells(rewritten) > bounds.maxRangeCells
      ) {
        return {
          ok: false,
          code: "RANGE_LIMIT_EXCEEDED",
          message: `Rewritten formula at ${newKey} exceeds range cell limit (${bounds.maxRangeCells})`,
        }
      }
      nextCells.set(newKey, { tag: "Formula", expr: rewritten })
    } else if (content.tag === "Literal") {
      nextCells.set(newKey, content)
    }
  }

  return {
    ok: true,
    baseSheet: sheet,
    sheet: { bounds, cells: nextCells },
    changedKeys: Array.from(nextCells.keys()),
    requiresReset: true,
  }
}

export function planInsertRows(sheet: SheetModel, atRow: number, count = 1): SheetPlanResult {
  return planStructuralEdit(sheet, { tag: "InsertRows", at: atRow, count })
}

export function planDeleteRows(sheet: SheetModel, atRow: number, count = 1): SheetPlanResult {
  return planStructuralEdit(sheet, { tag: "DeleteRows", at: atRow, count })
}

export function planInsertCols(sheet: SheetModel, atCol: number, count = 1): SheetPlanResult {
  return planStructuralEdit(sheet, { tag: "InsertCols", at: atCol, count })
}

export function planDeleteCols(sheet: SheetModel, atCol: number, count = 1): SheetPlanResult {
  return planStructuralEdit(sheet, { tag: "DeleteCols", at: atCol, count })
}

/**
 * Compile an entire `SheetModel` into a self-contained `BatchUpdate[]` defining
 * every populated cell plus every statically referenced blank cell as `Lit(Empty)`.
 */
export function compileFullSheet(
  sheet: SheetModel,
): { ok: true; updates: BatchUpdate[] } | { ok: false; code: SheetPlanErrorCode; message: string } {
  const updates: BatchUpdate[] = []
  const defined = new Set<CellKey>()
  const referencedBlanks: CellKey[] = []

  for (const [key, content] of sheet.cells) {
    const compiled = compileCellContentToExpr(content, sheet.bounds)
    if (!compiled.ok) return compiled
    updates.push({ id: key, expr: compiled.expr })
    defined.add(key)
    if (content.tag === "Formula") {
      const refsRes = collectStaticRefs(content.expr, sheet.bounds)
      if (!refsRes.ok) return refsRes
      for (const r of refsRes.refs) {
        referencedBlanks.push(r)
      }
    }
  }

  for (const refKey of referencedBlanks) {
    if (!defined.has(refKey)) {
      defined.add(refKey)
      updates.push({ id: refKey, expr: { tag: "Lit", value: { tag: "Empty" } } })
    }
  }

  return { ok: true, updates }
}

/**
 * Apply a planned sheet transition to a `SheetState`:
 * - Ordinary edits (`!plan.requiresReset`): installs only changed cells + newly referenced
 *   blank cells via `applyBatchFast`, preserving all prior memos for early cutoff.
 * - Structural edits (`plan.requiresReset`): performs wholesale cache clear via
 *   `resetProgramFast` at `revision + 1` (DESIGN.md §4).
 */
export function applySheetPlan(state: SheetState, plan: SheetPlanResult): SheetApplyResult {
  if (!plan.ok) return plan
  if (plan.baseSheet !== state.sheet) {
    return {
      ok: false,
      code: "STALE_PLAN",
      message: "Edit plan was prepared against a different sheet snapshot",
    }
  }

  if (plan.requiresReset) {
    if (state.engine.revision >= MAX_REVISION) {
      return { ok: false, code: "REVISION_OVERFLOW", message: "Engine revision limit reached" }
    }
    const compiled = compileFullSheet(plan.sheet)
    if (!compiled.ok) return compiled
    const nextRev = state.engine.revision + 1
    const resetRes = resetProgramFast(compiled.updates, nextRev)
    if (!resetRes.ok) {
      return { ok: false, code: "ENGINE_REJECTED", message: `Engine rejected reset: ${resetRes.reason}` }
    }
    return {
      ok: true,
      state: { sheet: plan.sheet, engine: resetRes.state },
      requiresReset: true,
    }
  }

  // Incremental batch update: keep prior memos and stable node identities
  const updates: BatchUpdate[] = []
  const scheduled = new Set<CellKey>()
  const neededRefs: CellKey[] = []

  for (const key of plan.changedKeys) {
    const content: CellContent = plan.sheet.cells.get(key) ?? { tag: "Blank" }
    const compiled = compileCellContentToExpr(content, plan.sheet.bounds)
    if (!compiled.ok) return compiled
    updates.push({ id: key, expr: compiled.expr })
    scheduled.add(key)
    if (content.tag === "Formula") {
      const refsRes = collectStaticRefs(content.expr, plan.sheet.bounds)
      if (!refsRes.ok) return refsRes
      for (const r of refsRes.refs) {
        neededRefs.push(r)
      }
    }
  }

  for (const refKey of neededRefs) {
    if (!scheduled.has(refKey) && !state.engine.program.has(refKey)) {
      scheduled.add(refKey)
      updates.push({ id: refKey, expr: { tag: "Lit", value: { tag: "Empty" } } })
    }
  }

  const batchRes = applyBatchFast(state.engine, updates)
  if (!batchRes.ok) {
    return {
      ok: false,
      code: batchRes.reason === "REVISION_OVERFLOW" ? "REVISION_OVERFLOW" : "ENGINE_REJECTED",
      message: `Engine rejected batch: ${batchRes.reason}`,
    }
  }
  return {
    ok: true,
    state: { sheet: plan.sheet, engine: batchRes.state },
    requiresReset: false,
  }
}

export function setCell(
  state: SheetState,
  coord: CellCoord,
  input: string | CellContent,
): SheetApplyResult {
  return applySheetPlan(state, planSetCell(state.sheet, coord, input))
}

export function setCells(state: SheetState, edits: readonly CellEditInput[]): SheetApplyResult {
  return applySheetPlan(state, planSetCells(state.sheet, edits))
}

export function fillRange(
  state: SheetState,
  source: CellCoord,
  targetStart: CellCoord,
  targetEnd: CellCoord,
): SheetApplyResult {
  return applySheetPlan(state, planFill(state.sheet, source, targetStart, targetEnd))
}

export function insertRows(state: SheetState, atRow: number, count = 1): SheetApplyResult {
  return applySheetPlan(state, planInsertRows(state.sheet, atRow, count))
}

export function deleteRows(state: SheetState, atRow: number, count = 1): SheetApplyResult {
  return applySheetPlan(state, planDeleteRows(state.sheet, atRow, count))
}

export function insertCols(state: SheetState, atCol: number, count = 1): SheetApplyResult {
  return applySheetPlan(state, planInsertCols(state.sheet, atCol, count))
}

export function deleteCols(state: SheetState, atCol: number, count = 1): SheetApplyResult {
  return applySheetPlan(state, planDeleteCols(state.sheet, atCol, count))
}

/** Read and incrementally evaluate a cell using the verified `getNodeFast` engine. */
export function readCell(state: SheetState, coord: CellCoord): SheetReadResult {
  if (!inBounds(coord.row, coord.col, state.sheet.bounds.maxRows, state.sheet.bounds.maxCols)) {
    throw new RangeError(`Cell (${coord.row}, ${coord.col}) out of bounds`)
  }
  const key = cellKey(coord.row, coord.col)
  if (!state.engine.program.has(key)) {
    return {
      outcome: { tag: "Value", value: { tag: "Empty" } },
      state,
      stats: zeroStats(),
    }
  }
  const res: GetResult = getNodeFast(state.engine, key)
  return {
    outcome: res.outcome,
    state: { sheet: state.sheet, engine: res.state },
    stats: res.stats,
  }
}

// ═══════════════════════════════════════════════════════════════
// Part 6: Lossless Source-AST Serialization & Reload
// ═══════════════════════════════════════════════════════════════

export interface SerializedSheetV1 {
  readonly version: 1
  readonly bounds: GridBounds
  readonly cells: Readonly<Record<CellKey, Exclude<CellContent, { tag: "Blank" }>>>
}

export type DeserializeSheetResult =
  | { readonly ok: true; readonly sheet: SheetModel }
  | { readonly ok: false; readonly message: string }

/** Serialize a `SheetModel` preserving the full source AST (coordinates, `$` flags, ranges, `#REF!`). */
export function serializeSheet(sheet: SheetModel): SerializedSheetV1 {
  const cells: Record<CellKey, Exclude<CellContent, { tag: "Blank" }>> = {}
  const sortedKeys = Array.from(sheet.cells.keys()).sort()
  for (const key of sortedKeys) {
    const content = sheet.cells.get(key)
    if (content && content.tag !== "Blank") {
      cells[key] = content
    }
  }
  return {
    version: 1,
    bounds: {
      maxRows: sheet.bounds.maxRows,
      maxCols: sheet.bounds.maxCols,
      maxRangeCells: sheet.bounds.maxRangeCells,
    },
    cells,
  }
}

const VALID_ERROR_CODES = new Set<string>(["DIV0", "VALUE", "REF", "NUM", "NAME", "NA"])

function isRecord(x: unknown): x is Record<string, unknown> {
  return typeof x === "object" && x !== null && !Array.isArray(x)
}

function validateValueJson(x: unknown): Value | null {
  if (!isRecord(x) || typeof x.tag !== "string") return null
  switch (x.tag) {
    case "Num":
      if (typeof x.value !== "number" || !Number.isSafeInteger(x.value) || !isSafeInt(x.value)) {
        return null
      }
      return { tag: "Num", value: x.value === 0 ? 0 : x.value }
    case "Bool":
      if (typeof x.value !== "boolean") return null
      return { tag: "Bool", value: x.value }
    case "Str":
      if (typeof x.value !== "string") return null
      return { tag: "Str", value: x.value }
    case "Empty":
      return { tag: "Empty" }
    case "Err":
      if (typeof x.code !== "string" || !VALID_ERROR_CODES.has(x.code)) return null
      return { tag: "Err", code: x.code as ErrorCode }
    default:
      return null
  }
}

function validateCellRefJson(x: unknown, bounds: GridBounds): CellRef | null {
  if (!isRecord(x)) return null
  if (
    typeof x.row !== "number" ||
    !Number.isInteger(x.row) ||
    typeof x.col !== "number" ||
    !Number.isInteger(x.col) ||
    typeof x.absRow !== "boolean" ||
    typeof x.absCol !== "boolean"
  ) {
    return null
  }
  if (!inBounds(x.row, x.col, bounds.maxRows, bounds.maxCols)) return null
  return { row: x.row, col: x.col, absRow: x.absRow, absCol: x.absCol }
}

function validateFormulaJson(x: unknown, bounds: GridBounds, depth: number): FormulaExpr | null {
  if (depth > MAX_FORMULA_DEPTH || !isRecord(x) || typeof x.tag !== "string") return null
  switch (x.tag) {
    case "FLit": {
      const value = validateValueJson(x.value)
      if (!value || value.tag === "Empty") return null
      return { tag: "FLit", value }
    }
    case "FCellRef": {
      if (!isRecord(x.target) || typeof x.target.tag !== "string") return null
      if (x.target.tag === "BrokenRef") {
        return { tag: "FCellRef", target: { tag: "BrokenRef" } }
      }
      if (x.target.tag === "Valid") {
        const ref = validateCellRefJson(x.target.ref, bounds)
        if (!ref) return null
        return { tag: "FCellRef", target: { tag: "Valid", ref } }
      }
      return null
    }
    case "FAdd": {
      const left = validateFormulaJson(x.left, bounds, depth + 1)
      const right = validateFormulaJson(x.right, bounds, depth + 1)
      if (!left || !right) return null
      return { tag: "FAdd", left, right }
    }
    case "FGreater": {
      const left = validateFormulaJson(x.left, bounds, depth + 1)
      const right = validateFormulaJson(x.right, bounds, depth + 1)
      if (!left || !right) return null
      return { tag: "FGreater", left, right }
    }
    case "FIf": {
      const test = validateFormulaJson(x.test, bounds, depth + 1)
      const yes = validateFormulaJson(x.yes, bounds, depth + 1)
      const no = validateFormulaJson(x.no, bounds, depth + 1)
      if (!test || !yes || !no) return null
      return { tag: "FIf", test, yes, no }
    }
    case "FIfError": {
      const tryExpr = validateFormulaJson(x.tryExpr, bounds, depth + 1)
      const fallback = validateFormulaJson(x.fallback, bounds, depth + 1)
      if (!tryExpr || !fallback) return null
      return { tag: "FIfError", tryExpr, fallback }
    }
    case "FSum": {
      if (depth + 1 > MAX_FORMULA_DEPTH) return null
      if (!Array.isArray(x.args) || x.args.length === 0) return null
      const args: SumArg[] = []
      for (const item of x.args) {
        if (!isRecord(item) || typeof item.tag !== "string") return null
        if (item.tag === "SumRange") {
          if (!isRecord(item.range)) return null
          const start = validateCellRefJson(item.range.start, bounds)
          const end = validateCellRefJson(item.range.end, bounds)
          if (!start || !end) return null
          const range: RangeRef = { start, end }
          if (rangeCellCount(range) > bounds.maxRangeCells) return null
          args.push({ tag: "SumRange", range })
        } else if (item.tag === "SumExpr") {
          const expr = validateFormulaJson(item.expr, bounds, depth + 1)
          if (!expr) return null
          args.push({ tag: "SumExpr", expr })
        } else {
          return null
        }
      }
      return { tag: "FSum", args }
    }
    default:
      return null
  }
}

/** Validate and deserialize a saved JSON record back into a `SheetModel`. */
export function deserializeSheet(raw: unknown): DeserializeSheetResult {
  if (!isRecord(raw)) {
    return { ok: false, message: "Serialized sheet must be an object" }
  }
  if (raw.version !== 1) {
    return { ok: false, message: `Unsupported serialized sheet version: ${String(raw.version)}` }
  }
  if (!isRecord(raw.bounds)) {
    return { ok: false, message: "Missing or invalid grid bounds" }
  }
  const bounds: GridBounds = {
    maxRows: raw.bounds.maxRows as number,
    maxCols: raw.bounds.maxCols as number,
    maxRangeCells: raw.bounds.maxRangeCells as number,
  }
  const boundsErr = validateGridBounds(bounds)
  if (boundsErr !== null) {
    return { ok: false, message: boundsErr }
  }
  if (!isRecord(raw.cells)) {
    return { ok: false, message: "Missing or invalid cells map" }
  }

  const cells = new Map<CellKey, CellContent>()
  for (const [key, val] of Object.entries(raw.cells)) {
    const coord = parseCellKey(key)
    if (!coord || !inBounds(coord.row, coord.col, bounds.maxRows, bounds.maxCols)) {
      return { ok: false, message: `Invalid or out-of-bounds cell key '${key}'` }
    }
    if (!isRecord(val) || typeof val.tag !== "string") {
      return { ok: false, message: `Invalid cell content at '${key}'` }
    }
    if (val.tag === "Literal") {
      const v = validateValueJson(val.value)
      if (!v || v.tag === "Empty") {
        return { ok: false, message: `Invalid literal value at '${key}'` }
      }
      cells.set(key, { tag: "Literal", value: v })
    } else if (val.tag === "Formula") {
      const expr = validateFormulaJson(val.expr, bounds, 0)
      if (
        !expr ||
        !formulaRangesWithinLimit(expr, bounds.maxRangeCells) ||
        formulaTotalRangeCells(expr) > bounds.maxRangeCells
      ) {
        return { ok: false, message: `Invalid formula AST at '${key}'` }
      }
      cells.set(key, { tag: "Formula", expr })
    } else {
      return { ok: false, message: `Invalid cell content tag '${val.tag}' at '${key}'` }
    }
  }

  return { ok: true, sheet: { bounds, cells } }
}

/**
 * Reload a serialized sheet into a fresh `SheetState` with empty memos (DESIGN.md §7).
 * Validates schema, bounds, revision, and source formulas before rebuilding the engine.
 */
export function reloadSheet(
  raw: unknown,
  revision: Revision = 0,
): { ok: true; state: SheetState } | { ok: false; message: string } {
  if (!Number.isSafeInteger(revision) || revision < 0 || revision > MAX_REVISION) {
    return { ok: false, message: `Invalid revision: ${String(revision)}` }
  }
  const des = deserializeSheet(raw)
  if (!des.ok) return des
  const compiled = compileFullSheet(des.sheet)
  if (!compiled.ok) return { ok: false, message: compiled.message }
  const resetRes = resetProgramFast(compiled.updates, revision)
  if (!resetRes.ok) {
    return { ok: false, message: `Engine rejected reloaded sheet: ${resetRes.reason}` }
  }
  return { ok: true, state: { sheet: des.sheet, engine: resetRes.state } }
}
