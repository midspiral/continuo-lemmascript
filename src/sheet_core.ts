//@ backend dafny

/**
 * Verified Spreadsheet Coordinate, Fill, and Structural Rewrite Core (`continuo-lemmascript` M3).
 *
 * Implements the pure source syntax tree and coordinate transformation laws from DESIGN.md §6:
 *   - Independent per-axis absolute flags (`absRow`, `absCol`) preserved in the AST
 *   - Per-axis fill with signed displacements (supporting up/left/down/right; out-of-bounds -> BrokenRef)
 *   - Structural row/column insert and delete that move targets regardless of `$` flags
 *   - Rectangular range rewriting as the exact smallest bounding box of moved survivors
 *     (including rows/cols inserted strictly inside, contracting partial deletions, BrokenRef when empty)
 *   - Range size limit checking prior to expansion
 *
 * Mechanized proofs in `proofs/sheet_laws.dfy` prove:
 *   1. Fill per-axis soundness, mixed-reference table, identity (0,0), and round-trip invertibility
 *   2. Structural single-cell soundness: rewriting then resolving finds the exact moved target
 *      for every surviving cell regardless of `absRow`/`absCol`, and yields `BrokenRef` iff deleted/OOB
 *   3. Structural 2D range bounding-box soundness: `rewriteRangeRefStruct` produces the exact
 *      minimal rectangle containing every moved surviving cell of the original range, and
 *      `BrokenRange` iff no cell in the range survives
 *   4. In-bounds preservation for `fillFormula` and `rewriteFormulaStruct`
 */

export type SheetErrorCode = "DIV0" | "VALUE" | "REF" | "NUM" | "NAME" | "NA"

export type SheetValue =
  | { tag: "Num"; value: number }
  | { tag: "Bool"; value: boolean }
  | { tag: "Str"; value: string }
  | { tag: "Empty" }
  | { tag: "Err"; code: SheetErrorCode }

export interface CellCoord {
  readonly row: number
  readonly col: number
}

export interface CellRef {
  readonly row: number
  readonly col: number
  readonly absRow: boolean
  readonly absCol: boolean
}

export type CellRefTarget =
  | { tag: "Valid"; ref: CellRef }
  | { tag: "BrokenRef" }

export interface RangeRef {
  readonly start: CellRef
  readonly end: CellRef
}

export type RangeRefTarget =
  | { tag: "ValidRange"; range: RangeRef }
  | { tag: "BrokenRange" }

export type CoordTarget =
  | { tag: "Moved"; row: number; col: number }
  | { tag: "Deleted" }
  | { tag: "OutOfBounds" }

export type AxisSpanTarget =
  | { tag: "Span"; lo: number; hi: number }
  | { tag: "EmptySpan" }

export type StructuralOp =
  | { tag: "InsertRows"; at: number; count: number }
  | { tag: "DeleteRows"; at: number; count: number }
  | { tag: "InsertCols"; at: number; count: number }
  | { tag: "DeleteCols"; at: number; count: number }

export type SumArg =
  | { tag: "SumRange"; range: RangeRef }
  | { tag: "SumExpr"; expr: FormulaExpr }

export type FormulaExpr =
  | { tag: "FLit"; value: SheetValue }
  | { tag: "FCellRef"; target: CellRefTarget }
  | { tag: "FAdd"; left: FormulaExpr; right: FormulaExpr }
  | { tag: "FGreater"; left: FormulaExpr; right: FormulaExpr }
  | { tag: "FIf"; test: FormulaExpr; yes: FormulaExpr; no: FormulaExpr }
  | { tag: "FIfError"; tryExpr: FormulaExpr; fallback: FormulaExpr }
  | { tag: "FSum"; args: SumArg[] }

// ═══════════════════════════════════════════════════════════════
// Part 1: Bounds & Range Geometry
// ═══════════════════════════════════════════════════════════════

//@ pure
export function inBounds(
  row: number,
  col: number,
  maxRows: number,
  maxCols: number,
): boolean {
  //@ verify
  return 0 <= row && row < maxRows && 0 <= col && col < maxCols
}

//@ pure
export function cellRefInBounds(
  ref: CellRef,
  maxRows: number,
  maxCols: number,
): boolean {
  //@ verify
  return inBounds(ref.row, ref.col, maxRows, maxCols)
}

//@ pure
export function rangeRefInBounds(
  range: RangeRef,
  maxRows: number,
  maxCols: number,
): boolean {
  //@ verify
  return (
    cellRefInBounds(range.start, maxRows, maxCols) &&
    cellRefInBounds(range.end, maxRows, maxCols)
  )
}

//@ pure
export function rangeMinRow(range: RangeRef): number {
  //@ verify
  return range.start.row <= range.end.row ? range.start.row : range.end.row
}

//@ pure
export function rangeMaxRow(range: RangeRef): number {
  //@ verify
  return range.start.row >= range.end.row ? range.start.row : range.end.row
}

//@ pure
export function rangeMinCol(range: RangeRef): number {
  //@ verify
  return range.start.col <= range.end.col ? range.start.col : range.end.col
}

//@ pure
export function rangeMaxCol(range: RangeRef): number {
  //@ verify
  return range.start.col >= range.end.col ? range.start.col : range.end.col
}

//@ pure
export function rangeCellCount(range: RangeRef): number {
  //@ verify
  const rows = rangeMaxRow(range) - rangeMinRow(range) + 1
  const cols = rangeMaxCol(range) - rangeMinCol(range) + 1
  return rows * cols
}

//@ pure
export function structuralOpValid(
  op: StructuralOp,
  maxRows: number,
  maxCols: number,
): boolean {
  //@ verify
  if (op.tag === "InsertRows") {
    return op.count >= 1 && 0 <= op.at && op.at <= maxRows
  }
  if (op.tag === "DeleteRows") {
    return op.count >= 1 && 0 <= op.at && op.at + op.count <= maxRows
  }
  if (op.tag === "InsertCols") {
    return op.count >= 1 && 0 <= op.at && op.at <= maxCols
  }
  return op.count >= 1 && 0 <= op.at && op.at + op.count <= maxCols
}

// ═══════════════════════════════════════════════════════════════
// Part 2: Verified 1D Axis Maps (Fill & Structural)
// ═══════════════════════════════════════════════════════════════

/**
 * Shift a single coordinate axis for fill.
 * Absolute axis stays fixed; relative axis shifts by signed `delta`.
 * Returns `-1` when the target falls outside `[0, limit)`.
 */
//@ pure
export function fillAxis(
  pos: number,
  abs: boolean,
  delta: number,
  limit: number,
): number {
  //@ verify
  const target = abs ? pos : pos + delta
  if (0 <= target && target < limit) {
    return target
  }
  return -1
}

/**
 * Move a single 1D coordinate under inserting `count >= 1` lines at `at`.
 * Returns `-1` if pushed out of `[0, limit)`.
 */
//@ pure
export function moveAxisInsert(
  pos: number,
  at: number,
  count: number,
  limit: number,
): number {
  //@ verify
  //@ requires 0 <= pos && pos < limit
  //@ requires count >= 1 && 0 <= at && at <= limit
  if (pos < at) {
    return pos
  }
  if (pos + count < limit) {
    return pos + count
  }
  return -1
}

/**
 * Move a single 1D coordinate under deleting `count >= 1` lines starting at `at`.
 * Returns `-1` if `pos` is in the deleted interval `[at, at + count)`.
 */
//@ pure
export function moveAxisDelete(
  pos: number,
  at: number,
  count: number,
): number {
  //@ verify
  //@ requires pos >= 0
  //@ requires count >= 1 && at >= 0
  if (pos < at) {
    return pos
  }
  if (pos < at + count) {
    return -1
  }
  return pos - count
}

/**
 * Exact smallest surviving 1D interval `[newLo, newHi]` for `[lo, hi]`
 * under inserting `count >= 1` lines at `at` within `[0, limit)`.
 */
//@ pure
export function mapRangeAxisInsert(
  lo: number,
  hi: number,
  at: number,
  count: number,
  limit: number,
): AxisSpanTarget {
  //@ verify
  //@ requires 0 <= lo && lo <= hi && hi < limit
  //@ requires count >= 1 && 0 <= at && at <= limit
  if (hi < at) {
    return { tag: "Span", lo, hi }
  }
  if (at <= lo) {
    if (lo + count >= limit) {
      return { tag: "EmptySpan" }
    }
    const newHi = hi + count < limit ? hi + count : limit - 1
    return { tag: "Span", lo: lo + count, hi: newHi }
  }
  // lo < at <= hi: lo always survives at lo
  if (hi + count < limit) {
    return { tag: "Span", lo, hi: hi + count }
  }
  if (at + count < limit) {
    return { tag: "Span", lo, hi: limit - 1 }
  }
  return { tag: "Span", lo, hi: at - 1 }
}

/**
 * Exact smallest surviving 1D interval `[newLo, newHi]` for `[lo, hi]`
 * under deleting `count >= 1` lines starting at `at`.
 */
//@ pure
export function mapRangeAxisDelete(
  lo: number,
  hi: number,
  at: number,
  count: number,
): AxisSpanTarget {
  //@ verify
  //@ requires 0 <= lo && lo <= hi
  //@ requires count >= 1 && at >= 0
  const delEnd = at + count
  if (at <= lo && hi < delEnd) {
    return { tag: "EmptySpan" }
  }
  const newLo = lo < at ? lo : lo >= delEnd ? lo - count : at
  const newHi = hi >= delEnd ? hi - count : hi < at ? hi : at - 1
  return { tag: "Span", lo: newLo, hi: newHi }
}

// ═══════════════════════════════════════════════════════════════
// Part 3: Verified 2D Coordinate, CellRef, and RangeRef Rewriters
// ═══════════════════════════════════════════════════════════════

/** Move a physical cell coordinate under a structural row/column edit. */
//@ pure
export function moveCoordStruct(
  row: number,
  col: number,
  op: StructuralOp,
  maxRows: number,
  maxCols: number,
): CoordTarget {
  //@ verify
  //@ requires inBounds(row, col, maxRows, maxCols)
  //@ requires structuralOpValid(op, maxRows, maxCols)
  if (op.tag === "InsertRows") {
    const nr = moveAxisInsert(row, op.at, op.count, maxRows)
    if (nr < 0) return { tag: "OutOfBounds" }
    return { tag: "Moved", row: nr, col }
  }
  if (op.tag === "DeleteRows") {
    const nr = moveAxisDelete(row, op.at, op.count)
    if (nr < 0) return { tag: "Deleted" }
    return { tag: "Moved", row: nr, col }
  }
  if (op.tag === "InsertCols") {
    const nc = moveAxisInsert(col, op.at, op.count, maxCols)
    if (nc < 0) return { tag: "OutOfBounds" }
    return { tag: "Moved", row, col: nc }
  }
  const nc = moveAxisDelete(col, op.at, op.count)
  if (nc < 0) return { tag: "Deleted" }
  return { tag: "Moved", row, col: nc }
}

/** Rewrite a single cell reference for fill by signed `(dRow, dCol)`. */
//@ pure
export function fillCellRef(
  ref: CellRef,
  dRow: number,
  dCol: number,
  maxRows: number,
  maxCols: number,
): CellRefTarget {
  //@ verify
  const nr = fillAxis(ref.row, ref.absRow, dRow, maxRows)
  const nc = fillAxis(ref.col, ref.absCol, dCol, maxCols)
  if (nr < 0 || nc < 0) {
    return { tag: "BrokenRef" }
  }
  return {
    tag: "Valid",
    ref: { row: nr, col: nc, absRow: ref.absRow, absCol: ref.absCol },
  }
}

/** Rewrite a rectangular range reference for fill by signed `(dRow, dCol)`. */
//@ pure
export function fillRangeRef(
  range: RangeRef,
  dRow: number,
  dCol: number,
  maxRows: number,
  maxCols: number,
): RangeRefTarget {
  //@ verify
  const s = fillCellRef(range.start, dRow, dCol, maxRows, maxCols)
  const e = fillCellRef(range.end, dRow, dCol, maxRows, maxCols)
  if (s.tag === "Valid" && e.tag === "Valid") {
    return { tag: "ValidRange", range: { start: s.ref, end: e.ref } }
  }
  return { tag: "BrokenRange" }
}

/**
 * Rewrite a single cell reference under a structural edit.
 * Dollar signs (`absRow`, `absCol`) are preserved as metadata for future fills
 * and NEVER pin coordinates during structural edits.
 */
//@ pure
export function rewriteCellRefStruct(
  ref: CellRef,
  op: StructuralOp,
  maxRows: number,
  maxCols: number,
): CellRefTarget {
  //@ verify
  //@ requires cellRefInBounds(ref, maxRows, maxCols)
  //@ requires structuralOpValid(op, maxRows, maxCols)
  const moved = moveCoordStruct(ref.row, ref.col, op, maxRows, maxCols)
  if (moved.tag === "Moved") {
    return {
      tag: "Valid",
      ref: {
        row: moved.row,
        col: moved.col,
        absRow: ref.absRow,
        absCol: ref.absCol,
      },
    }
  }
  return { tag: "BrokenRef" }
}

/**
 * Rewrite a rectangular range reference under a structural edit.
 * Computes the exact smallest rectangle containing all moved surviving cells
 * while preserving endpoint orientation and independent `$` flags.
 */
//@ pure
export function rewriteRangeRefStruct(
  range: RangeRef,
  op: StructuralOp,
  maxRows: number,
  maxCols: number,
): RangeRefTarget {
  //@ verify
  //@ requires rangeRefInBounds(range, maxRows, maxCols)
  //@ requires structuralOpValid(op, maxRows, maxCols)
  const rLo = rangeMinRow(range)
  const rHi = rangeMaxRow(range)
  const cLo = rangeMinCol(range)
  const cHi = rangeMaxCol(range)
  const rowOrdered = range.start.row <= range.end.row
  const colOrdered = range.start.col <= range.end.col

  if (op.tag === "InsertRows") {
    const span = mapRangeAxisInsert(rLo, rHi, op.at, op.count, maxRows)
    if (span.tag === "EmptySpan") return { tag: "BrokenRange" }
    const sRow = rowOrdered ? span.lo : span.hi
    const eRow = rowOrdered ? span.hi : span.lo
    return {
      tag: "ValidRange",
      range: {
        start: {
          row: sRow,
          col: range.start.col,
          absRow: range.start.absRow,
          absCol: range.start.absCol,
        },
        end: {
          row: eRow,
          col: range.end.col,
          absRow: range.end.absRow,
          absCol: range.end.absCol,
        },
      },
    }
  }
  if (op.tag === "DeleteRows") {
    const span = mapRangeAxisDelete(rLo, rHi, op.at, op.count)
    if (span.tag === "EmptySpan") return { tag: "BrokenRange" }
    const sRow = rowOrdered ? span.lo : span.hi
    const eRow = rowOrdered ? span.hi : span.lo
    return {
      tag: "ValidRange",
      range: {
        start: {
          row: sRow,
          col: range.start.col,
          absRow: range.start.absRow,
          absCol: range.start.absCol,
        },
        end: {
          row: eRow,
          col: range.end.col,
          absRow: range.end.absRow,
          absCol: range.end.absCol,
        },
      },
    }
  }
  if (op.tag === "InsertCols") {
    const span = mapRangeAxisInsert(cLo, cHi, op.at, op.count, maxCols)
    if (span.tag === "EmptySpan") return { tag: "BrokenRange" }
    const sCol = colOrdered ? span.lo : span.hi
    const eCol = colOrdered ? span.hi : span.lo
    return {
      tag: "ValidRange",
      range: {
        start: {
          row: range.start.row,
          col: sCol,
          absRow: range.start.absRow,
          absCol: range.start.absCol,
        },
        end: {
          row: range.end.row,
          col: eCol,
          absRow: range.end.absRow,
          absCol: range.end.absCol,
        },
      },
    }
  }
  const span = mapRangeAxisDelete(cLo, cHi, op.at, op.count)
  if (span.tag === "EmptySpan") return { tag: "BrokenRange" }
  const sCol = colOrdered ? span.lo : span.hi
  const eCol = colOrdered ? span.hi : span.lo
  return {
    tag: "ValidRange",
    range: {
      start: {
        row: range.start.row,
        col: sCol,
        absRow: range.start.absRow,
        absCol: range.start.absCol,
      },
      end: {
        row: range.end.row,
        col: eCol,
        absRow: range.end.absRow,
        absCol: range.end.absCol,
      },
    },
  }
}

// ═══════════════════════════════════════════════════════════════
// Part 4: Full Source Formula AST Predicates & Rewriters
// ═══════════════════════════════════════════════════════════════

//@ pure
export function formulaRefsInBounds(
  expr: FormulaExpr,
  maxRows: number,
  maxCols: number,
): boolean {
  //@ verify
  if (expr.tag === "FLit") return true
  if (expr.tag === "FCellRef") {
    if (expr.target.tag === "BrokenRef") return true
    return cellRefInBounds(expr.target.ref, maxRows, maxCols)
  }
  if (expr.tag === "FAdd") {
    return (
      formulaRefsInBounds(expr.left, maxRows, maxCols) &&
      formulaRefsInBounds(expr.right, maxRows, maxCols)
    )
  }
  if (expr.tag === "FGreater") {
    return (
      formulaRefsInBounds(expr.left, maxRows, maxCols) &&
      formulaRefsInBounds(expr.right, maxRows, maxCols)
    )
  }
  if (expr.tag === "FIf") {
    return (
      formulaRefsInBounds(expr.test, maxRows, maxCols) &&
      formulaRefsInBounds(expr.yes, maxRows, maxCols) &&
      formulaRefsInBounds(expr.no, maxRows, maxCols)
    )
  }
  if (expr.tag === "FIfError") {
    return (
      formulaRefsInBounds(expr.tryExpr, maxRows, maxCols) &&
      formulaRefsInBounds(expr.fallback, maxRows, maxCols)
    )
  }
  return sumArgsInBounds(expr.args, 0, maxRows, maxCols)
}

//@ pure
function sumArgsInBounds(
  args: SumArg[],
  idx: number,
  maxRows: number,
  maxCols: number,
): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= args.length
  if (idx === args.length) return true
  const a = args[idx]
  const ok =
    a.tag === "SumRange"
      ? rangeRefInBounds(a.range, maxRows, maxCols)
      : formulaRefsInBounds(a.expr, maxRows, maxCols)
  return ok && sumArgsInBounds(args, idx + 1, maxRows, maxCols)
}

//@ pure
export function formulaRangesWithinLimit(
  expr: FormulaExpr,
  maxRangeCells: number,
): boolean {
  //@ verify
  if (expr.tag === "FLit" || expr.tag === "FCellRef") return true
  if (expr.tag === "FAdd") {
    return (
      formulaRangesWithinLimit(expr.left, maxRangeCells) &&
      formulaRangesWithinLimit(expr.right, maxRangeCells)
    )
  }
  if (expr.tag === "FGreater") {
    return (
      formulaRangesWithinLimit(expr.left, maxRangeCells) &&
      formulaRangesWithinLimit(expr.right, maxRangeCells)
    )
  }
  if (expr.tag === "FIf") {
    return (
      formulaRangesWithinLimit(expr.test, maxRangeCells) &&
      formulaRangesWithinLimit(expr.yes, maxRangeCells) &&
      formulaRangesWithinLimit(expr.no, maxRangeCells)
    )
  }
  if (expr.tag === "FIfError") {
    return (
      formulaRangesWithinLimit(expr.tryExpr, maxRangeCells) &&
      formulaRangesWithinLimit(expr.fallback, maxRangeCells)
    )
  }
  return sumArgsWithinLimit(expr.args, 0, maxRangeCells)
}

//@ pure
function sumArgsWithinLimit(
  args: SumArg[],
  idx: number,
  maxRangeCells: number,
): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= args.length
  if (idx === args.length) return true
  const a = args[idx]
  const ok =
    a.tag === "SumRange"
      ? rangeCellCount(a.range) <= maxRangeCells
      : formulaRangesWithinLimit(a.expr, maxRangeCells)
  return ok && sumArgsWithinLimit(args, idx + 1, maxRangeCells)
}

/** Rewrite an entire source formula AST for fill by signed `(dRow, dCol)`. */
//@ pure
export function fillFormula(
  expr: FormulaExpr,
  dRow: number,
  dCol: number,
  maxRows: number,
  maxCols: number,
): FormulaExpr {
  //@ verify
  if (expr.tag === "FLit") return expr
  if (expr.tag === "FCellRef") {
    if (expr.target.tag === "BrokenRef") return expr
    return {
      tag: "FCellRef",
      target: fillCellRef(expr.target.ref, dRow, dCol, maxRows, maxCols),
    }
  }
  if (expr.tag === "FAdd") {
    return {
      tag: "FAdd",
      left: fillFormula(expr.left, dRow, dCol, maxRows, maxCols),
      right: fillFormula(expr.right, dRow, dCol, maxRows, maxCols),
    }
  }
  if (expr.tag === "FGreater") {
    return {
      tag: "FGreater",
      left: fillFormula(expr.left, dRow, dCol, maxRows, maxCols),
      right: fillFormula(expr.right, dRow, dCol, maxRows, maxCols),
    }
  }
  if (expr.tag === "FIf") {
    return {
      tag: "FIf",
      test: fillFormula(expr.test, dRow, dCol, maxRows, maxCols),
      yes: fillFormula(expr.yes, dRow, dCol, maxRows, maxCols),
      no: fillFormula(expr.no, dRow, dCol, maxRows, maxCols),
    }
  }
  if (expr.tag === "FIfError") {
    return {
      tag: "FIfError",
      tryExpr: fillFormula(expr.tryExpr, dRow, dCol, maxRows, maxCols),
      fallback: fillFormula(expr.fallback, dRow, dCol, maxRows, maxCols),
    }
  }
  return {
    tag: "FSum",
    args: fillSumArgs(expr.args, 0, dRow, dCol, maxRows, maxCols),
  }
}

//@ pure
function fillSumArgs(
  args: SumArg[],
  idx: number,
  dRow: number,
  dCol: number,
  maxRows: number,
  maxCols: number,
): SumArg[] {
  //@ verify
  //@ requires 0 <= idx && idx <= args.length
  if (idx === args.length) return []
  const a = args[idx]
  const rest = fillSumArgs(args, idx + 1, dRow, dCol, maxRows, maxCols)
  if (a.tag === "SumRange") {
    const r = fillRangeRef(a.range, dRow, dCol, maxRows, maxCols)
    if (r.tag === "ValidRange") {
      const item: SumArg = { tag: "SumRange", range: r.range }
      return [item, ...rest]
    }
    const broken: SumArg = {
      tag: "SumExpr",
      expr: { tag: "FCellRef", target: { tag: "BrokenRef" } },
    }
    return [broken, ...rest]
  }
  const item: SumArg = {
    tag: "SumExpr",
    expr: fillFormula(a.expr, dRow, dCol, maxRows, maxCols),
  }
  return [item, ...rest]
}

/** Rewrite an entire source formula AST under a structural row/column edit. */
//@ pure
export function rewriteFormulaStruct(
  expr: FormulaExpr,
  op: StructuralOp,
  maxRows: number,
  maxCols: number,
): FormulaExpr {
  //@ verify
  //@ requires formulaRefsInBounds(expr, maxRows, maxCols)
  //@ requires structuralOpValid(op, maxRows, maxCols)
  if (expr.tag === "FLit") return expr
  if (expr.tag === "FCellRef") {
    if (expr.target.tag === "BrokenRef") return expr
    return {
      tag: "FCellRef",
      target: rewriteCellRefStruct(expr.target.ref, op, maxRows, maxCols),
    }
  }
  if (expr.tag === "FAdd") {
    return {
      tag: "FAdd",
      left: rewriteFormulaStruct(expr.left, op, maxRows, maxCols),
      right: rewriteFormulaStruct(expr.right, op, maxRows, maxCols),
    }
  }
  if (expr.tag === "FGreater") {
    return {
      tag: "FGreater",
      left: rewriteFormulaStruct(expr.left, op, maxRows, maxCols),
      right: rewriteFormulaStruct(expr.right, op, maxRows, maxCols),
    }
  }
  if (expr.tag === "FIf") {
    return {
      tag: "FIf",
      test: rewriteFormulaStruct(expr.test, op, maxRows, maxCols),
      yes: rewriteFormulaStruct(expr.yes, op, maxRows, maxCols),
      no: rewriteFormulaStruct(expr.no, op, maxRows, maxCols),
    }
  }
  if (expr.tag === "FIfError") {
    return {
      tag: "FIfError",
      tryExpr: rewriteFormulaStruct(expr.tryExpr, op, maxRows, maxCols),
      fallback: rewriteFormulaStruct(expr.fallback, op, maxRows, maxCols),
    }
  }
  return {
    tag: "FSum",
    args: rewriteSumArgsStruct(expr.args, 0, op, maxRows, maxCols),
  }
}

//@ pure
function rewriteSumArgsStruct(
  args: SumArg[],
  idx: number,
  op: StructuralOp,
  maxRows: number,
  maxCols: number,
): SumArg[] {
  //@ verify
  //@ requires 0 <= idx && idx <= args.length
  //@ requires sumArgsInBounds(args, idx, maxRows, maxCols)
  //@ requires structuralOpValid(op, maxRows, maxCols)
  if (idx === args.length) return []
  const a = args[idx]
  const rest = rewriteSumArgsStruct(args, idx + 1, op, maxRows, maxCols)
  if (a.tag === "SumRange") {
    const r = rewriteRangeRefStruct(a.range, op, maxRows, maxCols)
    if (r.tag === "ValidRange") {
      const item: SumArg = { tag: "SumRange", range: r.range }
      return [item, ...rest]
    }
    const broken: SumArg = {
      tag: "SumExpr",
      expr: { tag: "FCellRef", target: { tag: "BrokenRef" } },
    }
    return [broken, ...rest]
  }
  const item: SumArg = {
    tag: "SumExpr",
    expr: rewriteFormulaStruct(a.expr, op, maxRows, maxCols),
  }
  return [item, ...rest]
}
