// Mechanized Spreadsheet Coordinate, Fill, and Structural Rewrite Proofs (`continuo-lemmascript` M3).
//
// Proves every coordinate and formula-rewrite obligation in DESIGN.md §6 with zero axioms:
//   1. Fill per-axis soundness, mixed-reference table, identity, invertibility, in-bounds preservation
//   2. Structural single-cell soundness (dollar flags never pin coordinates; exact moved target or BrokenRef)
//   3. Structural 1D & 2D range minimal bounding-box soundness (containment, tightness, interior insertion,
//      partial contraction, empty -> BrokenRange, flag preservation)
//   4. Formula-level structural in-bounds preservation

// ── 0. Canonical Formula AST Depth (matches `formulaAstDepth` in `sheet.ts`) ─

ghost function MaxNat(a: nat, b: nat): nat
{
  if a >= b then a else b
}

ghost function FormulaDepth(expr: FormulaExpr): nat
  decreases expr
{
  match expr {
    case FLit(_) => 0
    case FCellRef(_) => 0
    case FAdd(l, r) => 1 + MaxNat(FormulaDepth(l), FormulaDepth(r))
    case FGreater(l, r) => 1 + MaxNat(FormulaDepth(l), FormulaDepth(r))
    case FIf(t, y, n) => 1 + MaxNat(FormulaDepth(t), MaxNat(FormulaDepth(y), FormulaDepth(n)))
    case FIfError(e, fb) => 1 + MaxNat(FormulaDepth(e), FormulaDepth(fb))
    case FSum(args) => 1 + SumArgsMaxDepth(args, 0)
  }
}

ghost function SumArgDepth(a: SumArg): nat
  decreases a
{
  match a {
    case SumRange(_) => 0
    case SumExpr(e) => FormulaDepth(e)
  }
}

ghost function SumArgsMaxDepth(args: seq<SumArg>, idx: int): nat
  requires 0 <= idx <= |args|
  decreases args, |args| - idx
{
  if idx == |args| then 0
  else MaxNat(SumArgDepth(args[idx]), SumArgsMaxDepth(args, idx + 1))
}

lemma SumArgsMaxDepthEq(a: seq<SumArg>, b: seq<SumArg>, idx: int)
  requires |a| == |b| && 0 <= idx <= |a|
  requires forall i :: idx <= i < |a| ==> SumArgDepth(a[i]) == SumArgDepth(b[i])
  ensures SumArgsMaxDepth(a, idx) == SumArgsMaxDepth(b, idx)
  decreases |a| - idx
{
  if idx < |a| {
    SumArgsMaxDepthEq(a, b, idx + 1);
  }
}

// ── 1. Fill Coordinate Laws ──────────────────────────────────────────────────

/**
 * Theorem (Fill Per-Axis Soundness — DESIGN.md §6):
 * Relative axes shift by the signed displacement (dRow, dCol); absolute axes stay fixed;
 * any out-of-bounds result becomes BrokenRef; valid targets preserve exact `$` flags.
 */
lemma FillCellRefPerAxisSound(
  ref: CellRef,
  dRow: int,
  dCol: int,
  maxRows: int,
  maxCols: int
)
  ensures var targetRow := if ref.absRow then ref.row else ref.row + dRow;
    var targetCol := if ref.absCol then ref.col else ref.col + dCol;
    var res := fillCellRef(ref, dRow, dCol, maxRows, maxCols);
    if inBounds(targetRow, targetCol, maxRows, maxCols) then
      res == Valid(CellRef(targetRow, targetCol, ref.absRow, ref.absCol)) &&
      cellRefInBounds(res.ref, maxRows, maxCols)
    else
      res == CellRefTarget.BrokenRef
{
}

/**
 * Theorem (Mixed-Reference Fill Table — DESIGN.md §6):
 * Verifies all four combinations (=A1, =$A1, =A$1, =$A$1) filled one row down
 * and one column right, plus signed negative fills (up/left) and out-of-bounds -> BrokenRef.
 */
lemma FillMixedReferenceTable(maxRows: int, maxCols: int)
  requires maxRows >= 2 && maxCols >= 2
  ensures fillCellRef(CellRef(0, 0, false, false), 1, 1, maxRows, maxCols) == Valid(CellRef(1, 1, false, false))
  ensures fillCellRef(CellRef(0, 0, false, true), 1, 1, maxRows, maxCols)  == Valid(CellRef(1, 0, false, true))
  ensures fillCellRef(CellRef(0, 0, true, false), 1, 1, maxRows, maxCols)  == Valid(CellRef(0, 1, true, false))
  ensures fillCellRef(CellRef(0, 0, true, true), 1, 1, maxRows, maxCols)   == Valid(CellRef(0, 0, true, true))
  // Negative (up/left) signed displacement:
  ensures fillCellRef(CellRef(1, 1, false, false), -1, -1, maxRows, maxCols) == Valid(CellRef(0, 0, false, false))
  ensures fillCellRef(CellRef(0, 0, false, false), -1, 0, maxRows, maxCols)  == CellRefTarget.BrokenRef
  ensures fillCellRef(CellRef(0, 0, false, false), 0, -1, maxRows, maxCols)  == CellRefTarget.BrokenRef
  ensures fillCellRef(CellRef(0, 0, true, false), -1, 0, maxRows, maxCols)   == Valid(CellRef(0, 0, true, false))
{
}

/**
 * Theorem (Fill Invertibility):
 * Filling a valid reference by `(dRow, dCol)` and then by `(-dRow, -dCol)`
 * restores the exact original `CellRef` (coordinates and flags) whenever the
 * intermediate target stayed in bounds.
 */
lemma FillCellRefInvertible(
  ref: CellRef,
  dRow: int,
  dCol: int,
  maxRows: int,
  maxCols: int
)
  requires cellRefInBounds(ref, maxRows, maxCols)
  requires fillCellRef(ref, dRow, dCol, maxRows, maxCols).Valid?
  ensures var mid := fillCellRef(ref, dRow, dCol, maxRows, maxCols).ref;
    fillCellRef(mid, -dRow, -dCol, maxRows, maxCols) == Valid(ref)
{
}

lemma FillFormulaZeroIsIdentity(
  expr: FormulaExpr,
  maxRows: int,
  maxCols: int
)
  requires formulaRefsInBounds(expr, maxRows, maxCols)
  ensures fillFormula(expr, 0, 0, maxRows, maxCols) == expr
  decreases expr
{
  match expr {
    case FLit(_) =>
    case FCellRef(t) =>
    case FAdd(l, r) =>
      FillFormulaZeroIsIdentity(l, maxRows, maxCols);
      FillFormulaZeroIsIdentity(r, maxRows, maxCols);
    case FGreater(l, r) =>
      FillFormulaZeroIsIdentity(l, maxRows, maxCols);
      FillFormulaZeroIsIdentity(r, maxRows, maxCols);
    case FIf(t, y, n) =>
      FillFormulaZeroIsIdentity(t, maxRows, maxCols);
      FillFormulaZeroIsIdentity(y, maxRows, maxCols);
      FillFormulaZeroIsIdentity(n, maxRows, maxCols);
    case FIfError(e, fb) =>
      FillFormulaZeroIsIdentity(e, maxRows, maxCols);
      FillFormulaZeroIsIdentity(fb, maxRows, maxCols);
    case FSum(args) =>
      var out := fillFormula(expr, 0, 0, maxRows, maxCols).args;
      forall i | 0 <= i < |args|
        ensures out[i] == args[i]
      {
        FillSumArgZeroIsIdentity(args[i], maxRows, maxCols);
      }
      assert out == args;
  }
}

lemma FillSumArgZeroIsIdentity(
  a: SumArg,
  maxRows: int,
  maxCols: int
)
  requires sumArgInBounds(a, maxRows, maxCols)
  ensures fillSumArg(a, 0, 0, maxRows, maxCols) == a
  decreases a
{
  if a.SumExpr? {
    FillFormulaZeroIsIdentity(a.expr, maxRows, maxCols);
  }
}

lemma FillFormulaPreservesInBounds(
  expr: FormulaExpr,
  dRow: int,
  dCol: int,
  maxRows: int,
  maxCols: int
)
  ensures formulaRefsInBounds(fillFormula(expr, dRow, dCol, maxRows, maxCols), maxRows, maxCols)
  decreases expr
{
  match expr {
    case FLit(_) =>
    case FCellRef(_) =>
    case FAdd(l, r) =>
      FillFormulaPreservesInBounds(l, dRow, dCol, maxRows, maxCols);
      FillFormulaPreservesInBounds(r, dRow, dCol, maxRows, maxCols);
    case FGreater(l, r) =>
      FillFormulaPreservesInBounds(l, dRow, dCol, maxRows, maxCols);
      FillFormulaPreservesInBounds(r, dRow, dCol, maxRows, maxCols);
    case FIf(t, y, n) =>
      FillFormulaPreservesInBounds(t, dRow, dCol, maxRows, maxCols);
      FillFormulaPreservesInBounds(y, dRow, dCol, maxRows, maxCols);
      FillFormulaPreservesInBounds(n, dRow, dCol, maxRows, maxCols);
    case FIfError(e, fb) =>
      FillFormulaPreservesInBounds(e, dRow, dCol, maxRows, maxCols);
      FillFormulaPreservesInBounds(fb, dRow, dCol, maxRows, maxCols);
    case FSum(args) =>
      var out := fillFormula(expr, dRow, dCol, maxRows, maxCols).args;
      forall a | a in out
        ensures sumArgInBounds(a, maxRows, maxCols)
      {
        var i :| 0 <= i < |args| && a == fillSumArg(args[i], dRow, dCol, maxRows, maxCols);
        FillSumArgPreservesInBounds(args[i], dRow, dCol, maxRows, maxCols);
      }
  }
}

lemma FillSumArgPreservesInBounds(
  a: SumArg,
  dRow: int,
  dCol: int,
  maxRows: int,
  maxCols: int
)
  ensures sumArgInBounds(fillSumArg(a, dRow, dCol, maxRows, maxCols), maxRows, maxCols)
  decreases a
{
  if a.SumExpr? {
    FillFormulaPreservesInBounds(a.expr, dRow, dCol, maxRows, maxCols);
  }
}

/**
 * Theorem (Fill Depth Invariance):
 * Filling a formula NEVER changes its canonical AST depth (even when an
 * out-of-bounds `SumRange` rewrites to `SumExpr(FCellRef(BrokenRef))`),
 * so a valid workbook can never become unloadable after a fill.
 */
lemma FillFormulaPreservesDepth(
  expr: FormulaExpr,
  dRow: int,
  dCol: int,
  maxRows: int,
  maxCols: int
)
  ensures FormulaDepth(fillFormula(expr, dRow, dCol, maxRows, maxCols)) == FormulaDepth(expr)
  decreases expr
{
  match expr {
    case FLit(_) =>
    case FCellRef(_) =>
    case FAdd(l, r) =>
      FillFormulaPreservesDepth(l, dRow, dCol, maxRows, maxCols);
      FillFormulaPreservesDepth(r, dRow, dCol, maxRows, maxCols);
    case FGreater(l, r) =>
      FillFormulaPreservesDepth(l, dRow, dCol, maxRows, maxCols);
      FillFormulaPreservesDepth(r, dRow, dCol, maxRows, maxCols);
    case FIf(t, y, n) =>
      FillFormulaPreservesDepth(t, dRow, dCol, maxRows, maxCols);
      FillFormulaPreservesDepth(y, dRow, dCol, maxRows, maxCols);
      FillFormulaPreservesDepth(n, dRow, dCol, maxRows, maxCols);
    case FIfError(e, fb) =>
      FillFormulaPreservesDepth(e, dRow, dCol, maxRows, maxCols);
      FillFormulaPreservesDepth(fb, dRow, dCol, maxRows, maxCols);
    case FSum(args) =>
      var out := fillFormula(expr, dRow, dCol, maxRows, maxCols).args;
      forall i | 0 <= i < |args|
        ensures SumArgDepth(out[i]) == SumArgDepth(args[i])
      {
        FillSumArgPreservesDepth(args[i], dRow, dCol, maxRows, maxCols);
      }
      SumArgsMaxDepthEq(out, args, 0);
  }
}

lemma FillSumArgPreservesDepth(
  a: SumArg,
  dRow: int,
  dCol: int,
  maxRows: int,
  maxCols: int
)
  ensures SumArgDepth(fillSumArg(a, dRow, dCol, maxRows, maxCols)) == SumArgDepth(a)
  decreases a
{
  if a.SumExpr? {
    FillFormulaPreservesDepth(a.expr, dRow, dCol, maxRows, maxCols);
  }
}

// ── 2. Structural Coordinate & Single-Cell Rewrite Laws ──────────────────────

lemma MoveCoordStructInBounds(
  row: int,
  col: int,
  op: StructuralOp,
  maxRows: int,
  maxCols: int
)
  requires inBounds(row, col, maxRows, maxCols)
  requires structuralOpValid(op, maxRows, maxCols)
  ensures var m := moveCoordStruct(row, col, op, maxRows, maxCols);
    m.Moved? ==> inBounds(m.row, m.col, maxRows, maxCols)
{
}

lemma MoveCoordStructInjective(
  r1: int, c1: int,
  r2: int, c2: int,
  op: StructuralOp,
  maxRows: int,
  maxCols: int
)
  requires inBounds(r1, c1, maxRows, maxCols) && inBounds(r2, c2, maxRows, maxCols)
  requires structuralOpValid(op, maxRows, maxCols)
  requires moveCoordStruct(r1, c1, op, maxRows, maxCols).Moved?
  requires moveCoordStruct(r1, c1, op, maxRows, maxCols) == moveCoordStruct(r2, c2, op, maxRows, maxCols)
  ensures r1 == r2 && c1 == c2
{
}

/**
 * Theorem (Structural Single-Cell Rewrite Soundness — DESIGN.md §6):
 * For every in-bounds cell reference (with ANY `$` flags) and every valid
 * structural edit, rewriting then resolving yields the exact moved target
 * whenever the target survives, and BrokenRef iff the target was deleted or
 * moved out of bounds. Dollar flags are preserved as metadata without pinning.
 */
lemma RewriteCellRefStructSound(
  ref: CellRef,
  op: StructuralOp,
  maxRows: int,
  maxCols: int
)
  requires cellRefInBounds(ref, maxRows, maxCols)
  requires structuralOpValid(op, maxRows, maxCols)
  ensures var m := moveCoordStruct(ref.row, ref.col, op, maxRows, maxCols);
    var res := rewriteCellRefStruct(ref, op, maxRows, maxCols);
    (res.Valid? <==> m.Moved?) &&
    (res.Valid? ==>
      res.ref.row == m.row &&
      res.ref.col == m.col &&
      res.ref.absRow == ref.absRow &&
      res.ref.absCol == ref.absCol &&
      cellRefInBounds(res.ref, maxRows, maxCols))
{
}

/**
 * Theorem (Dollar Flags Never Pin Structural Moves — DESIGN.md §6):
 * Absolute flags (`$`) govern fill, never structural insert/delete.
 */
lemma RewriteCellRefStructIgnoresDollarFlags(
  row: int, col: int,
  absRow1: bool, absCol1: bool,
  absRow2: bool, absCol2: bool,
  op: StructuralOp,
  maxRows: int,
  maxCols: int
)
  requires inBounds(row, col, maxRows, maxCols)
  requires structuralOpValid(op, maxRows, maxCols)
  ensures var r1 := rewriteCellRefStruct(CellRef(row, col, absRow1, absCol1), op, maxRows, maxCols);
    var r2 := rewriteCellRefStruct(CellRef(row, col, absRow2, absCol2), op, maxRows, maxCols);
    (r1.Valid? <==> r2.Valid?) &&
    (r1.Valid? ==> r1.ref.row == r2.ref.row && r1.ref.col == r2.ref.col)
{
}

// ── 3. Structural 1D & 2D Range Bounding-Box Laws ────────────────────────────

/**
 * Theorem (1D Insert Exact Minimal Surviving Span):
 * `mapRangeAxisInsert` produces EmptySpan iff no index in `[lo, hi]` survives,
 * and otherwise produces the EXACT smallest interval `[newLo, newHi]` containing
 * every surviving index's moved position (both endpoints are achieved by survivors).
 */
lemma MapRangeAxisInsertExact(
  lo: int,
  hi: int,
  at: int,
  count: int,
  limit: int
)
  requires 0 <= lo && lo <= hi && hi < limit
  requires count >= 1 && 0 <= at && at <= limit
  ensures var res := mapRangeAxisInsert(lo, hi, at, count, limit);
    (res.EmptySpan? <==> (forall p :: lo <= p <= hi ==> moveAxisInsert(p, at, count, limit) < 0)) &&
    (res.Span? ==>
      0 <= res.lo <= res.hi < limit &&
      (forall p :: lo <= p <= hi && moveAxisInsert(p, at, count, limit) >= 0 ==>
        res.lo <= moveAxisInsert(p, at, count, limit) <= res.hi) &&
      (exists pMin :: lo <= pMin <= hi && moveAxisInsert(pMin, at, count, limit) == res.lo) &&
      (exists pMax :: lo <= pMax <= hi && moveAxisInsert(pMax, at, count, limit) == res.hi))
{
  var res := mapRangeAxisInsert(lo, hi, at, count, limit);
  if hi < at {
    assert moveAxisInsert(lo, at, count, limit) == lo;
    assert moveAxisInsert(hi, at, count, limit) == hi;
  } else if at <= lo {
    if lo + count >= limit {
      forall p | lo <= p <= hi
        ensures moveAxisInsert(p, at, count, limit) < 0
      {
      }
    } else {
      assert moveAxisInsert(lo, at, count, limit) == lo + count;
      if hi + count < limit {
        assert moveAxisInsert(hi, at, count, limit) == hi + count;
      } else {
        var pMax := limit - 1 - count;
        assert lo <= pMax <= hi;
        assert moveAxisInsert(pMax, at, count, limit) == limit - 1;
      }
    }
  } else {
    // lo < at <= hi
    assert moveAxisInsert(lo, at, count, limit) == lo;
    if hi + count < limit {
      assert moveAxisInsert(hi, at, count, limit) == hi + count;
    } else if at + count < limit {
      var pMax := limit - 1 - count;
      assert at <= pMax <= hi;
      assert moveAxisInsert(pMax, at, count, limit) == limit - 1;
    } else {
      var pMax := at - 1;
      assert lo <= pMax < at;
      assert moveAxisInsert(pMax, at, count, limit) == at - 1;
    }
  }
}

/**
 * Theorem (1D Delete Exact Minimal Surviving Span):
 * `mapRangeAxisDelete` produces EmptySpan iff the entire `[lo, hi]` interval was
 * deleted, and otherwise produces the EXACT smallest interval `[newLo, newHi]`
 * containing every surviving index's moved position.
 */
lemma MapRangeAxisDeleteExact(
  lo: int,
  hi: int,
  at: int,
  count: int,
  limit: int
)
  requires 0 <= lo && lo <= hi && hi < limit
  requires count >= 1 && 0 <= at && at + count <= limit
  ensures var res := mapRangeAxisDelete(lo, hi, at, count);
    (res.EmptySpan? <==> (forall p :: lo <= p <= hi ==> moveAxisDelete(p, at, count) < 0)) &&
    (res.Span? ==>
      0 <= res.lo <= res.hi < limit &&
      (forall p :: lo <= p <= hi && moveAxisDelete(p, at, count) >= 0 ==>
        res.lo <= moveAxisDelete(p, at, count) <= res.hi) &&
      (exists pMin :: lo <= pMin <= hi && moveAxisDelete(pMin, at, count) == res.lo) &&
      (exists pMax :: lo <= pMax <= hi && moveAxisDelete(pMax, at, count) == res.hi))
{
  var delEnd := at + count;
  if at <= lo && hi < delEnd {
    forall p | lo <= p <= hi
      ensures moveAxisDelete(p, at, count) < 0
    {
    }
  } else {
    if lo < at {
      assert moveAxisDelete(lo, at, count) == lo;
    } else if lo >= delEnd {
      assert moveAxisDelete(lo, at, count) == lo - count;
    } else {
      assert lo <= delEnd <= hi;
      assert moveAxisDelete(delEnd, at, count) == at;
    }
    if hi >= delEnd {
      assert moveAxisDelete(hi, at, count) == hi - count;
    } else if hi < at {
      assert moveAxisDelete(hi, at, count) == hi;
    } else {
      assert lo <= at - 1 <= hi;
      assert moveAxisDelete(at - 1, at, count) == at - 1;
    }
  }
}

ghost predicate CellInRange(range: RangeRef, r: int, c: int)
{
  rangeMinRow(range) <= r <= rangeMaxRow(range) &&
  rangeMinCol(range) <= c <= rangeMaxCol(range)
}

/**
 * Theorem (2D Rectangular Range Exact Bounding-Box Soundness — DESIGN.md §6):
 * For every in-bounds rectangular range and every valid structural edit:
 *   1. `rewriteRangeRefStruct` yields `BrokenRange` iff NO cell in the range survives.
 *   2. Otherwise it yields an in-bounds `ValidRange(out)` that:
 *      - contains the moved position of EVERY surviving cell in `range`,
 *      - is MINIMAL (each of its four bounding edges `minRow`, `maxRow`, `minCol`, `maxCol`
 *        is achieved by at least one surviving cell from `range`),
 *      - preserves all four independent `$` flags on `start` and `end`.
 */
lemma RewriteRangeRefStructBoundingBox(
  range: RangeRef,
  op: StructuralOp,
  maxRows: int,
  maxCols: int
)
  requires rangeRefInBounds(range, maxRows, maxCols)
  requires structuralOpValid(op, maxRows, maxCols)
  ensures var res := rewriteRangeRefStruct(range, op, maxRows, maxCols);
    (res.BrokenRange? <==>
      (forall r, c :: CellInRange(range, r, c) ==> !moveCoordStruct(r, c, op, maxRows, maxCols).Moved?)) &&
    (res.ValidRange? ==>
      rangeRefInBounds(res.range, maxRows, maxCols) &&
      res.range.start.absRow == range.start.absRow &&
      res.range.start.absCol == range.start.absCol &&
      res.range.end.absRow == range.end.absRow &&
      res.range.end.absCol == range.end.absCol &&
      // Containment: every surviving cell in `range` lands inside `res.range`
      (forall r, c :: CellInRange(range, r, c) && moveCoordStruct(r, c, op, maxRows, maxCols).Moved? ==>
        var m := moveCoordStruct(r, c, op, maxRows, maxCols);
        CellInRange(res.range, m.row, m.col)) &&
      // Tightness: all four edges of `res.range` are achieved by moved survivors from `range`
      (exists r, c :: CellInRange(range, r, c) && moveCoordStruct(r, c, op, maxRows, maxCols).Moved? &&
        moveCoordStruct(r, c, op, maxRows, maxCols).row == rangeMinRow(res.range)) &&
      (exists r, c :: CellInRange(range, r, c) && moveCoordStruct(r, c, op, maxRows, maxCols).Moved? &&
        moveCoordStruct(r, c, op, maxRows, maxCols).row == rangeMaxRow(res.range)) &&
      (exists r, c :: CellInRange(range, r, c) && moveCoordStruct(r, c, op, maxRows, maxCols).Moved? &&
        moveCoordStruct(r, c, op, maxRows, maxCols).col == rangeMinCol(res.range)) &&
      (exists r, c :: CellInRange(range, r, c) && moveCoordStruct(r, c, op, maxRows, maxCols).Moved? &&
        moveCoordStruct(r, c, op, maxRows, maxCols).col == rangeMaxCol(res.range)))
{
  var rLo := rangeMinRow(range);
  var rHi := rangeMaxRow(range);
  var cLo := rangeMinCol(range);
  var cHi := rangeMaxCol(range);
  match op {
    case InsertRows(at, count) =>
      MapRangeAxisInsertExact(rLo, rHi, at, count, maxRows);
      var span := mapRangeAxisInsert(rLo, rHi, at, count, maxRows);
      if span.Span? {
        var pMin :| rLo <= pMin <= rHi && moveAxisInsert(pMin, at, count, maxRows) == span.lo;
        var pMax :| rLo <= pMax <= rHi && moveAxisInsert(pMax, at, count, maxRows) == span.hi;
        assert CellInRange(range, pMin, cLo) && moveCoordStruct(pMin, cLo, op, maxRows, maxCols) == Moved(span.lo, cLo);
        assert CellInRange(range, pMax, cHi) && moveCoordStruct(pMax, cHi, op, maxRows, maxCols) == Moved(span.hi, cHi);
      }
    case DeleteRows(at, count) =>
      MapRangeAxisDeleteExact(rLo, rHi, at, count, maxRows);
      var span := mapRangeAxisDelete(rLo, rHi, at, count);
      if span.Span? {
        var pMin :| rLo <= pMin <= rHi && moveAxisDelete(pMin, at, count) == span.lo;
        var pMax :| rLo <= pMax <= rHi && moveAxisDelete(pMax, at, count) == span.hi;
        assert CellInRange(range, pMin, cLo) && moveCoordStruct(pMin, cLo, op, maxRows, maxCols) == Moved(span.lo, cLo);
        assert CellInRange(range, pMax, cHi) && moveCoordStruct(pMax, cHi, op, maxRows, maxCols) == Moved(span.hi, cHi);
      }
    case InsertCols(at, count) =>
      MapRangeAxisInsertExact(cLo, cHi, at, count, maxCols);
      var span := mapRangeAxisInsert(cLo, cHi, at, count, maxCols);
      if span.Span? {
        var pMin :| cLo <= pMin <= cHi && moveAxisInsert(pMin, at, count, maxCols) == span.lo;
        var pMax :| cLo <= pMax <= cHi && moveAxisInsert(pMax, at, count, maxCols) == span.hi;
        assert CellInRange(range, rLo, pMin) && moveCoordStruct(rLo, pMin, op, maxRows, maxCols) == Moved(rLo, span.lo);
        assert CellInRange(range, rHi, pMax) && moveCoordStruct(rHi, pMax, op, maxRows, maxCols) == Moved(rHi, span.hi);
      }
    case DeleteCols(at, count) =>
      MapRangeAxisDeleteExact(cLo, cHi, at, count, maxCols);
      var span := mapRangeAxisDelete(cLo, cHi, at, count);
      if span.Span? {
        var pMin :| cLo <= pMin <= cHi && moveAxisDelete(pMin, at, count) == span.lo;
        var pMax :| cLo <= pMax <= cHi && moveAxisDelete(pMax, at, count) == span.hi;
        assert CellInRange(range, rLo, pMin) && moveCoordStruct(rLo, pMin, op, maxRows, maxCols) == Moved(rLo, span.lo);
        assert CellInRange(range, rHi, pMax) && moveCoordStruct(rHi, pMax, op, maxRows, maxCols) == Moved(rHi, span.hi);
      }
  }
}

/**
 * Corollary (Interior Row Insertion Expands Range — DESIGN.md §6):
 * Inserting rows strictly inside a range includes the newly inserted rows.
 */
lemma InteriorInsertRowsExpandsRange(
  range: RangeRef,
  at: int,
  count: int,
  maxRows: int,
  maxCols: int
)
  requires rangeRefInBounds(range, maxRows, maxCols)
  requires count >= 1 && rangeMinRow(range) < at <= rangeMaxRow(range)
  requires rangeMaxRow(range) + count < maxRows
  ensures var res := rewriteRangeRefStruct(range, InsertRows(at, count), maxRows, maxCols);
    res.ValidRange? &&
    rangeMinRow(res.range) == rangeMinRow(range) &&
    rangeMaxRow(res.range) == rangeMaxRow(range) + count
{
}

// ── 4. Formula-Level Structural In-Bounds Preservation ───────────────────────

lemma RewriteFormulaStructPreservesInBounds(
  expr: FormulaExpr,
  op: StructuralOp,
  maxRows: int,
  maxCols: int
)
  requires formulaRefsInBounds(expr, maxRows, maxCols)
  requires structuralOpValid(op, maxRows, maxCols)
  ensures formulaRefsInBounds(rewriteFormulaStruct(expr, op, maxRows, maxCols), maxRows, maxCols)
  decreases expr
{
  match expr {
    case FLit(_) =>
    case FCellRef(t) =>
      if t.Valid? {
        RewriteCellRefStructSound(t.ref, op, maxRows, maxCols);
      }
    case FAdd(l, r) =>
      RewriteFormulaStructPreservesInBounds(l, op, maxRows, maxCols);
      RewriteFormulaStructPreservesInBounds(r, op, maxRows, maxCols);
    case FGreater(l, r) =>
      RewriteFormulaStructPreservesInBounds(l, op, maxRows, maxCols);
      RewriteFormulaStructPreservesInBounds(r, op, maxRows, maxCols);
    case FIf(t, y, n) =>
      RewriteFormulaStructPreservesInBounds(t, op, maxRows, maxCols);
      RewriteFormulaStructPreservesInBounds(y, op, maxRows, maxCols);
      RewriteFormulaStructPreservesInBounds(n, op, maxRows, maxCols);
    case FIfError(e, fb) =>
      RewriteFormulaStructPreservesInBounds(e, op, maxRows, maxCols);
      RewriteFormulaStructPreservesInBounds(fb, op, maxRows, maxCols);
    case FSum(args) =>
      var out := rewriteFormulaStruct(expr, op, maxRows, maxCols).args;
      forall a | a in out
        ensures sumArgInBounds(a, maxRows, maxCols)
      {
        var i :| 0 <= i < |args| && a == rewriteSumArgStruct(args[i], op, maxRows, maxCols);
        RewriteSumArgStructPreservesInBounds(args[i], op, maxRows, maxCols);
      }
  }
}

lemma RewriteSumArgStructPreservesInBounds(
  a: SumArg,
  op: StructuralOp,
  maxRows: int,
  maxCols: int
)
  requires sumArgInBounds(a, maxRows, maxCols)
  requires structuralOpValid(op, maxRows, maxCols)
  ensures sumArgInBounds(rewriteSumArgStruct(a, op, maxRows, maxCols), maxRows, maxCols)
  decreases a
{
  if a.SumRange? {
    RewriteRangeRefStructBoundingBox(a.range, op, maxRows, maxCols);
  } else {
    RewriteFormulaStructPreservesInBounds(a.expr, op, maxRows, maxCols);
  }
}

/**
 * Theorem (Structural Rewrite Depth Invariance):
 * Structural row/column edits NEVER change a formula's canonical AST depth
 * (even when a deleted `SumRange` rewrites to `SumExpr(FCellRef(BrokenRef))`),
 * so a valid workbook can never become unloadable after a structural edit.
 */
lemma RewriteFormulaStructPreservesDepth(
  expr: FormulaExpr,
  op: StructuralOp,
  maxRows: int,
  maxCols: int
)
  requires formulaRefsInBounds(expr, maxRows, maxCols)
  requires structuralOpValid(op, maxRows, maxCols)
  ensures FormulaDepth(rewriteFormulaStruct(expr, op, maxRows, maxCols)) == FormulaDepth(expr)
  decreases expr
{
  match expr {
    case FLit(_) =>
    case FCellRef(_) =>
    case FAdd(l, r) =>
      RewriteFormulaStructPreservesDepth(l, op, maxRows, maxCols);
      RewriteFormulaStructPreservesDepth(r, op, maxRows, maxCols);
    case FGreater(l, r) =>
      RewriteFormulaStructPreservesDepth(l, op, maxRows, maxCols);
      RewriteFormulaStructPreservesDepth(r, op, maxRows, maxCols);
    case FIf(t, y, n) =>
      RewriteFormulaStructPreservesDepth(t, op, maxRows, maxCols);
      RewriteFormulaStructPreservesDepth(y, op, maxRows, maxCols);
      RewriteFormulaStructPreservesDepth(n, op, maxRows, maxCols);
    case FIfError(e, fb) =>
      RewriteFormulaStructPreservesDepth(e, op, maxRows, maxCols);
      RewriteFormulaStructPreservesDepth(fb, op, maxRows, maxCols);
    case FSum(args) =>
      var out := rewriteFormulaStruct(expr, op, maxRows, maxCols).args;
      forall i | 0 <= i < |args|
        ensures SumArgDepth(out[i]) == SumArgDepth(args[i])
      {
        RewriteSumArgStructPreservesDepth(args[i], op, maxRows, maxCols);
      }
      SumArgsMaxDepthEq(out, args, 0);
  }
}

lemma RewriteSumArgStructPreservesDepth(
  a: SumArg,
  op: StructuralOp,
  maxRows: int,
  maxCols: int
)
  requires sumArgInBounds(a, maxRows, maxCols)
  requires structuralOpValid(op, maxRows, maxCols)
  ensures SumArgDepth(rewriteSumArgStruct(a, op, maxRows, maxCols)) == SumArgDepth(a)
  decreases a
{
  if a.SumExpr? {
    RewriteFormulaStructPreservesDepth(a.expr, op, maxRows, maxCols);
  }
}
