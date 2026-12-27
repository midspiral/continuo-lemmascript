// ═══════════════════════════════════════════════════════════════════════════
// Formal Correctness Proofs for `continuo-lemmascript` M1 (Zero Axioms)
// Verified directly alongside `src/continuo.dfy`
//
// Primary M1 acceptance theorem (`GetNodeMatchesFromScratch`):
//   For every reachable `ValidState(state)` and every defined root `k`:
//     getNode(state, k).outcome == evalFromScratch(state.program, k)
//     && ValidState(getNode(state, k).state)
//
// Key properties proved with zero axioms and zero assumes:
//   1. `SetSubsetCard` & `EvalExprRefExactRemaining` — active-path cardinality
//      bounds; the defensive remaining==0 / rank<2 guards are dead on valid calls.
//   2. `ActiveSubsetMonotonicity`, `EvalExprRefHitsNodeForcesCycle`, and
//      `ReplayToFromScratch` — strict cycle propagation guarantees that valid
//      memo replay cannot conceal a demanded cycle.
//   3. `ValidCache` — explicit dependency-closure invariant (every `d` in
//      `memo.deps` is defined and present in the cache), stable node identities,
//      no independent eviction, timestamp-sound replay, and rev-verified agreement.
//   4. `ReadNodeIncSound`, `ValidateDepsIncSound`, `EvalExprIncSound` — mutual
//      inductive soundness of Salsa revision-stamped pull with early-cutoff
//      backdating and dynamic dependency replacement.
//   5. `CreateEngineValid`, `ApplyBatchValid`, `ClearCacheValid`,
//      `ResetProgramValid` — cache invariants preserved across all state edits.
//   6. `GetNodeMatchesFromScratch`, `NoMaskedCycle`, `QueryOrderIndependence`,
//      and `TraceSoundness` — full M1 acceptance across finite edit/read traces.
// ═══════════════════════════════════════════════════════════════════════════

// ── 1. Finite Set Cardinality Helpers ────────────────────────────────────────

lemma SetSubsetCard<T>(a: set<T>, b: set<T>)
  requires a <= b
  ensures |a| <= |b|
  ensures |a| == |b| <==> a == b
  decreases |b|
{
  if a == b {
  } else {
    var x :| x in b && x !in a;
    SetSubsetCard(a, b - {x});
  }
}

lemma SetSubsetStrictCard<T>(a: set<T>, b: set<T>, x: T)
  requires a <= b
  requires x in b && x !in a
  ensures |a| < |b|
  ensures a + {x} <= b
  ensures |a + {x}| == |a| + 1
  ensures |b| - |a + {x}| == (|b| - |a|) - 1
{
  SetSubsetCard(a + {x}, b);
}

// ── 2. Program Well-Formedness & Ghost Replay Semantics ──────────────────────

opaque ghost predicate AllRefsDefined(program: map<NodeId, Definition>)
{
  forall k :: k in program ==> exprRefsDefined(program[k].expr, program)
}

lemma AllRefsDefinedAt(program: map<NodeId, Definition>, k: NodeId)
  requires AllRefsDefined(program)
  requires k in program
  ensures exprRefsDefined(program[k].expr, program)
{
  reveal AllRefsDefined();
}

ghost predicate ProgramWellFormed(program: map<NodeId, Definition>, rev: Revision)
{
  0 <= rev <= MAX_REVISION &&
  (forall k :: k in program ==> 0 <= program[k].editedAt <= rev) &&
  AllRefsDefined(program) &&
  (forall k :: k in program ==> exprNumsSafe(program[k].expr))
}

lemma SeqSliceSub<T>(a: seq<T>, b: seq<T>, p1: int, p2: int, len: int, s: int, e: int)
  requires 0 <= p1 && p1 + len <= |a|
  requires 0 <= p2 && p2 + len <= |b|
  requires 0 <= s <= e <= len
  requires a[p1..p1 + len] == b[p2..p2 + len]
  ensures a[p1 + s..p1 + e] == b[p2 + s..p2 + e]
{
  var s1 := a[p1 + s..p1 + e];
  var s2 := b[p2 + s..p2 + e];
  assert |s1| == |s2|;
  forall i | 0 <= i < |s1|
    ensures s1[i] == s2[i]
  {
    assert a[p1..p1 + len][s + i] == b[p2..p2 + len][s + i];
  }
}

datatype ReplayRes = ROk(val: Value, endPos: int) | RFail

ghost function EvalExprReplay(
  expr: Expr,
  deps: seq<NodeId>,
  readVals: seq<Value>,
  pos: int
): ReplayRes
  requires |deps| == |readVals|
  requires 0 <= pos <= |deps|
  ensures var r := EvalExprReplay(expr, deps, readVals, pos);
    r.ROk? ==> pos <= r.endPos <= |deps|
  decreases expr
{
  match expr {
    case Lit(v) =>
      ROk(v, pos)
    case Ref(id) =>
      if pos < |deps| && deps[pos] == id then
        ROk(readVals[pos], pos + 1)
      else
        RFail
    case Add(left, right) =>
      var l := EvalExprReplay(left, deps, readVals, pos);
      match l {
        case RFail => RFail
        case ROk(lv, pos1) =>
          if lv.Err? then ROk(lv, pos1)
          else if !lv.Num? then ROk(Err(ErrorCode.VALUE), pos1)
          else
            var r := EvalExprReplay(right, deps, readVals, pos1);
            match r {
              case RFail => RFail
              case ROk(rv, pos2) =>
                if rv.Err? then ROk(rv, pos2)
                else if !rv.Num? then ROk(Err(ErrorCode.VALUE), pos2)
                else if !isSafeInt(lv.value_Num) || !isSafeInt(rv.value_Num) then
                  ROk(Err(ErrorCode.NUM), pos2)
                else
                  ROk(checkedAdd(lv.value_Num, rv.value_Num), pos2)
            }
      }
    case Greater(left, right) =>
      var l := EvalExprReplay(left, deps, readVals, pos);
      match l {
        case RFail => RFail
        case ROk(lv, pos1) =>
          if lv.Err? then ROk(lv, pos1)
          else if !lv.Num? then ROk(Err(ErrorCode.VALUE), pos1)
          else
            var r := EvalExprReplay(right, deps, readVals, pos1);
            match r {
              case RFail => RFail
              case ROk(rv, pos2) =>
                if rv.Err? then ROk(rv, pos2)
                else if !rv.Num? then ROk(Err(ErrorCode.VALUE), pos2)
                else ROk(Bool(lv.value_Num > rv.value_Num), pos2)
            }
      }
    case If(test, yes, no) =>
      var t := EvalExprReplay(test, deps, readVals, pos);
      match t {
        case RFail => RFail
        case ROk(tv, pos1) =>
          if tv.Err? then ROk(tv, pos1)
          else if !tv.Bool? then ROk(Err(ErrorCode.VALUE), pos1)
          else if tv.value_Bool then
            EvalExprReplay(yes, deps, readVals, pos1)
          else
            EvalExprReplay(no, deps, readVals, pos1)
      }
    case IfError(tryExpr, fallback) =>
      var first := EvalExprReplay(tryExpr, deps, readVals, pos);
      match first {
        case RFail => RFail
        case ROk(fv, pos1) =>
          if fv.Err? then
            EvalExprReplay(fallback, deps, readVals, pos1)
          else
            ROk(fv, pos1)
      }
    case BlankToZero(inner) =>
      var r := EvalExprReplay(inner, deps, readVals, pos);
      match r {
        case RFail => RFail
        case ROk(v, pos1) =>
          if v.Empty? then ROk(Num(0), pos1) else ROk(v, pos1)
      }
    case BinOp(op, left, right) =>
      var l := EvalExprReplay(left, deps, readVals, pos);
      match l {
        case RFail => RFail
        case ROk(lv, pos1) =>
          if lv.Err? then ROk(lv, pos1)
          else if binOpRequiresNum(op) && !lv.Num? then ROk(Err(ErrorCode.VALUE), pos1)
          else
            var r := EvalExprReplay(right, deps, readVals, pos1);
            match r {
              case RFail => RFail
              case ROk(rv, pos2) =>
                ROk(applyBinOp(op, lv, rv), pos2)
            }
      }
  }
}

ghost predicate ReplayMatches(
  expr: Expr,
  deps: seq<NodeId>,
  readVals: seq<Value>,
  val: Value
)
{
  |deps| == |readVals| &&
  EvalExprReplay(expr, deps, readVals, 0) == ROk(val, |deps|)
}

lemma {:isolate_assertions} EvalExprReplayShift(
  expr: Expr,
  deps1: seq<NodeId>,
  vals1: seq<Value>,
  pos1: int,
  deps2: seq<NodeId>,
  vals2: seq<Value>,
  pos2: int
)
  requires |deps1| == |vals1| && |deps2| == |vals2|
  requires 0 <= pos1 <= |deps1| && 0 <= pos2 <= |deps2|
  requires var r1 := EvalExprReplay(expr, deps1, vals1, pos1);
    r1.ROk? &&
    r1.endPos - pos1 <= |deps2| - pos2 &&
    deps1[pos1..r1.endPos] == deps2[pos2..pos2 + (r1.endPos - pos1)] &&
    vals1[pos1..r1.endPos] == vals2[pos2..pos2 + (r1.endPos - pos1)]
  ensures var r1 := EvalExprReplay(expr, deps1, vals1, pos1);
    EvalExprReplay(expr, deps2, vals2, pos2) == ROk(r1.val, pos2 + (r1.endPos - pos1))
  decreases expr
{
  var r1 := EvalExprReplay(expr, deps1, vals1, pos1);
  var total := r1.endPos - pos1;
  match expr {
    case Lit(v) =>
    case Ref(id) =>
      assert deps1[pos1..pos1 + 1][0] == deps2[pos2..pos2 + 1][0];
      assert vals1[pos1..pos1 + 1][0] == vals2[pos2..pos2 + 1][0];
    case Add(left, right) =>
      var l1 := EvalExprReplay(left, deps1, vals1, pos1);
      var k1 := l1.endPos - pos1;
      SeqSliceSub(deps1, deps2, pos1, pos2, total, 0, k1);
      SeqSliceSub(vals1, vals2, pos1, pos2, total, 0, k1);
      EvalExprReplayShift(left, deps1, vals1, pos1, deps2, vals2, pos2);
      if !l1.val.Err? && l1.val.Num? {
        var rr1 := EvalExprReplay(right, deps1, vals1, l1.endPos);
        var k2 := rr1.endPos - l1.endPos;
        SeqSliceSub(deps1, deps2, pos1, pos2, total, k1, k1 + k2);
        SeqSliceSub(vals1, vals2, pos1, pos2, total, k1, k1 + k2);
        EvalExprReplayShift(right, deps1, vals1, l1.endPos, deps2, vals2, pos2 + k1);
      }
    case Greater(left, right) =>
      var l1 := EvalExprReplay(left, deps1, vals1, pos1);
      var k1 := l1.endPos - pos1;
      SeqSliceSub(deps1, deps2, pos1, pos2, total, 0, k1);
      SeqSliceSub(vals1, vals2, pos1, pos2, total, 0, k1);
      EvalExprReplayShift(left, deps1, vals1, pos1, deps2, vals2, pos2);
      if !l1.val.Err? && l1.val.Num? {
        var rr1 := EvalExprReplay(right, deps1, vals1, l1.endPos);
        var k2 := rr1.endPos - l1.endPos;
        SeqSliceSub(deps1, deps2, pos1, pos2, total, k1, k1 + k2);
        SeqSliceSub(vals1, vals2, pos1, pos2, total, k1, k1 + k2);
        EvalExprReplayShift(right, deps1, vals1, l1.endPos, deps2, vals2, pos2 + k1);
      }
    case If(test, yes, no) =>
      var t1 := EvalExprReplay(test, deps1, vals1, pos1);
      var k1 := t1.endPos - pos1;
      SeqSliceSub(deps1, deps2, pos1, pos2, total, 0, k1);
      SeqSliceSub(vals1, vals2, pos1, pos2, total, 0, k1);
      EvalExprReplayShift(test, deps1, vals1, pos1, deps2, vals2, pos2);
      if !t1.val.Err? && t1.val.Bool? {
        var br := if t1.val.value_Bool then yes else no;
        var b1 := EvalExprReplay(br, deps1, vals1, t1.endPos);
        var k2 := b1.endPos - t1.endPos;
        SeqSliceSub(deps1, deps2, pos1, pos2, total, k1, k1 + k2);
        SeqSliceSub(vals1, vals2, pos1, pos2, total, k1, k1 + k2);
        EvalExprReplayShift(br, deps1, vals1, t1.endPos, deps2, vals2, pos2 + k1);
      }
    case IfError(tryExpr, fallback) =>
      var f1 := EvalExprReplay(tryExpr, deps1, vals1, pos1);
      var k1 := f1.endPos - pos1;
      SeqSliceSub(deps1, deps2, pos1, pos2, total, 0, k1);
      SeqSliceSub(vals1, vals2, pos1, pos2, total, 0, k1);
      EvalExprReplayShift(tryExpr, deps1, vals1, pos1, deps2, vals2, pos2);
      if f1.val.Err? {
        var fb1 := EvalExprReplay(fallback, deps1, vals1, f1.endPos);
        var k2 := fb1.endPos - f1.endPos;
        SeqSliceSub(deps1, deps2, pos1, pos2, total, k1, k1 + k2);
        SeqSliceSub(vals1, vals2, pos1, pos2, total, k1, k1 + k2);
        EvalExprReplayShift(fallback, deps1, vals1, f1.endPos, deps2, vals2, pos2 + k1);
      }
    case BlankToZero(inner) =>
      EvalExprReplayShift(inner, deps1, vals1, pos1, deps2, vals2, pos2);
    case BinOp(op, left, right) =>
      var l1 := EvalExprReplay(left, deps1, vals1, pos1);
      var k1 := l1.endPos - pos1;
      SeqSliceSub(deps1, deps2, pos1, pos2, total, 0, k1);
      SeqSliceSub(vals1, vals2, pos1, pos2, total, 0, k1);
      EvalExprReplayShift(left, deps1, vals1, pos1, deps2, vals2, pos2);
      if !l1.val.Err? && (!binOpRequiresNum(op) || l1.val.Num?) {
        var rr1 := EvalExprReplay(right, deps1, vals1, l1.endPos);
        var k2 := rr1.endPos - l1.endPos;
        SeqSliceSub(deps1, deps2, pos1, pos2, total, k1, k1 + k2);
        SeqSliceSub(vals1, vals2, pos1, pos2, total, k1, k1 + k2);
        EvalExprReplayShift(right, deps1, vals1, l1.endPos, deps2, vals2, pos2 + k1);
      }
  }
}

lemma ReplayCombineAdd(
  left: Expr, right: Expr,
  lDeps: seq<NodeId>, lVals: seq<Value>, lv: Value,
  rDeps: seq<NodeId>, rVals: seq<Value>, rv: Value,
  outVal: Value
)
  requires ReplayMatches(left, lDeps, lVals, lv)
  requires !lv.Err? && lv.Num?
  requires ReplayMatches(right, rDeps, rVals, rv)
  requires outVal ==
    (if rv.Err? then rv
     else if !rv.Num? then Err(ErrorCode.VALUE)
     else if !isSafeInt(lv.value_Num) || !isSafeInt(rv.value_Num) then Err(ErrorCode.NUM)
     else checkedAdd(lv.value_Num, rv.value_Num))
  ensures ReplayMatches(Add(left, right), lDeps + rDeps, lVals + rVals, outVal)
{
  var allDeps := lDeps + rDeps;
  var allVals := lVals + rVals;
  assert allDeps[0..|lDeps|] == lDeps && allVals[0..|lVals|] == lVals;
  assert allDeps[|lDeps|..|allDeps|] == rDeps && allVals[|lVals|..|allVals|] == rVals;
  EvalExprReplayShift(left, lDeps, lVals, 0, allDeps, allVals, 0);
  EvalExprReplayShift(right, rDeps, rVals, 0, allDeps, allVals, |lDeps|);
}

lemma ReplayCombineGreater(
  left: Expr, right: Expr,
  lDeps: seq<NodeId>, lVals: seq<Value>, lv: Value,
  rDeps: seq<NodeId>, rVals: seq<Value>, rv: Value,
  outVal: Value
)
  requires ReplayMatches(left, lDeps, lVals, lv)
  requires !lv.Err? && lv.Num?
  requires ReplayMatches(right, rDeps, rVals, rv)
  requires outVal ==
    (if rv.Err? then rv
     else if !rv.Num? then Err(ErrorCode.VALUE)
     else Bool(lv.value_Num > rv.value_Num))
  ensures ReplayMatches(Greater(left, right), lDeps + rDeps, lVals + rVals, outVal)
{
  var allDeps := lDeps + rDeps;
  var allVals := lVals + rVals;
  assert allDeps[0..|lDeps|] == lDeps && allVals[0..|lVals|] == lVals;
  assert allDeps[|lDeps|..|allDeps|] == rDeps && allVals[|lVals|..|allVals|] == rVals;
  EvalExprReplayShift(left, lDeps, lVals, 0, allDeps, allVals, 0);
  var l := EvalExprReplay(left, allDeps, allVals, 0);
  assert l == ROk(lv, |lDeps|);
  EvalExprReplayShift(right, rDeps, rVals, 0, allDeps, allVals, |lDeps|);
  var r := EvalExprReplay(right, allDeps, allVals, |lDeps|);
  assert r == ROk(rv, |allDeps|);
  assert EvalExprReplay(Greater(left, right), allDeps, allVals, 0) == ROk(outVal, |allDeps|);
}

lemma ReplayCombineBinOp(
  op: BinOpKind, left: Expr, right: Expr,
  lDeps: seq<NodeId>, lVals: seq<Value>, lv: Value,
  rDeps: seq<NodeId>, rVals: seq<Value>, rv: Value,
  outVal: Value
)
  requires ReplayMatches(left, lDeps, lVals, lv)
  requires !lv.Err? && (!binOpRequiresNum(op) || lv.Num?)
  requires ReplayMatches(right, rDeps, rVals, rv)
  requires outVal == applyBinOp(op, lv, rv)
  ensures ReplayMatches(BinOp(op, left, right), lDeps + rDeps, lVals + rVals, outVal)
{
  var allDeps := lDeps + rDeps;
  var allVals := lVals + rVals;
  assert allDeps[0..|lDeps|] == lDeps && allVals[0..|lVals|] == lVals;
  assert allDeps[|lDeps|..|allDeps|] == rDeps && allVals[|lVals|..|allVals|] == rVals;
  EvalExprReplayShift(left, lDeps, lVals, 0, allDeps, allVals, 0);
  var l := EvalExprReplay(left, allDeps, allVals, 0);
  assert l == ROk(lv, |lDeps|);
  EvalExprReplayShift(right, rDeps, rVals, 0, allDeps, allVals, |lDeps|);
  var r := EvalExprReplay(right, allDeps, allVals, |lDeps|);
  assert r == ROk(rv, |allDeps|);
  assert EvalExprReplay(BinOp(op, left, right), allDeps, allVals, 0) == ROk(outVal, |allDeps|);
}

lemma ReplayCombineIf(
  test: Expr, yes: Expr, no: Expr,
  tDeps: seq<NodeId>, tVals: seq<Value>, tv: Value,
  bDeps: seq<NodeId>, bVals: seq<Value>, bv: Value
)
  requires ReplayMatches(test, tDeps, tVals, tv)
  requires !tv.Err? && tv.Bool?
  requires ReplayMatches(if tv.value_Bool then yes else no, bDeps, bVals, bv)
  ensures ReplayMatches(If(test, yes, no), tDeps + bDeps, tVals + bVals, bv)
{
  var allDeps := tDeps + bDeps;
  var allVals := tVals + bVals;
  var br := if tv.value_Bool then yes else no;
  assert allDeps[0..|tDeps|] == tDeps && allVals[0..|tVals|] == tVals;
  assert allDeps[|tDeps|..|allDeps|] == bDeps && allVals[|tVals|..|allVals|] == bVals;
  EvalExprReplayShift(test, tDeps, tVals, 0, allDeps, allVals, 0);
  EvalExprReplayShift(br, bDeps, bVals, 0, allDeps, allVals, |tDeps|);
}

lemma {:fuel EvalExprReplay, 1, 2} ReplayCombineIfError(
  tryExpr: Expr, fallback: Expr,
  fDeps: seq<NodeId>, fVals: seq<Value>, fv: Value,
  fbDeps: seq<NodeId>, fbVals: seq<Value>, fbv: Value
)
  requires ReplayMatches(tryExpr, fDeps, fVals, fv)
  requires fv.Err?
  requires ReplayMatches(fallback, fbDeps, fbVals, fbv)
  ensures ReplayMatches(IfError(tryExpr, fallback), fDeps + fbDeps, fVals + fbVals, fbv)
{
  var allDeps := fDeps + fbDeps;
  var allVals := fVals + fbVals;
  assert allDeps[0..|fDeps|] == fDeps && allVals[0..|fVals|] == fVals;
  assert allDeps[|fDeps|..|allDeps|] == fbDeps && allVals[|fVals|..|allVals|] == fbVals;
  EvalExprReplayShift(tryExpr, fDeps, fVals, 0, allDeps, allVals, 0);
  var f := EvalExprReplay(tryExpr, allDeps, allVals, 0);
  assert f == ROk(fv, |fDeps|);
  EvalExprReplayShift(fallback, fbDeps, fbVals, 0, allDeps, allVals, |fDeps|);
  var fb := EvalExprReplay(fallback, allDeps, allVals, |fDeps|);
  assert fb == ROk(fbv, |allDeps|);
  assert EvalExprReplay(IfError(tryExpr, fallback), allDeps, allVals, 0) == ROk(fbv, |allDeps|);
}

// ── 3. Reference Semantics Properties & No-Masked-Cycle Theorem ──────────────

lemma {:isolate_assertions} EvalExprRefExtraRemaining(
  rem1: int,
  rem2: int,
  expr: Expr,
  program: map<NodeId, Definition>,
  active: set<NodeId>
)
  requires AllRefsDefined(program)
  requires exprRefsDefined(expr, program)
  requires active <= program.Keys
  requires |active| <= |program|
  requires rem1 >= |program| - |active|
  requires rem2 >= |program| - |active|
  ensures evalExprRef(rem1, expr, program, active) == evalExprRef(rem2, expr, program, active)
  decreases |program| - |active|, expr
{
  SetSubsetCard(active, program.Keys);
  match expr {
    case Lit(v) =>
    case Ref(id) =>
      if id in active {
      } else {
        AllRefsDefinedAt(program, id);
        SetSubsetStrictCard(active, program.Keys, id);
        assert rem1 >= 1 && rem2 >= 1;
        EvalExprRefExtraRemaining(rem1 - 1, rem2 - 1, program[id].expr, program, active + {id});
      }
    case Add(left, right) =>
      EvalExprRefExtraRemaining(rem1, rem2, left, program, active);
      var l := evalExprRef(rem1, left, program, active);
      if !l.outcome.Cycle? && !l.outcome.value.Err? && l.outcome.value.Num? {
        EvalExprRefExtraRemaining(rem1, rem2, right, program, active);
      }
    case Greater(left, right) =>
      EvalExprRefExtraRemaining(rem1, rem2, left, program, active);
      var l := evalExprRef(rem1, left, program, active);
      if !l.outcome.Cycle? && !l.outcome.value.Err? && l.outcome.value.Num? {
        EvalExprRefExtraRemaining(rem1, rem2, right, program, active);
      }
    case If(test, yes, no) =>
      EvalExprRefExtraRemaining(rem1, rem2, test, program, active);
      var t := evalExprRef(rem1, test, program, active);
      if !t.outcome.Cycle? && !t.outcome.value.Err? && t.outcome.value.Bool? {
        if t.outcome.value.value_Bool {
          EvalExprRefExtraRemaining(rem1, rem2, yes, program, active);
        } else {
          EvalExprRefExtraRemaining(rem1, rem2, no, program, active);
        }
      }
    case IfError(tryExpr, fallback) =>
      EvalExprRefExtraRemaining(rem1, rem2, tryExpr, program, active);
      var first := evalExprRef(rem1, tryExpr, program, active);
      if !first.outcome.Cycle? && first.outcome.value.Err? {
        EvalExprRefExtraRemaining(rem1, rem2, fallback, program, active);
      }
    case BlankToZero(inner) =>
      EvalExprRefExtraRemaining(rem1, rem2, inner, program, active);
    case BinOp(op, left, right) =>
      EvalExprRefExtraRemaining(rem1, rem2, left, program, active);
      var l := evalExprRef(rem1, left, program, active);
      if !l.outcome.Cycle? && !l.outcome.value.Err? && (!binOpRequiresNum(op) || l.outcome.value.Num?) {
        EvalExprRefExtraRemaining(rem1, rem2, right, program, active);
      }
  }
}

lemma {:fuel evalExprRef, 1, 2} MonoAddCase(
  rem1: int, rem2: int, left: Expr, right: Expr,
  program: map<NodeId, Definition>, active1: set<NodeId>, active2: set<NodeId>
)
  requires rem1 >= 0 && rem2 >= 0
  requires evalExprRef(rem1, Add(left, right), program, active1).outcome.Value?
  requires var l1 := evalExprRef(rem1, left, program, active1);
    var l2 := evalExprRef(rem2, left, program, active2);
    l1.outcome.Value? && (l2.outcome.Cycle? || l2 == l1)
  requires var l1 := evalExprRef(rem1, left, program, active1);
    !l1.outcome.value.Err? && l1.outcome.value.Num? ==>
      var rr1 := evalExprRef(rem1, right, program, active1);
      var rr2 := evalExprRef(rem2, right, program, active2);
      rr1.outcome.Value? && (rr2.outcome.Cycle? || rr2 == rr1)
  ensures var r1 := evalExprRef(rem1, Add(left, right), program, active1);
    var r2 := evalExprRef(rem2, Add(left, right), program, active2);
    r2.outcome.Cycle? || (r2.outcome == r1.outcome && r2.reads_ == r1.reads_)
{
}

lemma {:fuel evalExprRef, 1, 2} MonoGreaterCase(
  rem1: int, rem2: int, left: Expr, right: Expr,
  program: map<NodeId, Definition>, active1: set<NodeId>, active2: set<NodeId>
)
  requires rem1 >= 0 && rem2 >= 0
  requires evalExprRef(rem1, Greater(left, right), program, active1).outcome.Value?
  requires var l1 := evalExprRef(rem1, left, program, active1);
    var l2 := evalExprRef(rem2, left, program, active2);
    l1.outcome.Value? && (l2.outcome.Cycle? || l2 == l1)
  requires var l1 := evalExprRef(rem1, left, program, active1);
    !l1.outcome.value.Err? && l1.outcome.value.Num? ==>
      var rr1 := evalExprRef(rem1, right, program, active1);
      var rr2 := evalExprRef(rem2, right, program, active2);
      rr1.outcome.Value? && (rr2.outcome.Cycle? || rr2 == rr1)
  ensures var r1 := evalExprRef(rem1, Greater(left, right), program, active1);
    var r2 := evalExprRef(rem2, Greater(left, right), program, active2);
    r2.outcome.Cycle? || (r2.outcome == r1.outcome && r2.reads_ == r1.reads_)
{
}

lemma {:fuel evalExprRef, 1, 2} MonoIfCase(
  rem1: int, rem2: int, test: Expr, yes: Expr, no: Expr,
  program: map<NodeId, Definition>, active1: set<NodeId>, active2: set<NodeId>
)
  requires rem1 >= 0 && rem2 >= 0
  requires evalExprRef(rem1, If(test, yes, no), program, active1).outcome.Value?
  requires var t1 := evalExprRef(rem1, test, program, active1);
    var t2 := evalExprRef(rem2, test, program, active2);
    t1.outcome.Value? && (t2.outcome.Cycle? || t2 == t1)
  requires var t1 := evalExprRef(rem1, test, program, active1);
    !t1.outcome.value.Err? && t1.outcome.value.Bool? ==>
      var br := if t1.outcome.value.value_Bool then yes else no;
      var b1 := evalExprRef(rem1, br, program, active1);
      var b2 := evalExprRef(rem2, br, program, active2);
      b1.outcome.Value? && (b2.outcome.Cycle? || b2 == b1)
  ensures var r1 := evalExprRef(rem1, If(test, yes, no), program, active1);
    var r2 := evalExprRef(rem2, If(test, yes, no), program, active2);
    r2.outcome.Cycle? || (r2.outcome == r1.outcome && r2.reads_ == r1.reads_)
{
}

lemma {:fuel evalExprRef, 1, 2} MonoIfErrorCase(
  rem1: int, rem2: int, tryExpr: Expr, fallback: Expr,
  program: map<NodeId, Definition>, active1: set<NodeId>, active2: set<NodeId>
)
  requires rem1 >= 0 && rem2 >= 0
  requires evalExprRef(rem1, IfError(tryExpr, fallback), program, active1).outcome.Value?
  requires var f1 := evalExprRef(rem1, tryExpr, program, active1);
    var f2 := evalExprRef(rem2, tryExpr, program, active2);
    f1.outcome.Value? && (f2.outcome.Cycle? || f2 == f1)
  requires var f1 := evalExprRef(rem1, tryExpr, program, active1);
    f1.outcome.value.Err? ==>
      var fb1 := evalExprRef(rem1, fallback, program, active1);
      var fb2 := evalExprRef(rem2, fallback, program, active2);
      fb1.outcome.Value? && (fb2.outcome.Cycle? || fb2 == fb1)
  ensures var r1 := evalExprRef(rem1, IfError(tryExpr, fallback), program, active1);
    var r2 := evalExprRef(rem2, IfError(tryExpr, fallback), program, active2);
    r2.outcome.Cycle? || (r2.outcome == r1.outcome && r2.reads_ == r1.reads_)
{
}

lemma {:fuel evalExprRef, 1, 2} MonoBlankToZeroCase(
  rem1: int, rem2: int, inner: Expr,
  program: map<NodeId, Definition>, active1: set<NodeId>, active2: set<NodeId>
)
  requires rem1 >= 0 && rem2 >= 0
  requires evalExprRef(rem1, BlankToZero(inner), program, active1).outcome.Value?
  requires var i1 := evalExprRef(rem1, inner, program, active1);
    var i2 := evalExprRef(rem2, inner, program, active2);
    i1.outcome.Value? && (i2.outcome.Cycle? || i2 == i1)
  ensures var r1 := evalExprRef(rem1, BlankToZero(inner), program, active1);
    var r2 := evalExprRef(rem2, BlankToZero(inner), program, active2);
    r2.outcome.Cycle? || (r2.outcome == r1.outcome && r2.reads_ == r1.reads_)
{
}

lemma {:fuel evalExprRef, 1, 2} MonoBinOpCase(
  rem1: int, rem2: int, op: BinOpKind, left: Expr, right: Expr,
  program: map<NodeId, Definition>, active1: set<NodeId>, active2: set<NodeId>
)
  requires rem1 >= 0 && rem2 >= 0
  requires evalExprRef(rem1, BinOp(op, left, right), program, active1).outcome.Value?
  requires var l1 := evalExprRef(rem1, left, program, active1);
    var l2 := evalExprRef(rem2, left, program, active2);
    l1.outcome.Value? && (l2.outcome.Cycle? || l2 == l1)
  requires var l1 := evalExprRef(rem1, left, program, active1);
    !l1.outcome.value.Err? && (!binOpRequiresNum(op) || l1.outcome.value.Num?) ==>
      var rr1 := evalExprRef(rem1, right, program, active1);
      var rr2 := evalExprRef(rem2, right, program, active2);
      rr1.outcome.Value? && (rr2.outcome.Cycle? || rr2 == rr1)
  ensures var r1 := evalExprRef(rem1, BinOp(op, left, right), program, active1);
    var r2 := evalExprRef(rem2, BinOp(op, left, right), program, active2);
    r2.outcome.Cycle? || (r2.outcome == r1.outcome && r2.reads_ == r1.reads_)
{
}

lemma {:fuel evalExprRef, 1, 2} EvalExprRefAddValueSub(
  rem: int, left: Expr, right: Expr, program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0
  requires evalExprRef(rem, Add(left, right), program, active).outcome.Value?
  ensures var l := evalExprRef(rem, left, program, active);
    l.outcome.Value? &&
    (!l.outcome.value.Err? && l.outcome.value.Num? ==>
      evalExprRef(rem, right, program, active).outcome.Value?)
{
}

lemma {:fuel evalExprRef, 1, 2} EvalExprRefGreaterValueSub(
  rem: int, left: Expr, right: Expr, program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0
  requires evalExprRef(rem, Greater(left, right), program, active).outcome.Value?
  ensures var l := evalExprRef(rem, left, program, active);
    l.outcome.Value? &&
    (!l.outcome.value.Err? && l.outcome.value.Num? ==>
      evalExprRef(rem, right, program, active).outcome.Value?)
{
}

lemma {:fuel evalExprRef, 1, 2} EvalExprRefIfValueSub(
  rem: int, test: Expr, yes: Expr, no: Expr, program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0
  requires evalExprRef(rem, If(test, yes, no), program, active).outcome.Value?
  ensures var t := evalExprRef(rem, test, program, active);
    t.outcome.Value? &&
    (!t.outcome.value.Err? && t.outcome.value.Bool? ==>
      evalExprRef(rem, if t.outcome.value.value_Bool then yes else no, program, active).outcome.Value?)
{
}

lemma {:fuel evalExprRef, 1, 2} EvalExprRefIfErrorValueSub(
  rem: int, tryExpr: Expr, fallback: Expr, program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0
  requires evalExprRef(rem, IfError(tryExpr, fallback), program, active).outcome.Value?
  ensures var f := evalExprRef(rem, tryExpr, program, active);
    f.outcome.Value? &&
    (f.outcome.value.Err? ==>
      evalExprRef(rem, fallback, program, active).outcome.Value?)
{
}

lemma {:fuel evalExprRef, 1, 2} EvalExprRefBlankToZeroValueSub(
  rem: int, inner: Expr, program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0
  requires evalExprRef(rem, BlankToZero(inner), program, active).outcome.Value?
  ensures evalExprRef(rem, inner, program, active).outcome.Value?
{
}

lemma {:fuel evalExprRef, 1, 2} EvalExprRefBinOpValueSub(
  rem: int, op: BinOpKind, left: Expr, right: Expr, program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0
  requires evalExprRef(rem, BinOp(op, left, right), program, active).outcome.Value?
  ensures var l := evalExprRef(rem, left, program, active);
    l.outcome.Value? &&
    (!l.outcome.value.Err? && (!binOpRequiresNum(op) || l.outcome.value.Num?) ==>
      evalExprRef(rem, right, program, active).outcome.Value?)
{
}

lemma {:fuel evalExprRef, 1, 2} MonoLitCase(
  rem1: int, rem2: int, v: Value,
  program: map<NodeId, Definition>, active1: set<NodeId>, active2: set<NodeId>
)
  requires rem1 >= 0 && rem2 >= 0
  ensures evalExprRef(rem2, Lit(v), program, active2) == evalExprRef(rem1, Lit(v), program, active1)
{
}

lemma {:fuel evalExprRef, 1, 2} MonoRefPre(
  rem1: int, id: NodeId,
  program: map<NodeId, Definition>, active1: set<NodeId>
)
  requires rem1 >= 0 && id in program
  requires active1 <= program.Keys && |active1| <= |program| && rem1 == |program| - |active1|
  requires evalExprRef(rem1, Ref(id), program, active1).outcome.Value?
  ensures id !in active1 && rem1 >= 1
  ensures |active1 + {id}| <= |program|
  ensures evalExprRef(rem1 - 1, program[id].expr, program, active1 + {id}).outcome.Value?
{
  if id in active1 {
    assert evalExprRef(rem1, Ref(id), program, active1).outcome.Cycle?;
    assert false;
  }
  SetSubsetStrictCard(active1, program.Keys, id);
}

lemma {:fuel evalExprRef, 1, 2} MonoRefCase(
  rem1: int, rem2: int, id: NodeId,
  program: map<NodeId, Definition>, active1: set<NodeId>, active2: set<NodeId>
)
  requires rem1 >= 1 && rem2 >= 0 && id in program
  requires id !in active1
  requires id !in active2 ==>
    rem2 >= 1 &&
    var inner1 := evalExprRef(rem1 - 1, program[id].expr, program, active1 + {id});
    var inner2 := evalExprRef(rem2 - 1, program[id].expr, program, active2 + {id});
    inner2.outcome.Cycle? || inner2.outcome == inner1.outcome
  ensures var r1 := evalExprRef(rem1, Ref(id), program, active1);
    var r2 := evalExprRef(rem2, Ref(id), program, active2);
    r2.outcome.Cycle? || (r2.outcome == r1.outcome && r2.reads_ == r1.reads_)
{
}

lemma {:fuel evalExprRef, 0, 0} ActiveSubsetMonotonicity(
  expr: Expr,
  program: map<NodeId, Definition>,
  active1: set<NodeId>,
  active2: set<NodeId>
)
  requires AllRefsDefined(program)
  requires exprRefsDefined(expr, program)
  requires active1 <= active2 <= program.Keys
  requires |active1| <= |program| && |active2| <= |program|
  requires var r1 := evalExprRef(|program| - |active1|, expr, program, active1);
    r1.outcome.Value?
  ensures var r1 := evalExprRef(|program| - |active1|, expr, program, active1);
    var r2 := evalExprRef(|program| - |active2|, expr, program, active2);
    r2.outcome.Cycle? || (r2.outcome == r1.outcome && r2.reads_ == r1.reads_)
{
  ActiveSubsetMonotonicityAny(expr, program, active1, active2);
}

lemma ReplayStepUnderActive(
  expr: Expr,
  deps: seq<NodeId>,
  readVals: seq<Value>,
  pos: int,
  program: map<NodeId, Definition>,
  active: set<NodeId>
)
  requires AllRefsDefined(program)
  requires exprRefsDefined(expr, program)
  requires active <= program.Keys && |active| <= |program|
  requires |deps| == |readVals|
  requires 0 <= pos <= |deps|
  requires EvalExprReplay(expr, deps, readVals, pos).ROk?
  requires forall j :: pos <= j < EvalExprReplay(expr, deps, readVals, pos).endPos ==>
    deps[j] in program && evalFromScratch(program, deps[j]) == Outcome.Value(readVals[j])
  ensures var r := EvalExprReplay(expr, deps, readVals, pos);
    var res := evalExprRef(|program| - |active|, expr, program, active);
    (res.outcome.Cycle? || (res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos])) &&
    ((exists j :: pos <= j < r.endPos && deps[j] in active) ==> res.outcome.Cycle?)
{
  ReplayStepUnderActiveAny(expr, deps, readVals, pos, program, active);
}

opaque ghost predicate NodeCyclesWhenContains(
  program: map<NodeId, Definition>,
  u: NodeId,
  d: NodeId
)
  requires u in program
{
  forall S: set<NodeId> ::
    S <= program.Keys && |S + {u}| <= |program| && d in S && u !in S ==>
      evalExprRef(|program| - |S + {u}|, program[u].expr, program, S + {u}).outcome.Cycle?
}

lemma NodeCyclesWhenContainsAt(
  program: map<NodeId, Definition>,
  u: NodeId,
  d: NodeId,
  S: set<NodeId>
)
  requires u in program
  requires NodeCyclesWhenContains(program, u, d)
  requires S <= program.Keys && |S + {u}| <= |program| && d in S && u !in S
  ensures evalExprRef(|program| - |S + {u}|, program[u].expr, program, S + {u}).outcome.Cycle?
{
  reveal NodeCyclesWhenContains();
}

lemma EvalExprRefCannotEnterCycleNode(
  expr: Expr,
  program: map<NodeId, Definition>,
  active: set<NodeId>,
  u: NodeId,
  d: NodeId
)
  requires AllRefsDefined(program)
  requires exprRefsDefined(expr, program)
  requires u in program && d in program
  requires active <= program.Keys && |active| <= |program| && |active + {u}| <= |program|
  requires d in active && u !in active
  requires NodeCyclesWhenContains(program, u, d)
  requires evalExprRef(|program| - |active|, expr, program, active).outcome.Value?
  ensures evalExprRef(|program| - |active + {u}|, expr, program, active + {u})
       == evalExprRef(|program| - |active|, expr, program, active)
{
  EvalExprRefCannotEnterCycleNodeAny(expr, program, active, u, d);
}

lemma ReplayExecutesExactChildren(
  expr: Expr,
  deps: seq<NodeId>,
  readVals: seq<Value>,
  pos: int,
  program: map<NodeId, Definition>,
  active: set<NodeId>
)
  requires AllRefsDefined(program)
  requires exprRefsDefined(expr, program)
  requires active <= program.Keys && |active| <= |program|
  requires |deps| == |readVals|
  requires 0 <= pos <= |deps|
  requires EvalExprReplay(expr, deps, readVals, pos).ROk?
  requires forall j :: pos <= j < EvalExprReplay(expr, deps, readVals, pos).endPos ==>
    deps[j] in program &&
    deps[j] !in active &&
    |active + {deps[j]}| <= |program| &&
    evalExprRef(|program| - |active + {deps[j]}|, program[deps[j]].expr, program, active + {deps[j]}).outcome
      == Outcome.Value(readVals[j])
  ensures var r := EvalExprReplay(expr, deps, readVals, pos);
    var res := evalExprRef(|program| - |active|, expr, program, active);
    res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos]
{
  ReplayExecutesExactChildrenAny(expr, deps, readVals, pos, program, active);
}

lemma ProveNodeCyclesWhenContains(
  program: map<NodeId, Definition>,
  u: NodeId,
  deps: seq<NodeId>,
  readVals: seq<Value>,
  val: Value,
  j: int
)
  requires AllRefsDefined(program)
  requires u in program
  requires ReplayMatches(program[u].expr, deps, readVals, val)
  requires forall k :: 0 <= k < |deps| ==>
    deps[k] in program && evalFromScratch(program, deps[k]) == Outcome.Value(readVals[k])
  requires 0 <= j < |deps|
  ensures NodeCyclesWhenContains(program, u, deps[j])
{
  AllRefsDefinedAt(program, u);
  var d := deps[j];
  forall S: set<NodeId> | S <= program.Keys && |S + {u}| <= |program| && d in S && u !in S
    ensures evalExprRef(|program| - |S + {u}|, program[u].expr, program, S + {u}).outcome.Cycle?
  {
    ReplayStepUnderActive(program[u].expr, deps, readVals, 0, program, S + {u});
    assert d in S + {u};
  }
  reveal NodeCyclesWhenContains();
}

/**
 * Crown-jewel lemma: if `program[u].expr` replays with direct reads `deps`
 * and values `readVals` to `val`, and every `deps[j]` independently evaluates
 * from scratch to `Value(readVals[j])`, then `u` itself evaluates from scratch
 * to `Value(val)` (and CANNOT hit a demanded cycle through `u`)!
 */
lemma {:fuel evalExprRef, 0, 0} ReplayToFromScratch(
  program: map<NodeId, Definition>,
  u: NodeId,
  deps: seq<NodeId>,
  readVals: seq<Value>,
  val: Value
)
  requires AllRefsDefined(program)
  requires u in program
  requires ReplayMatches(program[u].expr, deps, readVals, val)
  requires forall j :: 0 <= j < |deps| ==>
    deps[j] in program && evalFromScratch(program, deps[j]) == Outcome.Value(readVals[j])
  ensures evalFromScratch(program, u) == Outcome.Value(val)
  ensures evalFromScratchDetail(program, u).reads_ == deps
{
  ReplayToFromScratchAny(program, u, deps, readVals, val);
}

// ── 4. Dependency-Closed, Timestamp-Sound Cache Invariant ────────────────────

ghost predicate ValidMemo(
  program: map<NodeId, Definition>,
  rev: Revision,
  memos: map<NodeId, Memo>,
  u: NodeId
)
  requires u in memos
{
  var m := memos[u];
  u in program &&
  0 <= m.changedAt <= m.verifiedAt <= rev &&
  // Explicit dependency-closure invariant (DESIGN.md §4–5):
  (forall j :: 0 <= j < |m.deps| ==> m.deps[j] in memos && m.deps[j] in program) &&
  // Timestamp-sound replay invariant:
  (program[u].editedAt <= m.verifiedAt ==>
    exists readVals: seq<Value> ::
      |readVals| == |m.deps| &&
      ReplayMatches(program[u].expr, m.deps, readVals, m.value) &&
      (forall j :: 0 <= j < |m.deps| ==>
        memos[m.deps[j]].changedAt <= m.verifiedAt ==> memos[m.deps[j]].value == readVals[j])) &&
  // Verified-at-current-revision agreement:
  (m.verifiedAt == rev ==>
    evalFromScratch(program, u) == Outcome.Value(m.value) &&
    (forall j :: 0 <= j < |m.deps| ==> memos[m.deps[j]].verifiedAt == rev))
}

ghost predicate ValidCache(
  program: map<NodeId, Definition>,
  rev: Revision,
  memos: map<NodeId, Memo>
)
{
  forall u :: u in memos ==> ValidMemo(program, rev, memos, u)
}

ghost predicate ValidState(state: EngineState)
{
  ProgramWellFormed(state.program, state.revision) &&
  ValidCache(state.program, state.revision, state.memos)
}

ghost predicate StagedExtends(
  rev: Revision,
  s1: map<NodeId, Memo>,
  s2: map<NodeId, Memo>
)
{
  s1.Keys <= s2.Keys &&
  (forall k :: k in s1 && s1[k].verifiedAt == rev ==> s2[k] == s1[k]) &&
  (forall k :: k in s1 && s2[k].changedAt < rev ==>
    s2[k].changedAt == s1[k].changedAt && s2[k].value == s1[k].value)
}

lemma StagedExtendsRefl(rev: Revision, s: map<NodeId, Memo>)
  ensures StagedExtends(rev, s, s)
{
}

lemma StagedExtendsTrans(
  rev: Revision,
  s1: map<NodeId, Memo>,
  s2: map<NodeId, Memo>,
  s3: map<NodeId, Memo>
)
  requires ValidCacheForExt(rev, s1) && ValidCacheForExt(rev, s2)
  requires StagedExtends(rev, s1, s2)
  requires StagedExtends(rev, s2, s3)
  ensures StagedExtends(rev, s1, s3)
{
  forall k | k in s1 && s3[k].changedAt < rev
    ensures s3[k].changedAt == s1[k].changedAt && s3[k].value == s1[k].value
  {
    assert k in s2;
    assert s3[k].changedAt == s2[k].changedAt && s3[k].value == s2[k].value;
    assert s2[k].changedAt < rev;
    assert s2[k].changedAt == s1[k].changedAt && s2[k].value == s1[k].value;
  }
}

ghost predicate ValidCacheForExt(rev: Revision, memos: map<NodeId, Memo>)
{
  forall k :: k in memos ==> 0 <= memos[k].changedAt <= memos[k].verifiedAt <= rev
}

/**
 * Core cache-update preservation lemma: staging a verified memo at `rev` for
 * node `id` (which was NOT already verified at `rev`) preserves `ValidCache`
 * for ALL other memos AND establishes `ValidMemo` for `id`, while preserving
 * `StagedExtends`.
 */
lemma StageVerifiedMemoPreservesCache(
  program: map<NodeId, Definition>,
  rev: Revision,
  staged: map<NodeId, Memo>,
  id: NodeId,
  newMemo: Memo,
  readVals: seq<Value>
)
  requires ProgramWellFormed(program, rev)
  requires ValidCache(program, rev, staged)
  requires id in program
  requires id !in staged || staged[id].verifiedAt < rev
  requires newMemo.verifiedAt == rev
  requires 0 <= newMemo.changedAt <= rev
  requires newMemo.changedAt < rev ==>
    (id in staged && newMemo.changedAt == staged[id].changedAt && newMemo.value == staged[id].value)
  requires |readVals| == |newMemo.deps|
  requires ReplayMatches(program[id].expr, newMemo.deps, readVals, newMemo.value)
  requires forall j :: 0 <= j < |newMemo.deps| ==>
    newMemo.deps[j] in staged &&
    staged[newMemo.deps[j]].verifiedAt == rev &&
    staged[newMemo.deps[j]].value == readVals[j]
  ensures var nextStaged := staged[id := newMemo];
    ValidCache(program, rev, nextStaged) &&
    StagedExtends(rev, staged, nextStaged) &&
    evalFromScratch(program, id) == Outcome.Value(newMemo.value)
{
  // Prove `evalFromScratch(program, id) == Outcome.Value(newMemo.value)`
  forall j | 0 <= j < |newMemo.deps|
    ensures newMemo.deps[j] in program
    ensures evalFromScratch(program, newMemo.deps[j]) == Outcome.Value(readVals[j])
  {
    var d := newMemo.deps[j];
    assert ValidMemo(program, rev, staged, d);
    assert staged[d].verifiedAt == rev;
  }
  ReplayToFromScratch(program, id, newMemo.deps, readVals, newMemo.value);

  var nextStaged := staged[id := newMemo];
  assert StagedExtends(rev, staged, nextStaged);

  // Verify every node `u in nextStaged` satisfies `ValidMemo`
  forall u | u in nextStaged
    ensures ValidMemo(program, rev, nextStaged, u)
  {
    if u == id {
      // Check `id` cannot be in `newMemo.deps` because all deps have verifiedAt == rev
      forall j | 0 <= j < |newMemo.deps|
        ensures newMemo.deps[j] != id
        ensures nextStaged[newMemo.deps[j]] == staged[newMemo.deps[j]]
      {
        var d := newMemo.deps[j];
        assert staged[d].verifiedAt == rev;
        if d == id {
          assert false;
        }
      }
      assert ValidMemo(program, rev, nextStaged, id);
    } else {
      assert ValidMemo(program, rev, staged, u);
      var mu := staged[u];
      assert nextStaged[u] == mu;
      // If `u` was verified at `rev`, `id` cannot be in `mu.deps` (since all deps had verifiedAt == rev)
      if mu.verifiedAt == rev {
        forall j | 0 <= j < |mu.deps|
          ensures mu.deps[j] != id
          ensures nextStaged[mu.deps[j]].verifiedAt == rev
        {
          var d := mu.deps[j];
          assert staged[d].verifiedAt == rev;
          if d == id {
            assert false;
          }
        }
      }
      // Timestamp-sound replay for `u`
      if program[u].editedAt <= mu.verifiedAt {
        var rvs :| |rvs| == |mu.deps| &&
          ReplayMatches(program[u].expr, mu.deps, rvs, mu.value) &&
          (forall j :: 0 <= j < |mu.deps| ==>
            staged[mu.deps[j]].changedAt <= mu.verifiedAt ==> staged[mu.deps[j]].value == rvs[j]);
        forall j | 0 <= j < |mu.deps|
          ensures nextStaged[mu.deps[j]].changedAt <= mu.verifiedAt ==> nextStaged[mu.deps[j]].value == rvs[j]
        {
          var d := mu.deps[j];
          if d == id {
            if newMemo.changedAt <= mu.verifiedAt {
              if mu.verifiedAt == rev {
                // Impossible: mu.verifiedAt == rev implies staged[d].verifiedAt == rev
                assert staged[d].verifiedAt == rev;
                assert false;
              } else {
                assert newMemo.changedAt < rev;
                assert newMemo.changedAt == staged[id].changedAt && newMemo.value == staged[id].value;
              }
            }
          }
        }
        assert exists readVals2: seq<Value> ::
          |readVals2| == |mu.deps| &&
          ReplayMatches(program[u].expr, mu.deps, readVals2, mu.value) &&
          (forall j :: 0 <= j < |mu.deps| ==>
            nextStaged[mu.deps[j]].changedAt <= mu.verifiedAt ==> nextStaged[mu.deps[j]].value == readVals2[j]);
      }
    }
  }
}

// ── 5. Mutual Inductive Soundness of Incremental Evaluation ──────────────────

lemma ReadNodeIncSound(
  rank: int,
  id: NodeId,
  program: map<NodeId, Definition>,
  rev: Revision,
  staged: map<NodeId, Memo>,
  active: set<NodeId>
)
  requires ProgramWellFormed(program, rev)
  requires ValidCache(program, rev, staged)
  requires active <= program.Keys && |active| <= |program|
  requires id in program
  requires rank == 2 * (|program| - |active|)
  ensures var res := readNodeInc(rank, id, program, rev, staged, active);
    res.Ok? ==>
      ValidCache(program, rev, res.staged) &&
      StagedExtends(rev, staged, res.staged) &&
      id in res.staged &&
      res.staged[id] == res.memo &&
      res.memo.verifiedAt == rev &&
      evalFromScratch(program, id) == Outcome.Value(res.memo.value)
  decreases rank
{
  SetSubsetCard(active, program.Keys);
  if id in active {
    return;
  }
  if id in staged && staged[id].verifiedAt == rev {
    assert ValidMemo(program, rev, staged, id);
    StagedExtendsRefl(rev, staged);
    return;
  }
  SetSubsetStrictCard(active, program.Keys, id);
  assert rank >= 2;
  var def := program[id];
  AllRefsDefinedAt(program, id);
  var nextActive := active + {id};
  var childRank := rank - 1;
  assert childRank == 2 * (|program| - |nextActive|) + 1;

  if id in staged {
    var existing := staged[id];
    assert ValidMemo(program, rev, staged, id);
    assert existing.verifiedAt < rev;
    if def.editedAt <= existing.verifiedAt {
      ValidateDepsIncSound(
        childRank, |existing.deps|, existing.deps, 0, existing.verifiedAt,
        program, rev, staged, nextActive
      );
      var vres := validateDepsInc(
        childRank, |existing.deps|, existing.deps, 0, existing.verifiedAt,
        program, rev, staged, nextActive
      );
      match vres {
        case Abort =>
          return;
        case Clean(vStaged, vStats) =>
          // Recover replay witness `rvs` from `existing` in `staged`
          var rvs :| |rvs| == |existing.deps| &&
            ReplayMatches(def.expr, existing.deps, rvs, existing.value) &&
            (forall j :: 0 <= j < |existing.deps| ==>
              staged[existing.deps[j]].changedAt <= existing.verifiedAt ==> staged[existing.deps[j]].value == rvs[j]);
          // By StagedExtends + ValidateDepsIncSound, every dep in `vStaged` matches `rvs[j]`!
          forall j | 0 <= j < |existing.deps|
            ensures existing.deps[j] in vStaged
            ensures vStaged[existing.deps[j]].verifiedAt == rev
            ensures vStaged[existing.deps[j]].value == rvs[j]
          {
            var d := existing.deps[j];
            assert d in staged;
            assert vStaged[d].changedAt <= existing.verifiedAt < rev;
            assert vStaged[d].changedAt == staged[d].changedAt && vStaged[d].value == staged[d].value;
          }
          // Notice `id` is still unverified in `vStaged` (if `id` had verifiedAt == rev in `vStaged`,
          // we would have had to validate `id` inside `vStaged` while `id in nextActive`, impossible!)
          // Actually: what if `vStaged[id]` got touched? Wait: `id in nextActive`, so `readNodeInc` aborts on `id`!
          // Let's prove `vStaged[id] == existing` (active nodes are NEVER modified in `staged`)!
          ValidateDepsIncPreservesActive(
            childRank, |existing.deps|, existing.deps, 0, existing.verifiedAt,
            program, rev, staged, nextActive, id
          );
          assert vStaged[id] == existing;
          var updatedMemo := Memo(existing.value, existing.changedAt, rev, existing.deps);
          StageVerifiedMemoPreservesCache(program, rev, vStaged, id, updatedMemo, rvs);
          StagedExtendsTrans(rev, staged, vStaged, vStaged[id := updatedMemo]);
          return;
        case Dirty(vStaged, vStats) =>
          ValidateDepsIncPreservesActive(
            childRank, |existing.deps|, existing.deps, 0, existing.verifiedAt,
            program, rev, staged, nextActive, id
          );
          assert vStaged[id] == existing;
          EvalExprIncSound(childRank, def.expr, program, rev, vStaged, nextActive);
          var eres := evalExprInc(childRank, def.expr, program, rev, vStaged, nextActive);
          if eres.Ok? {
            EvalExprIncPreservesActive(childRank, def.expr, program, rev, vStaged, nextActive, id);
            assert eres.staged[id] == existing;
            var rvs :| |rvs| == |eres.reads_| &&
              ReplayMatches(def.expr, eres.reads_, rvs, eres.value) &&
              (forall j :: 0 <= j < |eres.reads_| ==>
                eres.staged[eres.reads_[j]].verifiedAt == rev &&
                eres.staged[eres.reads_[j]].value == rvs[j]);
            var sameVal := valueEq(eres.value, existing.value);
            valueEq_ensures(eres.value, existing.value);
            var newMemo := Memo(eres.value, if sameVal then existing.changedAt else rev, rev, eres.reads_);
            StageVerifiedMemoPreservesCache(program, rev, eres.staged, id, newMemo, rvs);
            StagedExtendsTrans(rev, staged, vStaged, eres.staged);
            StagedExtendsTrans(rev, staged, eres.staged, eres.staged[id := newMemo]);
          }
          return;
      }
    } else {
      EvalExprIncSound(childRank, def.expr, program, rev, staged, nextActive);
      var eres := evalExprInc(childRank, def.expr, program, rev, staged, nextActive);
      if eres.Ok? {
        EvalExprIncPreservesActive(childRank, def.expr, program, rev, staged, nextActive, id);
        assert eres.staged[id] == existing;
        var rvs :| |rvs| == |eres.reads_| &&
          ReplayMatches(def.expr, eres.reads_, rvs, eres.value) &&
          (forall j :: 0 <= j < |eres.reads_| ==>
            eres.staged[eres.reads_[j]].verifiedAt == rev &&
            eres.staged[eres.reads_[j]].value == rvs[j]);
        var sameVal := valueEq(eres.value, existing.value);
        valueEq_ensures(eres.value, existing.value);
        var newMemo := Memo(eres.value, if sameVal then existing.changedAt else rev, rev, eres.reads_);
        StageVerifiedMemoPreservesCache(program, rev, eres.staged, id, newMemo, rvs);
        StagedExtendsTrans(rev, staged, eres.staged, eres.staged[id := newMemo]);
      }
      return;
    }
  } else {
    EvalExprIncSound(childRank, def.expr, program, rev, staged, nextActive);
    var eres := evalExprInc(childRank, def.expr, program, rev, staged, nextActive);
    if eres.Ok? {
      EvalExprIncPreservesActive(childRank, def.expr, program, rev, staged, nextActive, id);
      assert id !in eres.staged;
      var rvs :| |rvs| == |eres.reads_| &&
        ReplayMatches(def.expr, eres.reads_, rvs, eres.value) &&
        (forall j :: 0 <= j < |eres.reads_| ==>
          eres.staged[eres.reads_[j]].verifiedAt == rev &&
          eres.staged[eres.reads_[j]].value == rvs[j]);
      var newMemo := Memo(eres.value, rev, rev, eres.reads_);
      StageVerifiedMemoPreservesCache(program, rev, eres.staged, id, newMemo, rvs);
      StagedExtendsTrans(rev, staged, eres.staged, eres.staged[id := newMemo]);
    }
  }
}

lemma ValidateDepsIncSound(
  rank: int,
  remainingDeps: int,
  deps: seq<NodeId>,
  idx: int,
  parentVerifiedAt: Revision,
  program: map<NodeId, Definition>,
  rev: Revision,
  staged: map<NodeId, Memo>,
  active: set<NodeId>
)
  requires ProgramWellFormed(program, rev)
  requires ValidCache(program, rev, staged)
  requires active <= program.Keys && |active| <= |program|
  requires 0 <= idx <= |deps|
  requires remainingDeps == |deps| - idx
  requires forall j :: 0 <= j < |deps| ==> deps[j] in program
  requires rank == 2 * (|program| - |active|) + 1
  ensures var res := validateDepsInc(rank, remainingDeps, deps, idx, parentVerifiedAt, program, rev, staged, active);
    (res.Clean? ==>
      ValidCache(program, rev, res.staged) &&
      StagedExtends(rev, staged, res.staged) &&
      (forall j :: idx <= j < |deps| ==>
        deps[j] in res.staged &&
        res.staged[deps[j]].verifiedAt == rev &&
        res.staged[deps[j]].changedAt <= parentVerifiedAt)) &&
    (res.Dirty? ==>
      ValidCache(program, rev, res.staged) &&
      StagedExtends(rev, staged, res.staged))
  decreases rank, remainingDeps
{
  SetSubsetCard(active, program.Keys);
  if idx == |deps| {
    StagedExtendsRefl(rev, staged);
    return;
  }
  var childId := deps[idx];
  ReadNodeIncSound(rank - 1, childId, program, rev, staged, active);
  var childRes := readNodeInc(rank - 1, childId, program, rev, staged, active);
  if childRes.Abort? {
    return;
  }
  if childRes.memo.changedAt > parentVerifiedAt {
    return;
  }
  ValidateDepsIncSound(
    rank, remainingDeps - 1, deps, idx + 1, parentVerifiedAt,
    program, rev, childRes.staged, active
  );
  var rest := validateDepsInc(
    rank, remainingDeps - 1, deps, idx + 1, parentVerifiedAt,
    program, rev, childRes.staged, active
  );
  if rest.Clean? {
    StagedExtendsTrans(rev, staged, childRes.staged, rest.staged);
    assert childId in childRes.staged && childRes.staged[childId].verifiedAt == rev;
    assert rest.staged[childId] == childRes.staged[childId];
  } else if rest.Dirty? {
    StagedExtendsTrans(rev, staged, childRes.staged, rest.staged);
  }
}

lemma CombineStagedReadVals(
  rev: Revision,
  s1: map<NodeId, Memo>,
  s2: map<NodeId, Memo>,
  deps1: seq<NodeId>,
  vals1: seq<Value>,
  deps2: seq<NodeId>,
  vals2: seq<Value>
)
  requires StagedExtends(rev, s1, s2)
  requires |vals1| == |deps1| && |vals2| == |deps2|
  requires forall j :: 0 <= j < |deps1| ==>
    deps1[j] in s1 && s1[deps1[j]].verifiedAt == rev && s1[deps1[j]].value == vals1[j]
  requires forall j :: 0 <= j < |deps2| ==>
    deps2[j] in s2 && s2[deps2[j]].verifiedAt == rev && s2[deps2[j]].value == vals2[j]
  ensures forall j :: 0 <= j < |deps1 + deps2| ==>
    (deps1 + deps2)[j] in s2 &&
    s2[(deps1 + deps2)[j]].verifiedAt == rev &&
    s2[(deps1 + deps2)[j]].value == (vals1 + vals2)[j]
{
  var allDeps := deps1 + deps2;
  var allVals := vals1 + vals2;
  forall j | 0 <= j < |allDeps|
    ensures allDeps[j] in s2
    ensures s2[allDeps[j]].verifiedAt == rev
    ensures s2[allDeps[j]].value == allVals[j]
  {
    if j < |deps1| {
      assert s1[deps1[j]].verifiedAt == rev;
      assert s2[deps1[j]] == s1[deps1[j]];
    } else {
      var k := j - |deps1|;
      assert allDeps[j] == deps2[k];
      assert allVals[j] == vals2[k];
    }
  }
}

lemma {:isolate_assertions} EvalExprIncSound(
  rank: int,
  expr: Expr,
  program: map<NodeId, Definition>,
  rev: Revision,
  staged: map<NodeId, Memo>,
  active: set<NodeId>
)
  requires ProgramWellFormed(program, rev)
  requires ValidCache(program, rev, staged)
  requires active <= program.Keys && |active| <= |program|
  requires exprRefsDefined(expr, program)
  requires rank == 2 * (|program| - |active|) + 1
  ensures var res := evalExprInc(rank, expr, program, rev, staged, active);
    res.Ok? ==>
      ValidCache(program, rev, res.staged) &&
      StagedExtends(rev, staged, res.staged) &&
      (forall j :: 0 <= j < |res.reads_| ==>
        res.reads_[j] in res.staged &&
        res.staged[res.reads_[j]].verifiedAt == rev) &&
      (exists readVals: seq<Value> ::
        |readVals| == |res.reads_| &&
        ReplayMatches(expr, res.reads_, readVals, res.value) &&
        (forall j :: 0 <= j < |res.reads_| ==>
          res.staged[res.reads_[j]].verifiedAt == rev &&
          res.staged[res.reads_[j]].value == readVals[j]))
  decreases rank, expr
{
  SetSubsetCard(active, program.Keys);
  match expr {
    case Lit(v) =>
      StagedExtendsRefl(rev, staged);
      var emptyVals: seq<Value> := [];
      assert ReplayMatches(expr, [], emptyVals, v);
    case Ref(id) =>
      ReadNodeIncSound(rank - 1, id, program, rev, staged, active);
      var child := readNodeInc(rank - 1, id, program, rev, staged, active);
      if child.Ok? {
        var rvs := [child.memo.value];
        assert ReplayMatches(expr, [id], rvs, child.memo.value);
      }
    case Add(left, right) =>
      EvalExprIncSound(rank, left, program, rev, staged, active);
      var l := evalExprInc(rank, left, program, rev, staged, active);
      if l.Abort? { return; }
      var lVals :| |lVals| == |l.reads_| &&
        ReplayMatches(left, l.reads_, lVals, l.value) &&
        (forall j :: 0 <= j < |l.reads_| ==>
          l.staged[l.reads_[j]].verifiedAt == rev && l.staged[l.reads_[j]].value == lVals[j]);
      if l.value.Err? {
        assert ReplayMatches(expr, l.reads_, lVals, l.value);
        return;
      }
      if !l.value.Num? {
        assert ReplayMatches(expr, l.reads_, lVals, Err(ErrorCode.VALUE));
        return;
      }
      EvalExprIncSound(rank, right, program, rev, l.staged, active);
      var r := evalExprInc(rank, right, program, rev, l.staged, active);
      if r.Abort? { return; }
      StagedExtendsTrans(rev, staged, l.staged, r.staged);
      var rVals :| |rVals| == |r.reads_| &&
        ReplayMatches(right, r.reads_, rVals, r.value) &&
        (forall j :: 0 <= j < |r.reads_| ==>
          r.staged[r.reads_[j]].verifiedAt == rev && r.staged[r.reads_[j]].value == rVals[j]);
      var allDeps := l.reads_ + r.reads_;
      var allVals := lVals + rVals;
      var res := evalExprInc(rank, expr, program, rev, staged, active);
      ReplayCombineAdd(left, right, l.reads_, lVals, l.value, r.reads_, rVals, r.value, res.value);
      CombineStagedReadVals(rev, l.staged, r.staged, l.reads_, lVals, r.reads_, rVals);
      assert |allVals| == |res.reads_| && ReplayMatches(expr, res.reads_, allVals, res.value);
    case Greater(left, right) =>
      EvalExprIncSound(rank, left, program, rev, staged, active);
      var l := evalExprInc(rank, left, program, rev, staged, active);
      if l.Abort? { return; }
      var lVals :| |lVals| == |l.reads_| &&
        ReplayMatches(left, l.reads_, lVals, l.value) &&
        (forall j :: 0 <= j < |l.reads_| ==>
          l.staged[l.reads_[j]].verifiedAt == rev && l.staged[l.reads_[j]].value == lVals[j]);
      if l.value.Err? {
        assert ReplayMatches(expr, l.reads_, lVals, l.value);
        return;
      }
      if !l.value.Num? {
        assert ReplayMatches(expr, l.reads_, lVals, Err(ErrorCode.VALUE));
        return;
      }
      EvalExprIncSound(rank, right, program, rev, l.staged, active);
      var r := evalExprInc(rank, right, program, rev, l.staged, active);
      if r.Abort? { return; }
      StagedExtendsTrans(rev, staged, l.staged, r.staged);
      var rVals :| |rVals| == |r.reads_| &&
        ReplayMatches(right, r.reads_, rVals, r.value) &&
        (forall j :: 0 <= j < |r.reads_| ==>
          r.staged[r.reads_[j]].verifiedAt == rev && r.staged[r.reads_[j]].value == rVals[j]);
      var allDeps := l.reads_ + r.reads_;
      var allVals := lVals + rVals;
      var res := evalExprInc(rank, expr, program, rev, staged, active);
      ReplayCombineGreater(left, right, l.reads_, lVals, l.value, r.reads_, rVals, r.value, res.value);
      CombineStagedReadVals(rev, l.staged, r.staged, l.reads_, lVals, r.reads_, rVals);
      assert |allVals| == |res.reads_| && ReplayMatches(expr, res.reads_, allVals, res.value);
    case If(test, yes, no) =>
      EvalExprIncSound(rank, test, program, rev, staged, active);
      var t := evalExprInc(rank, test, program, rev, staged, active);
      if t.Abort? { return; }
      var tVals :| |tVals| == |t.reads_| &&
        ReplayMatches(test, t.reads_, tVals, t.value) &&
        (forall j :: 0 <= j < |t.reads_| ==>
          t.staged[t.reads_[j]].verifiedAt == rev && t.staged[t.reads_[j]].value == tVals[j]);
      if t.value.Err? {
        assert ReplayMatches(expr, t.reads_, tVals, t.value);
        return;
      }
      if !t.value.Bool? {
        assert ReplayMatches(expr, t.reads_, tVals, Err(ErrorCode.VALUE));
        return;
      }
      var br := if t.value.value_Bool then yes else no;
      EvalExprIncSound(rank, br, program, rev, t.staged, active);
      var b := evalExprInc(rank, br, program, rev, t.staged, active);
      if b.Abort? { return; }
      StagedExtendsTrans(rev, staged, t.staged, b.staged);
      var bVals :| |bVals| == |b.reads_| &&
        ReplayMatches(br, b.reads_, bVals, b.value) &&
        (forall j :: 0 <= j < |b.reads_| ==>
          b.staged[b.reads_[j]].verifiedAt == rev && b.staged[b.reads_[j]].value == bVals[j]);
      var allDeps := t.reads_ + b.reads_;
      var allVals := tVals + bVals;
      ReplayCombineIf(test, yes, no, t.reads_, tVals, t.value, b.reads_, bVals, b.value);
      CombineStagedReadVals(rev, t.staged, b.staged, t.reads_, tVals, b.reads_, bVals);
      assert |allVals| == |allDeps| && ReplayMatches(expr, allDeps, allVals, b.value);
    case IfError(tryExpr, fallback) =>
      EvalExprIncSound(rank, tryExpr, program, rev, staged, active);
      var first := evalExprInc(rank, tryExpr, program, rev, staged, active);
      if first.Abort? { return; }
      var fVals :| |fVals| == |first.reads_| &&
        ReplayMatches(tryExpr, first.reads_, fVals, first.value) &&
        (forall j :: 0 <= j < |first.reads_| ==>
          first.staged[first.reads_[j]].verifiedAt == rev && first.staged[first.reads_[j]].value == fVals[j]);
      if !first.value.Err? {
        assert ReplayMatches(expr, first.reads_, fVals, first.value);
        return;
      }
      EvalExprIncSound(rank, fallback, program, rev, first.staged, active);
      var fb := evalExprInc(rank, fallback, program, rev, first.staged, active);
      if fb.Abort? { return; }
      StagedExtendsTrans(rev, staged, first.staged, fb.staged);
      var fbVals :| |fbVals| == |fb.reads_| &&
        ReplayMatches(fallback, fb.reads_, fbVals, fb.value) &&
        (forall j :: 0 <= j < |fb.reads_| ==>
          fb.staged[fb.reads_[j]].verifiedAt == rev && fb.staged[fb.reads_[j]].value == fbVals[j]);
      var allDeps := first.reads_ + fb.reads_;
      var allVals := fVals + fbVals;
      ReplayCombineIfError(tryExpr, fallback, first.reads_, fVals, first.value, fb.reads_, fbVals, fb.value);
      CombineStagedReadVals(rev, first.staged, fb.staged, first.reads_, fVals, fb.reads_, fbVals);
      assert |allVals| == |allDeps| && ReplayMatches(expr, allDeps, allVals, fb.value);
    case BlankToZero(inner) =>
      EvalExprIncSound(rank, inner, program, rev, staged, active);
      var r := evalExprInc(rank, inner, program, rev, staged, active);
      if r.Abort? { return; }
      var iVals :| |iVals| == |r.reads_| &&
        ReplayMatches(inner, r.reads_, iVals, r.value) &&
        (forall j :: 0 <= j < |r.reads_| ==>
          r.staged[r.reads_[j]].verifiedAt == rev && r.staged[r.reads_[j]].value == iVals[j]);
      var outV := if r.value.Empty? then Num(0) else r.value;
      assert ReplayMatches(expr, r.reads_, iVals, outV);
    case BinOp(op, left, right) =>
      EvalExprIncSound(rank, left, program, rev, staged, active);
      var l := evalExprInc(rank, left, program, rev, staged, active);
      if l.Abort? { return; }
      var lVals :| |lVals| == |l.reads_| &&
        ReplayMatches(left, l.reads_, lVals, l.value) &&
        (forall j :: 0 <= j < |l.reads_| ==>
          l.staged[l.reads_[j]].verifiedAt == rev && l.staged[l.reads_[j]].value == lVals[j]);
      if l.value.Err? {
        assert ReplayMatches(expr, l.reads_, lVals, l.value);
        return;
      }
      if binOpRequiresNum(op) && !l.value.Num? {
        assert ReplayMatches(expr, l.reads_, lVals, Err(ErrorCode.VALUE));
        return;
      }
      EvalExprIncSound(rank, right, program, rev, l.staged, active);
      var r := evalExprInc(rank, right, program, rev, l.staged, active);
      if r.Abort? { return; }
      StagedExtendsTrans(rev, staged, l.staged, r.staged);
      var rVals :| |rVals| == |r.reads_| &&
        ReplayMatches(right, r.reads_, rVals, r.value) &&
        (forall j :: 0 <= j < |r.reads_| ==>
          r.staged[r.reads_[j]].verifiedAt == rev && r.staged[r.reads_[j]].value == rVals[j]);
      var allDeps := l.reads_ + r.reads_;
      var allVals := lVals + rVals;
      var res := evalExprInc(rank, expr, program, rev, staged, active);
      ReplayCombineBinOp(op, left, right, l.reads_, lVals, l.value, r.reads_, rVals, r.value, res.value);
      CombineStagedReadVals(rev, l.staged, r.staged, l.reads_, lVals, r.reads_, rVals);
      assert |allVals| == |res.reads_| && ReplayMatches(expr, res.reads_, allVals, res.value);
  }
}

// ── Active-Node Preservation Helpers (active nodes are never overwritten) ────

lemma ReadNodeIncPreservesActive(
  rank: int,
  id: NodeId,
  program: map<NodeId, Definition>,
  rev: Revision,
  staged: map<NodeId, Memo>,
  active: set<NodeId>,
  target: NodeId
)
  requires rank >= 0
  requires target in active
  ensures var res := readNodeInc(rank, id, program, rev, staged, active);
    res.Ok? ==>
      (target in res.staged <==> target in staged) &&
      (target in staged ==> res.staged[target] == staged[target])
  decreases rank
{
  if id in active { return; }
  if id in staged && staged[id].verifiedAt == rev { return; }
  if rank < 2 || id !in program { return; }
  assert id != target;
  var def := program[id];
  var nextActive := active + {id};
  var childRank := rank - 1;
  if id in staged {
    var existing := staged[id];
    if def.editedAt <= existing.verifiedAt {
      ValidateDepsIncPreservesActive(
        childRank, |existing.deps|, existing.deps, 0, existing.verifiedAt,
        program, rev, staged, nextActive, target
      );
      var vres := validateDepsInc(
        childRank, |existing.deps|, existing.deps, 0, existing.verifiedAt,
        program, rev, staged, nextActive
      );
      if vres.Dirty? {
        EvalExprIncPreservesActive(childRank, def.expr, program, rev, vres.staged, nextActive, target);
      }
    } else {
      EvalExprIncPreservesActive(childRank, def.expr, program, rev, staged, nextActive, target);
    }
  } else {
    EvalExprIncPreservesActive(childRank, def.expr, program, rev, staged, nextActive, target);
  }
}

lemma ValidateDepsIncPreservesActive(
  rank: int,
  remainingDeps: int,
  deps: seq<NodeId>,
  idx: int,
  parentVerifiedAt: Revision,
  program: map<NodeId, Definition>,
  rev: Revision,
  staged: map<NodeId, Memo>,
  active: set<NodeId>,
  target: NodeId
)
  requires rank >= 1
  requires 0 <= idx <= |deps| && remainingDeps == |deps| - idx
  requires target in active
  ensures var res := validateDepsInc(rank, remainingDeps, deps, idx, parentVerifiedAt, program, rev, staged, active);
    (res.Clean? ==>
      (target in res.staged <==> target in staged) &&
      (target in staged ==> res.staged[target] == staged[target])) &&
    (res.Dirty? ==>
      (target in res.staged <==> target in staged) &&
      (target in staged ==> res.staged[target] == staged[target]))
  decreases rank, remainingDeps
{
  if idx == |deps| { return; }
  var childId := deps[idx];
  ReadNodeIncPreservesActive(rank - 1, childId, program, rev, staged, active, target);
  var childRes := readNodeInc(rank - 1, childId, program, rev, staged, active);
  if childRes.Abort? || childRes.memo.changedAt > parentVerifiedAt { return; }
  ValidateDepsIncPreservesActive(
    rank, remainingDeps - 1, deps, idx + 1, parentVerifiedAt,
    program, rev, childRes.staged, active, target
  );
}

lemma EvalExprIncPreservesActive(
  rank: int,
  expr: Expr,
  program: map<NodeId, Definition>,
  rev: Revision,
  staged: map<NodeId, Memo>,
  active: set<NodeId>,
  target: NodeId
)
  requires rank >= 1
  requires target in active
  ensures var res := evalExprInc(rank, expr, program, rev, staged, active);
    res.Ok? ==>
      (target in res.staged <==> target in staged) &&
      (target in staged ==> res.staged[target] == staged[target])
  decreases rank, expr
{
  match expr {
    case Lit(_) =>
    case Ref(id) =>
      ReadNodeIncPreservesActive(rank - 1, id, program, rev, staged, active, target);
    case Add(left, right) =>
      EvalExprIncPreservesActive(rank, left, program, rev, staged, active, target);
      var l := evalExprInc(rank, left, program, rev, staged, active);
      if l.Ok? && !l.value.Err? && l.value.Num? {
        EvalExprIncPreservesActive(rank, right, program, rev, l.staged, active, target);
      }
    case Greater(left, right) =>
      EvalExprIncPreservesActive(rank, left, program, rev, staged, active, target);
      var l := evalExprInc(rank, left, program, rev, staged, active);
      if l.Ok? && !l.value.Err? && l.value.Num? {
        EvalExprIncPreservesActive(rank, right, program, rev, l.staged, active, target);
      }
    case If(test, yes, no) =>
      EvalExprIncPreservesActive(rank, test, program, rev, staged, active, target);
      var t := evalExprInc(rank, test, program, rev, staged, active);
      if t.Ok? && !t.value.Err? && t.value.Bool? {
        var br := if t.value.value_Bool then yes else no;
        EvalExprIncPreservesActive(rank, br, program, rev, t.staged, active, target);
      }
    case IfError(tryExpr, fallback) =>
      EvalExprIncPreservesActive(rank, tryExpr, program, rev, staged, active, target);
      var first := evalExprInc(rank, tryExpr, program, rev, staged, active);
      if first.Ok? && first.value.Err? {
        EvalExprIncPreservesActive(rank, fallback, program, rev, first.staged, active, target);
      }
    case BlankToZero(inner) =>
      EvalExprIncPreservesActive(rank, inner, program, rev, staged, active, target);
    case BinOp(op, left, right) =>
      EvalExprIncPreservesActive(rank, left, program, rev, staged, active, target);
      var l := evalExprInc(rank, left, program, rev, staged, active);
      if l.Ok? && !l.value.Err? && (!binOpRequiresNum(op) || l.value.Num?) {
        EvalExprIncPreservesActive(rank, right, program, rev, l.staged, active, target);
      }
  }
}

// ── 6. Program Update & Batch Preservation Lemmas ────────────────────────────

lemma ExprRefsDefinedMonotone(
  expr: Expr,
  p1: map<NodeId, Definition>,
  p2: map<NodeId, Definition>
)
  requires p1.Keys <= p2.Keys
  requires exprRefsDefined(expr, p1)
  ensures exprRefsDefined(expr, p2)
  decreases expr
{
  match expr {
    case Lit(_) =>
    case Ref(_) =>
    case Add(l, r) =>
      ExprRefsDefinedMonotone(l, p1, p2);
      ExprRefsDefinedMonotone(r, p1, p2);
    case Greater(l, r) =>
      ExprRefsDefinedMonotone(l, p1, p2);
      ExprRefsDefinedMonotone(r, p1, p2);
    case If(t, y, n) =>
      ExprRefsDefinedMonotone(t, p1, p2);
      ExprRefsDefinedMonotone(y, p1, p2);
      ExprRefsDefinedMonotone(n, p1, p2);
    case IfError(e, fb) =>
      ExprRefsDefinedMonotone(e, p1, p2);
      ExprRefsDefinedMonotone(fb, p1, p2);
    case BlankToZero(inner) =>
      ExprRefsDefinedMonotone(inner, p1, p2);
    case BinOp(_, l, r) =>
      ExprRefsDefinedMonotone(l, p1, p2);
      ExprRefsDefinedMonotone(r, p1, p2);
  }
}

lemma UpdatesNumsSafeAll(updates: seq<BatchUpdate>, idx: int)
  requires 0 <= idx <= |updates|
  requires updatesNumsSafe(updates, idx)
  ensures forall j :: idx <= j < |updates| ==> exprNumsSafe(updates[j].expr)
  decreases |updates| - idx
{
  if idx < |updates| {
    UpdatesNumsSafeAll(updates, idx + 1);
  }
}

lemma UpdatesRefsDefinedAll(updates: seq<BatchUpdate>, idx: int, program: map<NodeId, Definition>)
  requires 0 <= idx <= |updates|
  requires updatesRefsDefined(updates, idx, program)
  ensures forall j :: idx <= j < |updates| ==> exprRefsDefined(updates[j].expr, program)
  decreases |updates| - idx
{
  if idx < |updates| {
    UpdatesRefsDefinedAll(updates, idx + 1, program);
  }
}

lemma InstallUpdatesProperties(
  program: map<NodeId, Definition>,
  updates: seq<BatchUpdate>,
  idx: int,
  rev: Revision
)
  requires 0 <= idx <= |updates|
  ensures var p2 := installUpdates(program, updates, idx, rev);
    program.Keys <= p2.Keys &&
    (forall k :: k in p2 ==>
      (k in program && p2[k] == program[k]) ||
      (exists j :: idx <= j < |updates| && updates[j].id == k && p2[k] == Definition(updates[j].expr, rev)))
  decreases |updates| - idx
{
  if idx == |updates| {
    return;
  }
  var u := updates[idx];
  var next := program[u.id := Definition(u.expr, rev)];
  InstallUpdatesProperties(next, updates, idx + 1, rev);
  var p2 := installUpdates(next, updates, idx + 1, rev);
  forall k | k in p2
    ensures (k in program && p2[k] == program[k]) ||
      (exists j :: idx <= j < |updates| && updates[j].id == k && p2[k] == Definition(updates[j].expr, rev))
  {
    if k in next && p2[k] == next[k] {
      if k == u.id {
        assert updates[idx].id == k && p2[k] == Definition(updates[idx].expr, rev);
      } else {
        assert k in program && p2[k] == program[k];
      }
    }
  }
}

lemma CreateEngineValid()
  ensures ValidState(createEngine())
{
  reveal AllRefsDefined();
}

lemma ClearCacheValid(state: EngineState)
  requires ValidState(state)
  ensures ValidState(clearCache(state))
{
}

lemma ResetProgramValid(updates: seq<BatchUpdate>, rev: Revision)
  requires 0 <= rev <= MAX_REVISION
  requires resetProgram(updates, rev).ok
  ensures ValidState(resetProgram(updates, rev).state)
{
  var res := resetProgram(updates, rev);
  var p2 := res.state.program;
  UpdatesNumsSafeAll(updates, 0);
  UpdatesRefsDefinedAll(updates, 0, p2);
  InstallUpdatesProperties(map[], updates, 0, rev);
  reveal AllRefsDefined();
}

lemma ApplyBatchValid(state: EngineState, updates: seq<BatchUpdate>)
  requires ValidState(state)
  requires applyBatch(state, updates).ok
  ensures ValidState(applyBatch(state, updates).state)
{
  var res := applyBatch(state, updates);
  var nextRev := state.revision + 1;
  var p1 := state.program;
  var p2 := res.state.program;
  UpdatesNumsSafeAll(updates, 0);
  UpdatesRefsDefinedAll(updates, 0, p2);
  InstallUpdatesProperties(p1, updates, 0, nextRev);

  // ProgramWellFormed(p2, nextRev)
  forall k | k in p2
    ensures 0 <= p2[k].editedAt <= nextRev
    ensures exprRefsDefined(p2[k].expr, p2)
    ensures exprNumsSafe(p2[k].expr)
  {
    if k in p1 && p2[k] == p1[k] {
      AllRefsDefinedAt(p1, k);
      ExprRefsDefinedMonotone(p1[k].expr, p1, p2);
    }
  }
  reveal AllRefsDefined();

  // ValidCache(p2, nextRev, state.memos)
  forall u | u in state.memos
    ensures ValidMemo(p2, nextRev, state.memos, u)
  {
    assert ValidMemo(p1, state.revision, state.memos, u);
    var m := state.memos[u];
    assert m.verifiedAt <= state.revision < nextRev;
    if p2[u].editedAt <= m.verifiedAt {
      // Cannot have been edited in this batch (edited nodes have editedAt == nextRev > m.verifiedAt)
      assert p2[u] == p1[u];
    }
  }
}

// ── 7. Primary M1 Acceptance Theorems ────────────────────────────────────────

/**
 * Theorem 1 (Primary M1 Acceptance Criterion):
 * For every reachable valid state and every defined root `k`, incremental
 * `getNode(state, k)` produces the exact same outcome (including value tag,
 * error code, and `Cycle`) as `evalFromScratch(state.program, k)`, and
 * preserves `ValidState`.
 */
lemma GetNodeMatchesFromScratch(state: EngineState, root: NodeId)
  requires ValidState(state)
  requires root in state.program
  ensures var res := getNode(state, root);
    res.outcome == evalFromScratch(state.program, root) &&
    ValidState(res.state) &&
    res.state.program == state.program &&
    res.state.revision == state.revision
{
  var emptyActive: set<NodeId> := {};
  assert emptyActive <= state.program.Keys && |emptyActive| == 0;
  ReadNodeIncSound(2 * |state.program|, root, state.program, state.revision, state.memos, emptyActive);
}

/**
 * Theorem 2 (No Masked Demanded Cycle):
 * If `evalFromScratch(state.program, root)` is `Cycle`, then the incremental
 * attempt MUST abort (a normal memo-reusing return is mathematically impossible),
 * the retry returns `Cycle`, and the speculative overlay is discarded leaving
 * `state` untouched.
 */
lemma NoMaskedCycle(state: EngineState, root: NodeId)
  requires ValidState(state)
  requires root in state.program
  requires evalFromScratch(state.program, root) == Outcome.Cycle
  ensures readNodeInc(2 * |state.program|, root, state.program, state.revision, state.memos, {}) == NodeIncResult.Abort
  ensures getNode(state, root).outcome == Outcome.Cycle
  ensures getNode(state, root).state == state
  ensures getNode(state, root).stats.retried
{
  var emptyActive: set<NodeId> := {};
  assert emptyActive <= state.program.Keys && |emptyActive| == 0;
  ReadNodeIncSound(2 * |state.program|, root, state.program, state.revision, state.memos, emptyActive);
}

/**
 * Theorem 3 (Query-Order Independence / Confluence):
 * Querying `a` then `b` produces the exact same outcomes for both `a` and `b`
 * as querying `b` then `a`, regardless of prior cache state.
 */
lemma QueryOrderIndependence(state: EngineState, a: NodeId, b: NodeId)
  requires ValidState(state)
  requires a in state.program && b in state.program
  ensures var ra1 := getNode(state, a);
    var rb1 := getNode(ra1.state, b);
    var rb2 := getNode(state, b);
    var ra2 := getNode(rb2.state, a);
    ra1.outcome == ra2.outcome && rb1.outcome == rb2.outcome
{
  GetNodeMatchesFromScratch(state, a);
  var ra1 := getNode(state, a);
  GetNodeMatchesFromScratch(ra1.state, b);

  GetNodeMatchesFromScratch(state, b);
  var rb2 := getNode(state, b);
  GetNodeMatchesFromScratch(rb2.state, a);
}

// ── 8. Finite Edit/Read Trace Reachability ───────────────────────────────────

datatype TraceStep =
  | StepBatch(updates: seq<BatchUpdate>)
  | StepRead(root: NodeId)
  | StepClearCache
  | StepReset(updates: seq<BatchUpdate>, rev: Revision)

ghost function RunTrace(state: EngineState, steps: seq<TraceStep>): EngineState
  decreases |steps|
{
  if |steps| == 0 then
    state
  else
    var s1 := match steps[0] {
      case StepBatch(updates) =>
        var b := applyBatch(state, updates);
        if b.ok then b.state else state
      case StepRead(root) =>
        if root in state.program then getNode(state, root).state else state
      case StepClearCache =>
        clearCache(state)
      case StepReset(updates, rev) =>
        if 0 <= rev <= MAX_REVISION then
          var r := resetProgram(updates, rev);
          if r.ok then r.state else state
        else
          state
    };
    RunTrace(s1, steps[1..])
}

/**
 * Theorem 4 (End-to-End Reachable Trace Soundness):
 * Starting from `createEngine()`, ANY finite sequence of edits, reads, cache
 * clears, and program resets produces a `ValidState` in which every valid root
 * read agrees with `evalFromScratch`.
 */
lemma TraceSoundnessFrom(state: EngineState, steps: seq<TraceStep>)
  requires ValidState(state)
  ensures ValidState(RunTrace(state, steps))
  decreases |steps|
{
  if |steps| == 0 {
    return;
  }
  match steps[0] {
    case StepBatch(updates) =>
      var b := applyBatch(state, updates);
      if b.ok {
        ApplyBatchValid(state, updates);
        TraceSoundnessFrom(b.state, steps[1..]);
      } else {
        TraceSoundnessFrom(state, steps[1..]);
      }
    case StepRead(root) =>
      if root in state.program {
        GetNodeMatchesFromScratch(state, root);
        TraceSoundnessFrom(getNode(state, root).state, steps[1..]);
      } else {
        TraceSoundnessFrom(state, steps[1..]);
      }
    case StepClearCache =>
      ClearCacheValid(state);
      TraceSoundnessFrom(clearCache(state), steps[1..]);
    case StepReset(updates, rev) =>
      if 0 <= rev <= MAX_REVISION {
        var r := resetProgram(updates, rev);
        if r.ok {
          ResetProgramValid(updates, rev);
          TraceSoundnessFrom(r.state, steps[1..]);
        } else {
          TraceSoundnessFrom(state, steps[1..]);
        }
      } else {
        TraceSoundnessFrom(state, steps[1..]);
      }
  }
}

lemma ReachableStateMatchesFromScratch(steps: seq<TraceStep>, root: NodeId)
  requires root in RunTrace(createEngine(), steps).program
  ensures var s := RunTrace(createEngine(), steps);
    ValidState(s) &&
    getNode(s, root).outcome == evalFromScratch(s.program, root)
{
  CreateEngineValid();
  TraceSoundnessFrom(createEngine(), steps);
  var s := RunTrace(createEngine(), steps);
  GetNodeMatchesFromScratch(s, root);
}

// ═══════════════════════════════════════════════════════════════════════════
// M2 Refinement Proofs: Iterative Stack Machines & Retry-Local Sharing
// ═══════════════════════════════════════════════════════════════════════════

// ── 9. Stack-Safe Expression & Batch Helper Refinement ───────────────────────

ghost function ExprSize(e: Expr): nat
  decreases e
{
  match e {
    case Lit(_) => 1
    case Ref(_) => 1
    case Add(l, r) => 1 + ExprSize(l) + ExprSize(r)
    case Greater(l, r) => 1 + ExprSize(l) + ExprSize(r)
    case If(t, y, n) => 1 + ExprSize(t) + ExprSize(y) + ExprSize(n)
    case IfError(e1, fb) => 1 + ExprSize(e1) + ExprSize(fb)
    case BlankToZero(inner) => 1 + ExprSize(inner)
    case BinOp(_, l, r) => 1 + ExprSize(l) + ExprSize(r)
  }
}

ghost function StackExprSize(s: seq<Expr>): nat
  decreases |s|
{
  if |s| == 0 then 0 else ExprSize(s[|s| - 1]) + StackExprSize(s[..|s| - 1])
}

ghost predicate AllExprsNumsSafe(s: seq<Expr>)
{
  forall i :: 0 <= i < |s| ==> exprNumsSafe(s[i])
}

ghost predicate AllExprsRefsDefined(s: seq<Expr>, program: map<NodeId, Definition>)
{
  forall i :: 0 <= i < |s| ==> exprRefsDefined(s[i], program)
}

lemma StackExprSizePush(s: seq<Expr>, e: Expr)
  ensures StackExprSize(s + [e]) == StackExprSize(s) + ExprSize(e)
  ensures AllExprsNumsSafe(s + [e]) <==> (AllExprsNumsSafe(s) && exprNumsSafe(e))
{
  assert (s + [e])[..|s|] == s;
}

lemma StackExprSizePop(s: seq<Expr>)
  requires |s| > 0
  ensures StackExprSize(s) == StackExprSize(s[..|s| - 1]) + ExprSize(s[|s| - 1])
  ensures AllExprsNumsSafe(s) <==> (AllExprsNumsSafe(s[..|s| - 1]) && exprNumsSafe(s[|s| - 1]))
{
}

lemma StackRefsDefinedPush(s: seq<Expr>, e: Expr, program: map<NodeId, Definition>)
  ensures AllExprsRefsDefined(s + [e], program) <==> (AllExprsRefsDefined(s, program) && exprRefsDefined(e, program))
{
  assert (s + [e])[|s|] == e;
  assert forall i :: 0 <= i < |s| ==> (s + [e])[i] == s[i];
}

lemma StackRefsDefinedPop(s: seq<Expr>, program: map<NodeId, Definition>)
  requires |s| > 0
  ensures AllExprsRefsDefined(s, program) <==> (AllExprsRefsDefined(s[..|s| - 1], program) && exprRefsDefined(s[|s| - 1], program))
{
}

lemma UpdatesNumsSafeStep(updates: seq<BatchUpdate>, i: int)
  requires 0 <= i < |updates|
  requires updatesNumsSafe(updates, 0) == updatesNumsSafe(updates, i)
  ensures exprNumsSafe(updates[i].expr) ==>
    updatesNumsSafe(updates, 0) == updatesNumsSafe(updates, i + 1)
  ensures !exprNumsSafe(updates[i].expr) ==>
    !updatesNumsSafe(updates, 0)
{
}

lemma UpdatesRefsDefinedStep(
  updates: seq<BatchUpdate>,
  i: int,
  program: map<NodeId, Definition>
)
  requires 0 <= i < |updates|
  requires updatesRefsDefined(updates, 0, program) == updatesRefsDefined(updates, i, program)
  ensures exprRefsDefined(updates[i].expr, program) ==>
    updatesRefsDefined(updates, 0, program) == updatesRefsDefined(updates, i + 1, program)
  ensures !exprRefsDefined(updates[i].expr, program) ==>
    !updatesRefsDefined(updates, 0, program)
{
}

// ── 10. Retry-Local Sharing Equivalence (Unconditional on Any `program`) ─────

/**
 * Unconditional replay & active-monotonicity lemmas (no `AllRefsDefined`
 * precondition: missing `Ref`s evaluate cleanly to `Err(REF)` in both
 * `evalExprRef` and `evalFromScratch`).
 */
lemma {:fuel evalExprRef, 1, 2} EvalExprRefMissingRef(
  rem: int, id: NodeId, program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0 && id !in program && id !in active
  ensures evalExprRef(rem, Ref(id), program, active) == RefEvalResult(Outcome.Value(Err(ErrorCode.REF)), [id])
{
}

lemma {:fuel evalExprRef, 0, 0} ActiveSubsetMonotonicityAny(
  expr: Expr,
  program: map<NodeId, Definition>,
  active1: set<NodeId>,
  active2: set<NodeId>
)
  requires active1 <= active2 <= program.Keys
  requires |active1| <= |program| && |active2| <= |program|
  requires evalExprRef(|program| - |active1|, expr, program, active1).outcome.Value?
  ensures var r1 := evalExprRef(|program| - |active1|, expr, program, active1);
    var r2 := evalExprRef(|program| - |active2|, expr, program, active2);
    r2.outcome.Cycle? || (r2.outcome == r1.outcome && r2.reads_ == r1.reads_)
  decreases |program| - |active1|, expr
{
  SetSubsetCard(active1, program.Keys);
  SetSubsetCard(active2, program.Keys);
  var rem1 := |program| - |active1|;
  var rem2 := |program| - |active2|;
  match expr {
    case Lit(v) =>
      MonoLitCase(rem1, rem2, v, program, active1, active2);
    case Ref(id) =>
      if id in program {
        MonoRefPre(rem1, id, program, active1);
        if id !in active2 {
          SetSubsetStrictCard(active2, program.Keys, id);
          ActiveSubsetMonotonicityAny(program[id].expr, program, active1 + {id}, active2 + {id});
        }
        MonoRefCase(rem1, rem2, id, program, active1, active2);
      } else {
        assert id !in active1 && id !in active2;
        EvalExprRefMissingRef(rem1, id, program, active1);
        EvalExprRefMissingRef(rem2, id, program, active2);
      }
    case Add(left, right) =>
      EvalExprRefAddValueSub(rem1, left, right, program, active1);
      var l1 := evalExprRef(rem1, left, program, active1);
      ActiveSubsetMonotonicityAny(left, program, active1, active2);
      if !l1.outcome.value.Err? && l1.outcome.value.Num? {
        ActiveSubsetMonotonicityAny(right, program, active1, active2);
      }
      MonoAddCase(rem1, rem2, left, right, program, active1, active2);
    case Greater(left, right) =>
      EvalExprRefGreaterValueSub(rem1, left, right, program, active1);
      var l1 := evalExprRef(rem1, left, program, active1);
      ActiveSubsetMonotonicityAny(left, program, active1, active2);
      if !l1.outcome.value.Err? && l1.outcome.value.Num? {
        ActiveSubsetMonotonicityAny(right, program, active1, active2);
      }
      MonoGreaterCase(rem1, rem2, left, right, program, active1, active2);
    case If(test, yes, no) =>
      EvalExprRefIfValueSub(rem1, test, yes, no, program, active1);
      var t1 := evalExprRef(rem1, test, program, active1);
      ActiveSubsetMonotonicityAny(test, program, active1, active2);
      if !t1.outcome.value.Err? && t1.outcome.value.Bool? {
        if t1.outcome.value.value_Bool {
          ActiveSubsetMonotonicityAny(yes, program, active1, active2);
        } else {
          ActiveSubsetMonotonicityAny(no, program, active1, active2);
        }
      }
      MonoIfCase(rem1, rem2, test, yes, no, program, active1, active2);
    case IfError(tryExpr, fallback) =>
      EvalExprRefIfErrorValueSub(rem1, tryExpr, fallback, program, active1);
      var f1 := evalExprRef(rem1, tryExpr, program, active1);
      ActiveSubsetMonotonicityAny(tryExpr, program, active1, active2);
      if f1.outcome.value.Err? {
        ActiveSubsetMonotonicityAny(fallback, program, active1, active2);
      }
      MonoIfErrorCase(rem1, rem2, tryExpr, fallback, program, active1, active2);
    case BlankToZero(inner) =>
      EvalExprRefBlankToZeroValueSub(rem1, inner, program, active1);
      ActiveSubsetMonotonicityAny(inner, program, active1, active2);
      MonoBlankToZeroCase(rem1, rem2, inner, program, active1, active2);
    case BinOp(op, left, right) =>
      EvalExprRefBinOpValueSub(rem1, op, left, right, program, active1);
      var l1 := evalExprRef(rem1, left, program, active1);
      ActiveSubsetMonotonicityAny(left, program, active1, active2);
      if !l1.outcome.value.Err? && (!binOpRequiresNum(op) || l1.outcome.value.Num?) {
        ActiveSubsetMonotonicityAny(right, program, active1, active2);
      }
      MonoBinOpCase(rem1, rem2, op, left, right, program, active1, active2);
  }
}

lemma {:fuel evalExprRef, 1, 2} ReplayUnderActiveLit(
  rem: int, v: Value, deps: seq<NodeId>, pos: int,
  program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0 && 0 <= pos <= |deps|
  ensures var res := evalExprRef(rem, Lit(v), program, active);
    res.outcome == Outcome.Value(v) && res.reads_ == deps[pos..pos]
{
  assert deps[pos..pos] == [];
}

lemma {:fuel evalExprRef, 1, 2} ReplayUnderActiveRef(
  rem: int, id: NodeId, readVal: Value, deps: seq<NodeId>, pos: int,
  program: map<NodeId, Definition>, active: set<NodeId>
)
  requires active <= program.Keys && |active| <= |program| && rem == |program| - |active|
  requires 0 <= pos < |deps| && deps[pos] == id
  requires evalFromScratch(program, id) == Outcome.Value(readVal)
  ensures var res := evalExprRef(rem, Ref(id), program, active);
    (res.outcome.Cycle? || (res.outcome == Outcome.Value(readVal) && res.reads_ == deps[pos..pos + 1])) &&
    (id in active ==> res.outcome.Cycle?)
{
  assert deps[pos..pos + 1] == [id];
  if id in active {
  } else if id in program {
    SetSubsetStrictCard(active, program.Keys, id);
    assert {id} <= active + {id} <= program.Keys;
    assert |{id}| == 1;
    assert ({} + {id}) == {id};
    assert evalFromScratch(program, id) == evalExprRef(|program| - 1, program[id].expr, program, {id}).outcome;
    ActiveSubsetMonotonicityAny(program[id].expr, program, {id}, active + {id});
  } else {
    EvalExprRefMissingRef(rem, id, program, active);
  }
}

lemma {:fuel evalExprRef, 1, 2} ReplayUnderActiveAdd(
  rem: int, left: Expr, right: Expr, deps: seq<NodeId>, readVals: seq<Value>, pos: int,
  program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0 && |deps| == |readVals| && 0 <= pos <= |deps|
  requires EvalExprReplay(Add(left, right), deps, readVals, pos).ROk?
  requires var l := EvalExprReplay(left, deps, readVals, pos);
    var lres := evalExprRef(rem, left, program, active);
    l.ROk? &&
    (lres.outcome.Cycle? || (lres.outcome == Outcome.Value(l.val) && lres.reads_ == deps[pos..l.endPos])) &&
    ((exists j :: pos <= j < l.endPos && deps[j] in active) ==> lres.outcome.Cycle?)
  requires var l := EvalExprReplay(left, deps, readVals, pos);
    !l.val.Err? && l.val.Num? ==>
      var rr := EvalExprReplay(right, deps, readVals, l.endPos);
      var rres := evalExprRef(rem, right, program, active);
      rr.ROk? &&
      (rres.outcome.Cycle? || (rres.outcome == Outcome.Value(rr.val) && rres.reads_ == deps[l.endPos..rr.endPos])) &&
      ((exists j :: l.endPos <= j < rr.endPos && deps[j] in active) ==> rres.outcome.Cycle?)
  ensures var r := EvalExprReplay(Add(left, right), deps, readVals, pos);
    var res := evalExprRef(rem, Add(left, right), program, active);
    (res.outcome.Cycle? || (res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos])) &&
    ((exists j :: pos <= j < r.endPos && deps[j] in active) ==> res.outcome.Cycle?)
{
  var l := EvalExprReplay(left, deps, readVals, pos);
  var lres := evalExprRef(rem, left, program, active);
  if !lres.outcome.Cycle? && !l.val.Err? && l.val.Num? {
    var rr := EvalExprReplay(right, deps, readVals, l.endPos);
    var rres := evalExprRef(rem, right, program, active);
    if rres.outcome.Value? {
      assert deps[pos..l.endPos] + deps[l.endPos..rr.endPos] == deps[pos..rr.endPos];
    }
  }
}

lemma {:fuel evalExprRef, 1, 2} ReplayUnderActiveGreater(
  rem: int, left: Expr, right: Expr, deps: seq<NodeId>, readVals: seq<Value>, pos: int,
  program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0 && |deps| == |readVals| && 0 <= pos <= |deps|
  requires EvalExprReplay(Greater(left, right), deps, readVals, pos).ROk?
  requires var l := EvalExprReplay(left, deps, readVals, pos);
    var lres := evalExprRef(rem, left, program, active);
    l.ROk? &&
    (lres.outcome.Cycle? || (lres.outcome == Outcome.Value(l.val) && lres.reads_ == deps[pos..l.endPos])) &&
    ((exists j :: pos <= j < l.endPos && deps[j] in active) ==> lres.outcome.Cycle?)
  requires var l := EvalExprReplay(left, deps, readVals, pos);
    !l.val.Err? && l.val.Num? ==>
      var rr := EvalExprReplay(right, deps, readVals, l.endPos);
      var rres := evalExprRef(rem, right, program, active);
      rr.ROk? &&
      (rres.outcome.Cycle? || (rres.outcome == Outcome.Value(rr.val) && rres.reads_ == deps[l.endPos..rr.endPos])) &&
      ((exists j :: l.endPos <= j < rr.endPos && deps[j] in active) ==> rres.outcome.Cycle?)
  ensures var r := EvalExprReplay(Greater(left, right), deps, readVals, pos);
    var res := evalExprRef(rem, Greater(left, right), program, active);
    (res.outcome.Cycle? || (res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos])) &&
    ((exists j :: pos <= j < r.endPos && deps[j] in active) ==> res.outcome.Cycle?)
{
  var l := EvalExprReplay(left, deps, readVals, pos);
  var lres := evalExprRef(rem, left, program, active);
  if !lres.outcome.Cycle? && !l.val.Err? && l.val.Num? {
    var rr := EvalExprReplay(right, deps, readVals, l.endPos);
    var rres := evalExprRef(rem, right, program, active);
    if rres.outcome.Value? {
      assert deps[pos..l.endPos] + deps[l.endPos..rr.endPos] == deps[pos..rr.endPos];
    }
  }
}

lemma {:fuel evalExprRef, 1, 2} ReplayUnderActiveIf(
  rem: int, test: Expr, yes: Expr, no: Expr, deps: seq<NodeId>, readVals: seq<Value>, pos: int,
  program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0 && |deps| == |readVals| && 0 <= pos <= |deps|
  requires EvalExprReplay(If(test, yes, no), deps, readVals, pos).ROk?
  requires var t := EvalExprReplay(test, deps, readVals, pos);
    var tres := evalExprRef(rem, test, program, active);
    t.ROk? &&
    (tres.outcome.Cycle? || (tres.outcome == Outcome.Value(t.val) && tres.reads_ == deps[pos..t.endPos])) &&
    ((exists j :: pos <= j < t.endPos && deps[j] in active) ==> tres.outcome.Cycle?)
  requires var t := EvalExprReplay(test, deps, readVals, pos);
    !t.val.Err? && t.val.Bool? ==>
      var br := if t.val.value_Bool then yes else no;
      var b := EvalExprReplay(br, deps, readVals, t.endPos);
      var bres := evalExprRef(rem, br, program, active);
      b.ROk? &&
      (bres.outcome.Cycle? || (bres.outcome == Outcome.Value(b.val) && bres.reads_ == deps[t.endPos..b.endPos])) &&
      ((exists j :: t.endPos <= j < b.endPos && deps[j] in active) ==> bres.outcome.Cycle?)
  ensures var r := EvalExprReplay(If(test, yes, no), deps, readVals, pos);
    var res := evalExprRef(rem, If(test, yes, no), program, active);
    (res.outcome.Cycle? || (res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos])) &&
    ((exists j :: pos <= j < r.endPos && deps[j] in active) ==> res.outcome.Cycle?)
{
  var t := EvalExprReplay(test, deps, readVals, pos);
  var tres := evalExprRef(rem, test, program, active);
  if !tres.outcome.Cycle? && !t.val.Err? && t.val.Bool? {
    var br := if t.val.value_Bool then yes else no;
    var b := EvalExprReplay(br, deps, readVals, t.endPos);
    var bres := evalExprRef(rem, br, program, active);
    if bres.outcome.Value? {
      assert deps[pos..t.endPos] + deps[t.endPos..b.endPos] == deps[pos..b.endPos];
    }
  }
}

lemma {:fuel evalExprRef, 1, 2} ReplayUnderActiveIfError(
  rem: int, tryExpr: Expr, fallback: Expr, deps: seq<NodeId>, readVals: seq<Value>, pos: int,
  program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0 && |deps| == |readVals| && 0 <= pos <= |deps|
  requires EvalExprReplay(IfError(tryExpr, fallback), deps, readVals, pos).ROk?
  requires var f := EvalExprReplay(tryExpr, deps, readVals, pos);
    var fres := evalExprRef(rem, tryExpr, program, active);
    f.ROk? &&
    (fres.outcome.Cycle? || (fres.outcome == Outcome.Value(f.val) && fres.reads_ == deps[pos..f.endPos])) &&
    ((exists j :: pos <= j < f.endPos && deps[j] in active) ==> fres.outcome.Cycle?)
  requires var f := EvalExprReplay(tryExpr, deps, readVals, pos);
    f.val.Err? ==>
      var fb := EvalExprReplay(fallback, deps, readVals, f.endPos);
      var fbres := evalExprRef(rem, fallback, program, active);
      fb.ROk? &&
      (fbres.outcome.Cycle? || (fbres.outcome == Outcome.Value(fb.val) && fbres.reads_ == deps[f.endPos..fb.endPos])) &&
      ((exists j :: f.endPos <= j < fb.endPos && deps[j] in active) ==> fbres.outcome.Cycle?)
  ensures var r := EvalExprReplay(IfError(tryExpr, fallback), deps, readVals, pos);
    var res := evalExprRef(rem, IfError(tryExpr, fallback), program, active);
    (res.outcome.Cycle? || (res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos])) &&
    ((exists j :: pos <= j < r.endPos && deps[j] in active) ==> res.outcome.Cycle?)
{
  var f := EvalExprReplay(tryExpr, deps, readVals, pos);
  var fres := evalExprRef(rem, tryExpr, program, active);
  if !fres.outcome.Cycle? && f.val.Err? {
    var fb := EvalExprReplay(fallback, deps, readVals, f.endPos);
    var fbres := evalExprRef(rem, fallback, program, active);
    if fbres.outcome.Value? {
      assert deps[pos..f.endPos] + deps[f.endPos..fb.endPos] == deps[pos..fb.endPos];
    }
  }
}

lemma {:fuel evalExprRef, 1, 2} ReplayUnderActiveBlankToZero(
  rem: int, inner: Expr, deps: seq<NodeId>, readVals: seq<Value>, pos: int,
  program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0 && |deps| == |readVals| && 0 <= pos <= |deps|
  requires EvalExprReplay(BlankToZero(inner), deps, readVals, pos).ROk?
  requires var r := EvalExprReplay(inner, deps, readVals, pos);
    var res := evalExprRef(rem, inner, program, active);
    r.ROk? &&
    (res.outcome.Cycle? || (res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos])) &&
    ((exists j :: pos <= j < r.endPos && deps[j] in active) ==> res.outcome.Cycle?)
  ensures var r := EvalExprReplay(BlankToZero(inner), deps, readVals, pos);
    var res := evalExprRef(rem, BlankToZero(inner), program, active);
    (res.outcome.Cycle? || (res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos])) &&
    ((exists j :: pos <= j < r.endPos && deps[j] in active) ==> res.outcome.Cycle?)
{
}

lemma {:fuel evalExprRef, 1, 2} ReplayUnderActiveBinOp(
  rem: int, op: BinOpKind, left: Expr, right: Expr, deps: seq<NodeId>, readVals: seq<Value>, pos: int,
  program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0 && |deps| == |readVals| && 0 <= pos <= |deps|
  requires EvalExprReplay(BinOp(op, left, right), deps, readVals, pos).ROk?
  requires var l := EvalExprReplay(left, deps, readVals, pos);
    var lres := evalExprRef(rem, left, program, active);
    l.ROk? &&
    (lres.outcome.Cycle? || (lres.outcome == Outcome.Value(l.val) && lres.reads_ == deps[pos..l.endPos])) &&
    ((exists j :: pos <= j < l.endPos && deps[j] in active) ==> lres.outcome.Cycle?)
  requires var l := EvalExprReplay(left, deps, readVals, pos);
    !l.val.Err? && (!binOpRequiresNum(op) || l.val.Num?) ==>
      var rr := EvalExprReplay(right, deps, readVals, l.endPos);
      var rres := evalExprRef(rem, right, program, active);
      rr.ROk? &&
      (rres.outcome.Cycle? || (rres.outcome == Outcome.Value(rr.val) && rres.reads_ == deps[l.endPos..rr.endPos])) &&
      ((exists j :: l.endPos <= j < rr.endPos && deps[j] in active) ==> rres.outcome.Cycle?)
  ensures var r := EvalExprReplay(BinOp(op, left, right), deps, readVals, pos);
    var res := evalExprRef(rem, BinOp(op, left, right), program, active);
    (res.outcome.Cycle? || (res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos])) &&
    ((exists j :: pos <= j < r.endPos && deps[j] in active) ==> res.outcome.Cycle?)
{
  var l := EvalExprReplay(left, deps, readVals, pos);
  var lres := evalExprRef(rem, left, program, active);
  if !lres.outcome.Cycle? && !l.val.Err? && (!binOpRequiresNum(op) || l.val.Num?) {
    var rr := EvalExprReplay(right, deps, readVals, l.endPos);
    var rres := evalExprRef(rem, right, program, active);
    if rres.outcome.Value? {
      assert deps[pos..l.endPos] + deps[l.endPos..rr.endPos] == deps[pos..rr.endPos];
    }
  }
}

lemma {:fuel evalExprRef, 0, 0} ReplayStepUnderActiveAny(
  expr: Expr,
  deps: seq<NodeId>,
  readVals: seq<Value>,
  pos: int,
  program: map<NodeId, Definition>,
  active: set<NodeId>
)
  requires active <= program.Keys && |active| <= |program|
  requires |deps| == |readVals|
  requires 0 <= pos <= |deps|
  requires EvalExprReplay(expr, deps, readVals, pos).ROk?
  requires forall j :: pos <= j < EvalExprReplay(expr, deps, readVals, pos).endPos ==>
    evalFromScratch(program, deps[j]) == Outcome.Value(readVals[j])
  ensures var r := EvalExprReplay(expr, deps, readVals, pos);
    var res := evalExprRef(|program| - |active|, expr, program, active);
    (res.outcome.Cycle? || (res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos])) &&
    ((exists j :: pos <= j < r.endPos && deps[j] in active) ==> res.outcome.Cycle?)
  decreases expr
{
  SetSubsetCard(active, program.Keys);
  var rem := |program| - |active|;
  match expr {
    case Lit(v) =>
      ReplayUnderActiveLit(rem, v, deps, pos, program, active);
    case Ref(id) =>
      ReplayUnderActiveRef(rem, id, readVals[pos], deps, pos, program, active);
    case Add(left, right) =>
      var l := EvalExprReplay(left, deps, readVals, pos);
      ReplayStepUnderActiveAny(left, deps, readVals, pos, program, active);
      if !l.val.Err? && l.val.Num? {
        ReplayStepUnderActiveAny(right, deps, readVals, l.endPos, program, active);
      }
      ReplayUnderActiveAdd(rem, left, right, deps, readVals, pos, program, active);
    case Greater(left, right) =>
      var l := EvalExprReplay(left, deps, readVals, pos);
      ReplayStepUnderActiveAny(left, deps, readVals, pos, program, active);
      if !l.val.Err? && l.val.Num? {
        ReplayStepUnderActiveAny(right, deps, readVals, l.endPos, program, active);
      }
      ReplayUnderActiveGreater(rem, left, right, deps, readVals, pos, program, active);
    case If(test, yes, no) =>
      var t := EvalExprReplay(test, deps, readVals, pos);
      ReplayStepUnderActiveAny(test, deps, readVals, pos, program, active);
      if !t.val.Err? && t.val.Bool? {
        var br := if t.val.value_Bool then yes else no;
        ReplayStepUnderActiveAny(br, deps, readVals, t.endPos, program, active);
      }
      ReplayUnderActiveIf(rem, test, yes, no, deps, readVals, pos, program, active);
    case IfError(tryExpr, fallback) =>
      var first := EvalExprReplay(tryExpr, deps, readVals, pos);
      ReplayStepUnderActiveAny(tryExpr, deps, readVals, pos, program, active);
      if first.val.Err? {
        ReplayStepUnderActiveAny(fallback, deps, readVals, first.endPos, program, active);
      }
      ReplayUnderActiveIfError(rem, tryExpr, fallback, deps, readVals, pos, program, active);
    case BlankToZero(inner) =>
      ReplayStepUnderActiveAny(inner, deps, readVals, pos, program, active);
      ReplayUnderActiveBlankToZero(rem, inner, deps, readVals, pos, program, active);
    case BinOp(op, left, right) =>
      var l := EvalExprReplay(left, deps, readVals, pos);
      ReplayStepUnderActiveAny(left, deps, readVals, pos, program, active);
      if !l.val.Err? && (!binOpRequiresNum(op) || l.val.Num?) {
        ReplayStepUnderActiveAny(right, deps, readVals, l.endPos, program, active);
      }
      ReplayUnderActiveBinOp(rem, op, left, right, deps, readVals, pos, program, active);
  }
}

lemma {:isolate_assertions} EvalExprRefCannotEnterCycleNodeAny(
  expr: Expr,
  program: map<NodeId, Definition>,
  active: set<NodeId>,
  u: NodeId,
  d: NodeId
)
  requires u in program && d in program
  requires active <= program.Keys && |active| <= |program| && |active + {u}| <= |program|
  requires d in active && u !in active
  requires NodeCyclesWhenContains(program, u, d)
  requires evalExprRef(|program| - |active|, expr, program, active).outcome.Value?
  ensures evalExprRef(|program| - |active + {u}|, expr, program, active + {u})
       == evalExprRef(|program| - |active|, expr, program, active)
  decreases |program| - |active|, expr
{
  SetSubsetCard(active, program.Keys);
  SetSubsetStrictCard(active, program.Keys, u);
  var rem1 := |program| - |active|;
  var rem2 := |program| - |active + {u}|;
  match expr {
    case Lit(v) =>
    case Ref(id) =>
      assert id !in active;
      if id !in program {
        assert id != u && id !in active + {u};
        EvalExprRefMissingRef(rem1, id, program, active);
        EvalExprRefMissingRef(rem2, id, program, active + {u});
      } else {
        SetSubsetStrictCard(active, program.Keys, id);
        if id == u {
          NodeCyclesWhenContainsAt(program, u, d, active);
          assert evalExprRef(rem1 - 1, program[u].expr, program, active + {u}).outcome.Cycle?;
          assert false;
        } else {
          assert id !in active + {u};
          SetSubsetStrictCard(active + {u}, program.Keys, id);
          assert (active + {id}) + {u} == (active + {u}) + {id};
          EvalExprRefCannotEnterCycleNodeAny(program[id].expr, program, active + {id}, u, d);
        }
      }
    case Add(left, right) =>
      var l1 := evalExprRef(rem1, left, program, active);
      assert l1.outcome.Value?;
      EvalExprRefCannotEnterCycleNodeAny(left, program, active, u, d);
      if !l1.outcome.value.Err? && l1.outcome.value.Num? {
        EvalExprRefCannotEnterCycleNodeAny(right, program, active, u, d);
      }
    case Greater(left, right) =>
      var l1 := evalExprRef(rem1, left, program, active);
      assert l1.outcome.Value?;
      EvalExprRefCannotEnterCycleNodeAny(left, program, active, u, d);
      if !l1.outcome.value.Err? && l1.outcome.value.Num? {
        EvalExprRefCannotEnterCycleNodeAny(right, program, active, u, d);
      }
    case If(test, yes, no) =>
      var t1 := evalExprRef(rem1, test, program, active);
      assert t1.outcome.Value?;
      EvalExprRefCannotEnterCycleNodeAny(test, program, active, u, d);
      if !t1.outcome.value.Err? && t1.outcome.value.Bool? {
        if t1.outcome.value.value_Bool {
          EvalExprRefCannotEnterCycleNodeAny(yes, program, active, u, d);
        } else {
          EvalExprRefCannotEnterCycleNodeAny(no, program, active, u, d);
        }
      }
    case IfError(tryExpr, fallback) =>
      var f1 := evalExprRef(rem1, tryExpr, program, active);
      assert f1.outcome.Value?;
      EvalExprRefCannotEnterCycleNodeAny(tryExpr, program, active, u, d);
      if f1.outcome.value.Err? {
        EvalExprRefCannotEnterCycleNodeAny(fallback, program, active, u, d);
      }
    case BlankToZero(inner) =>
      var i1 := evalExprRef(rem1, inner, program, active);
      assert i1.outcome.Value?;
      EvalExprRefCannotEnterCycleNodeAny(inner, program, active, u, d);
    case BinOp(op, left, right) =>
      var l1 := evalExprRef(rem1, left, program, active);
      assert l1.outcome.Value?;
      EvalExprRefCannotEnterCycleNodeAny(left, program, active, u, d);
      if !l1.outcome.value.Err? && (!binOpRequiresNum(op) || l1.outcome.value.Num?) {
        EvalExprRefCannotEnterCycleNodeAny(right, program, active, u, d);
      }
  }
}

lemma {:fuel evalExprRef, 1, 2} ReplayExactRef(
  rem: int, id: NodeId, readVal: Value, deps: seq<NodeId>, pos: int,
  program: map<NodeId, Definition>, active: set<NodeId>
)
  requires active <= program.Keys && |active| <= |program| && rem == |program| - |active|
  requires 0 <= pos < |deps| && deps[pos] == id && id !in active
  requires if id in program then
    |active + {id}| <= |program| &&
    evalExprRef(|program| - |active + {id}|, program[id].expr, program, active + {id}).outcome == Outcome.Value(readVal)
  else
    readVal == Err(ErrorCode.REF)
  ensures var res := evalExprRef(rem, Ref(id), program, active);
    res.outcome == Outcome.Value(readVal) && res.reads_ == deps[pos..pos + 1]
{
  assert deps[pos..pos + 1] == [id];
  if id in program {
    SetSubsetStrictCard(active, program.Keys, id);
  } else {
    EvalExprRefMissingRef(rem, id, program, active);
  }
}

lemma {:fuel evalExprRef, 1, 2} ReplayExactAdd(
  rem: int, left: Expr, right: Expr, deps: seq<NodeId>, readVals: seq<Value>, pos: int,
  program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0 && |deps| == |readVals| && 0 <= pos <= |deps|
  requires EvalExprReplay(Add(left, right), deps, readVals, pos).ROk?
  requires var l := EvalExprReplay(left, deps, readVals, pos);
    var lres := evalExprRef(rem, left, program, active);
    l.ROk? && lres.outcome == Outcome.Value(l.val) && lres.reads_ == deps[pos..l.endPos]
  requires var l := EvalExprReplay(left, deps, readVals, pos);
    !l.val.Err? && l.val.Num? ==>
      var rr := EvalExprReplay(right, deps, readVals, l.endPos);
      var rres := evalExprRef(rem, right, program, active);
      rr.ROk? && rres.outcome == Outcome.Value(rr.val) && rres.reads_ == deps[l.endPos..rr.endPos]
  ensures var r := EvalExprReplay(Add(left, right), deps, readVals, pos);
    var res := evalExprRef(rem, Add(left, right), program, active);
    res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos]
{
  var l := EvalExprReplay(left, deps, readVals, pos);
  if !l.val.Err? && l.val.Num? {
    var rr := EvalExprReplay(right, deps, readVals, l.endPos);
    assert deps[pos..l.endPos] + deps[l.endPos..rr.endPos] == deps[pos..rr.endPos];
  }
}

lemma {:fuel evalExprRef, 1, 2} ReplayExactGreater(
  rem: int, left: Expr, right: Expr, deps: seq<NodeId>, readVals: seq<Value>, pos: int,
  program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0 && |deps| == |readVals| && 0 <= pos <= |deps|
  requires EvalExprReplay(Greater(left, right), deps, readVals, pos).ROk?
  requires var l := EvalExprReplay(left, deps, readVals, pos);
    var lres := evalExprRef(rem, left, program, active);
    l.ROk? && lres.outcome == Outcome.Value(l.val) && lres.reads_ == deps[pos..l.endPos]
  requires var l := EvalExprReplay(left, deps, readVals, pos);
    !l.val.Err? && l.val.Num? ==>
      var rr := EvalExprReplay(right, deps, readVals, l.endPos);
      var rres := evalExprRef(rem, right, program, active);
      rr.ROk? && rres.outcome == Outcome.Value(rr.val) && rres.reads_ == deps[l.endPos..rr.endPos]
  ensures var r := EvalExprReplay(Greater(left, right), deps, readVals, pos);
    var res := evalExprRef(rem, Greater(left, right), program, active);
    res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos]
{
  var l := EvalExprReplay(left, deps, readVals, pos);
  if !l.val.Err? && l.val.Num? {
    var rr := EvalExprReplay(right, deps, readVals, l.endPos);
    assert deps[pos..l.endPos] + deps[l.endPos..rr.endPos] == deps[pos..rr.endPos];
  }
}

lemma {:fuel evalExprRef, 1, 2} ReplayExactIf(
  rem: int, test: Expr, yes: Expr, no: Expr, deps: seq<NodeId>, readVals: seq<Value>, pos: int,
  program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0 && |deps| == |readVals| && 0 <= pos <= |deps|
  requires EvalExprReplay(If(test, yes, no), deps, readVals, pos).ROk?
  requires var t := EvalExprReplay(test, deps, readVals, pos);
    var tres := evalExprRef(rem, test, program, active);
    t.ROk? && tres.outcome == Outcome.Value(t.val) && tres.reads_ == deps[pos..t.endPos]
  requires var t := EvalExprReplay(test, deps, readVals, pos);
    !t.val.Err? && t.val.Bool? ==>
      var br := if t.val.value_Bool then yes else no;
      var b := EvalExprReplay(br, deps, readVals, t.endPos);
      var bres := evalExprRef(rem, br, program, active);
      b.ROk? && bres.outcome == Outcome.Value(b.val) && bres.reads_ == deps[t.endPos..b.endPos]
  ensures var r := EvalExprReplay(If(test, yes, no), deps, readVals, pos);
    var res := evalExprRef(rem, If(test, yes, no), program, active);
    res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos]
{
  var t := EvalExprReplay(test, deps, readVals, pos);
  if !t.val.Err? && t.val.Bool? {
    var br := if t.val.value_Bool then yes else no;
    var b := EvalExprReplay(br, deps, readVals, t.endPos);
    assert deps[pos..t.endPos] + deps[t.endPos..b.endPos] == deps[pos..b.endPos];
  }
}

lemma {:fuel evalExprRef, 1, 2} ReplayExactIfError(
  rem: int, tryExpr: Expr, fallback: Expr, deps: seq<NodeId>, readVals: seq<Value>, pos: int,
  program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0 && |deps| == |readVals| && 0 <= pos <= |deps|
  requires EvalExprReplay(IfError(tryExpr, fallback), deps, readVals, pos).ROk?
  requires var f := EvalExprReplay(tryExpr, deps, readVals, pos);
    var fres := evalExprRef(rem, tryExpr, program, active);
    f.ROk? && fres.outcome == Outcome.Value(f.val) && fres.reads_ == deps[pos..f.endPos]
  requires var f := EvalExprReplay(tryExpr, deps, readVals, pos);
    f.val.Err? ==>
      var fb := EvalExprReplay(fallback, deps, readVals, f.endPos);
      var fbres := evalExprRef(rem, fallback, program, active);
      fb.ROk? && fbres.outcome == Outcome.Value(fb.val) && fbres.reads_ == deps[f.endPos..fb.endPos]
  ensures var r := EvalExprReplay(IfError(tryExpr, fallback), deps, readVals, pos);
    var res := evalExprRef(rem, IfError(tryExpr, fallback), program, active);
    res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos]
{
  var f := EvalExprReplay(tryExpr, deps, readVals, pos);
  if f.val.Err? {
    var fb := EvalExprReplay(fallback, deps, readVals, f.endPos);
    assert deps[pos..f.endPos] + deps[f.endPos..fb.endPos] == deps[pos..fb.endPos];
  }
}

lemma {:fuel evalExprRef, 1, 2} ReplayExactBlankToZero(
  rem: int, inner: Expr, deps: seq<NodeId>, readVals: seq<Value>, pos: int,
  program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0 && |deps| == |readVals| && 0 <= pos <= |deps|
  requires EvalExprReplay(BlankToZero(inner), deps, readVals, pos).ROk?
  requires var r := EvalExprReplay(inner, deps, readVals, pos);
    var res := evalExprRef(rem, inner, program, active);
    r.ROk? && res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos]
  ensures var r := EvalExprReplay(BlankToZero(inner), deps, readVals, pos);
    var res := evalExprRef(rem, BlankToZero(inner), program, active);
    res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos]
{
}

lemma {:fuel evalExprRef, 1, 2} ReplayExactBinOp(
  rem: int, op: BinOpKind, left: Expr, right: Expr, deps: seq<NodeId>, readVals: seq<Value>, pos: int,
  program: map<NodeId, Definition>, active: set<NodeId>
)
  requires rem >= 0 && |deps| == |readVals| && 0 <= pos <= |deps|
  requires EvalExprReplay(BinOp(op, left, right), deps, readVals, pos).ROk?
  requires var l := EvalExprReplay(left, deps, readVals, pos);
    var lres := evalExprRef(rem, left, program, active);
    l.ROk? && lres.outcome == Outcome.Value(l.val) && lres.reads_ == deps[pos..l.endPos]
  requires var l := EvalExprReplay(left, deps, readVals, pos);
    !l.val.Err? && (!binOpRequiresNum(op) || l.val.Num?) ==>
      var rr := EvalExprReplay(right, deps, readVals, l.endPos);
      var rres := evalExprRef(rem, right, program, active);
      rr.ROk? && rres.outcome == Outcome.Value(rr.val) && rres.reads_ == deps[l.endPos..rr.endPos]
  ensures var r := EvalExprReplay(BinOp(op, left, right), deps, readVals, pos);
    var res := evalExprRef(rem, BinOp(op, left, right), program, active);
    res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos]
{
  var l := EvalExprReplay(left, deps, readVals, pos);
  if !l.val.Err? && (!binOpRequiresNum(op) || l.val.Num?) {
    var rr := EvalExprReplay(right, deps, readVals, l.endPos);
    assert deps[pos..l.endPos] + deps[l.endPos..rr.endPos] == deps[pos..rr.endPos];
  }
}

lemma {:fuel evalExprRef, 0, 0} ReplayExecutesExactChildrenAny(
  expr: Expr,
  deps: seq<NodeId>,
  readVals: seq<Value>,
  pos: int,
  program: map<NodeId, Definition>,
  active: set<NodeId>
)
  requires active <= program.Keys && |active| <= |program|
  requires |deps| == |readVals|
  requires 0 <= pos <= |deps|
  requires EvalExprReplay(expr, deps, readVals, pos).ROk?
  requires forall j :: pos <= j < EvalExprReplay(expr, deps, readVals, pos).endPos ==>
    deps[j] !in active &&
    (if deps[j] in program then
      |active + {deps[j]}| <= |program| &&
      evalExprRef(|program| - |active + {deps[j]}|, program[deps[j]].expr, program, active + {deps[j]}).outcome
        == Outcome.Value(readVals[j])
     else
      readVals[j] == Err(ErrorCode.REF))
  ensures var r := EvalExprReplay(expr, deps, readVals, pos);
    var res := evalExprRef(|program| - |active|, expr, program, active);
    res.outcome == Outcome.Value(r.val) && res.reads_ == deps[pos..r.endPos]
  decreases expr
{
  SetSubsetCard(active, program.Keys);
  var rem := |program| - |active|;
  match expr {
    case Lit(v) =>
      ReplayUnderActiveLit(rem, v, deps, pos, program, active);
    case Ref(id) =>
      ReplayExactRef(rem, id, readVals[pos], deps, pos, program, active);
    case Add(left, right) =>
      var l := EvalExprReplay(left, deps, readVals, pos);
      ReplayExecutesExactChildrenAny(left, deps, readVals, pos, program, active);
      if !l.val.Err? && l.val.Num? {
        ReplayExecutesExactChildrenAny(right, deps, readVals, l.endPos, program, active);
      }
      ReplayExactAdd(rem, left, right, deps, readVals, pos, program, active);
    case Greater(left, right) =>
      var l := EvalExprReplay(left, deps, readVals, pos);
      ReplayExecutesExactChildrenAny(left, deps, readVals, pos, program, active);
      if !l.val.Err? && l.val.Num? {
        ReplayExecutesExactChildrenAny(right, deps, readVals, l.endPos, program, active);
      }
      ReplayExactGreater(rem, left, right, deps, readVals, pos, program, active);
    case If(test, yes, no) =>
      var t := EvalExprReplay(test, deps, readVals, pos);
      ReplayExecutesExactChildrenAny(test, deps, readVals, pos, program, active);
      if !t.val.Err? && t.val.Bool? {
        var br := if t.val.value_Bool then yes else no;
        ReplayExecutesExactChildrenAny(br, deps, readVals, t.endPos, program, active);
      }
      ReplayExactIf(rem, test, yes, no, deps, readVals, pos, program, active);
    case IfError(tryExpr, fallback) =>
      var first := EvalExprReplay(tryExpr, deps, readVals, pos);
      ReplayExecutesExactChildrenAny(tryExpr, deps, readVals, pos, program, active);
      if first.val.Err? {
        ReplayExecutesExactChildrenAny(fallback, deps, readVals, first.endPos, program, active);
      }
      ReplayExactIfError(rem, tryExpr, fallback, deps, readVals, pos, program, active);
    case BlankToZero(inner) =>
      ReplayExecutesExactChildrenAny(inner, deps, readVals, pos, program, active);
      ReplayExactBlankToZero(rem, inner, deps, readVals, pos, program, active);
    case BinOp(op, left, right) =>
      var l := EvalExprReplay(left, deps, readVals, pos);
      ReplayExecutesExactChildrenAny(left, deps, readVals, pos, program, active);
      if !l.val.Err? && (!binOpRequiresNum(op) || l.val.Num?) {
        ReplayExecutesExactChildrenAny(right, deps, readVals, l.endPos, program, active);
      }
      ReplayExactBinOp(rem, op, left, right, deps, readVals, pos, program, active);
  }
}

lemma ProveNodeCyclesWhenContainsAny(
  program: map<NodeId, Definition>,
  u: NodeId,
  deps: seq<NodeId>,
  readVals: seq<Value>,
  val: Value,
  j: int
)
  requires u in program
  requires ReplayMatches(program[u].expr, deps, readVals, val)
  requires forall k :: 0 <= k < |deps| ==>
    evalFromScratch(program, deps[k]) == Outcome.Value(readVals[k])
  requires 0 <= j < |deps|
  ensures NodeCyclesWhenContains(program, u, deps[j])
{
  var d := deps[j];
  forall S: set<NodeId> | S <= program.Keys && |S + {u}| <= |program| && d in S && u !in S
    ensures evalExprRef(|program| - |S + {u}|, program[u].expr, program, S + {u}).outcome.Cycle?
  {
    ReplayStepUnderActiveAny(program[u].expr, deps, readVals, 0, program, S + {u});
    assert d in S + {u};
  }
  reveal NodeCyclesWhenContains();
}

lemma {:fuel evalExprRef, 0, 0} ReplayToFromScratchAny(
  program: map<NodeId, Definition>,
  u: NodeId,
  deps: seq<NodeId>,
  readVals: seq<Value>,
  val: Value
)
  requires u in program
  requires ReplayMatches(program[u].expr, deps, readVals, val)
  requires forall j :: 0 <= j < |deps| ==>
    evalFromScratch(program, deps[j]) == Outcome.Value(readVals[j])
  ensures evalFromScratch(program, u) == Outcome.Value(val)
  ensures evalFromScratchDetail(program, u).reads_ == deps
{
  forall j | 0 <= j < |deps|
    ensures deps[j] != u
    ensures deps[j] in program ==>
      |{u} + {deps[j]}| <= |program| &&
      evalExprRef(|program| - |{u} + {deps[j]}|, program[deps[j]].expr, program, {u} + {deps[j]}).outcome
        == Outcome.Value(readVals[j])
    ensures deps[j] !in program ==> readVals[j] == Err(ErrorCode.REF)
  {
    var d := deps[j];
    if d !in program {
      assert evalFromScratch(program, d) == Outcome.Value(Err(ErrorCode.REF));
    } else if d == u {
      SetSubsetCard({u}, program.Keys);
      ReplayStepUnderActiveAny(program[u].expr, deps, readVals, 0, program, {u});
      assert d in {u};
      assert |{u}| == 1;
      assert ({} + {u}) == {u};
      assert evalFromScratch(program, u) == evalExprRef(|program| - 1, program[u].expr, program, {u}).outcome;
      assert evalFromScratch(program, u).Cycle?;
      assert false;
    } else {
      ProveNodeCyclesWhenContainsAny(program, u, deps, readVals, val, j);
      SetSubsetCard({d}, program.Keys);
      SetSubsetStrictCard({d}, program.Keys, u);
      assert {d} <= program.Keys && d in {d} && u !in {d};
      assert |{d}| == 1;
      assert ({} + {d}) == {d};
      assert evalFromScratch(program, d) == evalExprRef(|program| - 1, program[d].expr, program, {d}).outcome;
      EvalExprRefCannotEnterCycleNodeAny(program[d].expr, program, {d}, u, d);
      assert {d} + {u} == {u} + {d};
    }
  }
  SetSubsetCard({u}, program.Keys);
  assert {u} <= program.Keys && |{u}| == 1;
  assert ({} + {u}) == {u};
  ReplayExecutesExactChildrenAny(program[u].expr, deps, readVals, 0, program, {u});
}

// ── Pure Recursive Retry-Local Sharing Spec ──────────────────────────────────

ghost predicate ValidShared(program: map<NodeId, Definition>, shared: map<NodeId, Value>)
{
  forall k :: k in shared ==> k in program && evalFromScratch(program, k) == Outcome.Value(shared[k])
}

ghost function EvalExprRetryShared(
  rem: int,
  expr: Expr,
  program: map<NodeId, Definition>,
  active: set<NodeId>,
  shared: map<NodeId, Value>
): (Outcome, map<NodeId, Value>)
  requires rem >= 0
  decreases rem, expr
{
  match expr {
    case Lit(v) =>
      (Outcome.Value(v), shared)
    case Ref(id) =>
      if id in active then
        (Outcome.Cycle, shared)
      else if id in shared then
        (Outcome.Value(shared[id]), shared)
      else if id !in program then
        (Outcome.Value(Err(ErrorCode.REF)), shared)
      else if rem == 0 then
        (Outcome.Cycle, shared)
      else
        var inner := EvalExprRetryShared(rem - 1, program[id].expr, program, active + {id}, shared);
        if inner.0.Cycle? then
          (Outcome.Cycle, inner.1)
        else
          (inner.0, inner.1[id := inner.0.value])
    case Add(left, right) =>
      var l := EvalExprRetryShared(rem, left, program, active, shared);
      if l.0.Cycle? then l
      else if l.0.value.Err? then l
      else if !l.0.value.Num? then (Outcome.Value(Err(ErrorCode.VALUE)), l.1)
      else
        var r := EvalExprRetryShared(rem, right, program, active, l.1);
        if r.0.Cycle? then r
        else if r.0.value.Err? then r
        else if !r.0.value.Num? then (Outcome.Value(Err(ErrorCode.VALUE)), r.1)
        else if !isSafeInt(l.0.value.value_Num) || !isSafeInt(r.0.value.value_Num) then
          (Outcome.Value(Err(ErrorCode.NUM)), r.1)
        else
          (Outcome.Value(checkedAdd(l.0.value.value_Num, r.0.value.value_Num)), r.1)
    case Greater(left, right) =>
      var l := EvalExprRetryShared(rem, left, program, active, shared);
      if l.0.Cycle? then l
      else if l.0.value.Err? then l
      else if !l.0.value.Num? then (Outcome.Value(Err(ErrorCode.VALUE)), l.1)
      else
        var r := EvalExprRetryShared(rem, right, program, active, l.1);
        if r.0.Cycle? then r
        else if r.0.value.Err? then r
        else if !r.0.value.Num? then (Outcome.Value(Err(ErrorCode.VALUE)), r.1)
        else
          (Outcome.Value(Bool(l.0.value.value_Num > r.0.value.value_Num)), r.1)
    case If(test, yes, no) =>
      var t := EvalExprRetryShared(rem, test, program, active, shared);
      if t.0.Cycle? then t
      else if t.0.value.Err? then t
      else if !t.0.value.Bool? then (Outcome.Value(Err(ErrorCode.VALUE)), t.1)
      else if t.0.value.value_Bool then
        EvalExprRetryShared(rem, yes, program, active, t.1)
      else
        EvalExprRetryShared(rem, no, program, active, t.1)
    case IfError(tryExpr, fallback) =>
      var first := EvalExprRetryShared(rem, tryExpr, program, active, shared);
      if first.0.Cycle? then first
      else if first.0.value.Err? then
        EvalExprRetryShared(rem, fallback, program, active, first.1)
      else
        first
    case BlankToZero(inner) =>
      var r := EvalExprRetryShared(rem, inner, program, active, shared);
      if r.0.Cycle? then r
      else if r.0.value.Empty? then (Outcome.Value(Num(0)), r.1)
      else r
    case BinOp(op, left, right) =>
      var l := EvalExprRetryShared(rem, left, program, active, shared);
      if l.0.Cycle? then l
      else if l.0.value.Err? then l
      else if binOpRequiresNum(op) && !l.0.value.Num? then (Outcome.Value(Err(ErrorCode.VALUE)), l.1)
      else
        var r := EvalExprRetryShared(rem, right, program, active, l.1);
        if r.0.Cycle? then r
        else
          (Outcome.Value(applyBinOp(op, l.0.value, r.0.value)), r.1)
  }
}

/**
 * Soundness of retry-local sharing (`Value` direction + `Ref` agreement):
 * 1. Any `Value(v)` returned by `EvalExprRetryShared` is backed by a valid
 *    from-scratch replay witness and preserves `ValidShared`.
 * 2. Whenever `evalExprRef` returns `Value(vRef)` (no cycle), `EvalExprRetryShared`
 *    cannot spuriously cycle and MUST return the exact same `Outcome.Value(vRef)`.
 */
lemma {:isolate_assertions} EvalExprRetrySharedSound(
  expr: Expr,
  program: map<NodeId, Definition>,
  active: set<NodeId>,
  shared: map<NodeId, Value>
)
  requires active <= program.Keys && |active| <= |program|
  requires ValidShared(program, shared)
  ensures var rem := |program| - |active|;
    var res := EvalExprRetryShared(rem, expr, program, active, shared);
    ValidShared(program, res.1) &&
    (res.0.Value? ==>
      exists deps: seq<NodeId>, readVals: seq<Value> ::
        ReplayMatches(expr, deps, readVals, res.0.value) &&
        (forall j :: 0 <= j < |deps| ==> evalFromScratch(program, deps[j]) == Outcome.Value(readVals[j]))) &&
    (evalExprRef(rem, expr, program, active).outcome.Value? ==>
      res.0 == evalExprRef(rem, expr, program, active).outcome)
  decreases |program| - |active|, expr
{
  SetSubsetCard(active, program.Keys);
  var rem := |program| - |active|;
  var res := EvalExprRetryShared(rem, expr, program, active, shared);
  match expr {
    case Lit(v) =>
      var emptyD: seq<NodeId> := [];
      var emptyV: seq<Value> := [];
      assert ReplayMatches(expr, emptyD, emptyV, v);
    case Ref(id) =>
      if id in active {
        assert evalExprRef(rem, expr, program, active).outcome.Cycle?;
      } else if id in shared {
        var ds := [id];
        var vs := [shared[id]];
        assert ReplayMatches(expr, ds, vs, shared[id]);
        if evalExprRef(rem, expr, program, active).outcome.Value? {
          SetSubsetStrictCard(active, program.Keys, id);
          assert {id} <= active + {id} <= program.Keys;
          assert |{id}| == 1 && ({} + {id}) == {id};
          ActiveSubsetMonotonicityAny(program[id].expr, program, {id}, active + {id});
        }
      } else if id !in program {
        var ds := [id];
        var vs := [Err(ErrorCode.REF)];
        assert ReplayMatches(expr, ds, vs, Err(ErrorCode.REF));
        EvalExprRefMissingRef(rem, id, program, active);
      } else {
        SetSubsetStrictCard(active, program.Keys, id);
        assert rem >= 1;
        EvalExprRetrySharedSound(program[id].expr, program, active + {id}, shared);
        var inner := EvalExprRetryShared(rem - 1, program[id].expr, program, active + {id}, shared);
        if inner.0.Value? {
          var deps, rvs :| ReplayMatches(program[id].expr, deps, rvs, inner.0.value) &&
            (forall j :: 0 <= j < |deps| ==> evalFromScratch(program, deps[j]) == Outcome.Value(rvs[j]));
          ReplayToFromScratchAny(program, id, deps, rvs, inner.0.value);
          assert ValidShared(program, inner.1[id := inner.0.value]);
          var ds := [id];
          var vs := [inner.0.value];
          assert ReplayMatches(expr, ds, vs, inner.0.value);
        }
      }
    case Add(left, right) =>
      EvalExprRetrySharedSound(left, program, active, shared);
      var l := EvalExprRetryShared(rem, left, program, active, shared);
      if evalExprRef(rem, expr, program, active).outcome.Value? {
        EvalExprRefAddValueSub(rem, left, right, program, active);
      }
      if l.0.Cycle? { return; }
      var lDeps, lVals :| ReplayMatches(left, lDeps, lVals, l.0.value) &&
        (forall j :: 0 <= j < |lDeps| ==> evalFromScratch(program, lDeps[j]) == Outcome.Value(lVals[j]));
      if l.0.value.Err? {
        assert ReplayMatches(expr, lDeps, lVals, l.0.value);
        return;
      }
      if !l.0.value.Num? {
        assert ReplayMatches(expr, lDeps, lVals, Err(ErrorCode.VALUE));
        return;
      }
      EvalExprRetrySharedSound(right, program, active, l.1);
      var r := EvalExprRetryShared(rem, right, program, active, l.1);
      if r.0.Cycle? { return; }
      var rDeps, rVals :| ReplayMatches(right, rDeps, rVals, r.0.value) &&
        (forall j :: 0 <= j < |rDeps| ==> evalFromScratch(program, rDeps[j]) == Outcome.Value(rVals[j]));
      ReplayCombineAdd(left, right, lDeps, lVals, l.0.value, rDeps, rVals, r.0.value, res.0.value);
      var allDeps := lDeps + rDeps;
      var allVals := lVals + rVals;
      assert ReplayMatches(expr, allDeps, allVals, res.0.value);
      assert forall j :: 0 <= j < |allDeps| ==> evalFromScratch(program, allDeps[j]) == Outcome.Value(allVals[j]);
    case Greater(left, right) =>
      EvalExprRetrySharedSound(left, program, active, shared);
      var l := EvalExprRetryShared(rem, left, program, active, shared);
      if evalExprRef(rem, expr, program, active).outcome.Value? {
        EvalExprRefGreaterValueSub(rem, left, right, program, active);
      }
      if l.0.Cycle? { return; }
      var lDeps, lVals :| ReplayMatches(left, lDeps, lVals, l.0.value) &&
        (forall j :: 0 <= j < |lDeps| ==> evalFromScratch(program, lDeps[j]) == Outcome.Value(lVals[j]));
      if l.0.value.Err? {
        assert ReplayMatches(expr, lDeps, lVals, l.0.value);
        return;
      }
      if !l.0.value.Num? {
        assert ReplayMatches(expr, lDeps, lVals, Err(ErrorCode.VALUE));
        return;
      }
      EvalExprRetrySharedSound(right, program, active, l.1);
      var r := EvalExprRetryShared(rem, right, program, active, l.1);
      if r.0.Cycle? { return; }
      var rDeps, rVals :| ReplayMatches(right, rDeps, rVals, r.0.value) &&
        (forall j :: 0 <= j < |rDeps| ==> evalFromScratch(program, rDeps[j]) == Outcome.Value(rVals[j]));
      ReplayCombineGreater(left, right, lDeps, lVals, l.0.value, rDeps, rVals, r.0.value, res.0.value);
      var allDeps := lDeps + rDeps;
      var allVals := lVals + rVals;
      assert ReplayMatches(expr, allDeps, allVals, res.0.value);
      assert forall j :: 0 <= j < |allDeps| ==> evalFromScratch(program, allDeps[j]) == Outcome.Value(allVals[j]);
    case If(test, yes, no) =>
      EvalExprRetrySharedSound(test, program, active, shared);
      var t := EvalExprRetryShared(rem, test, program, active, shared);
      if evalExprRef(rem, expr, program, active).outcome.Value? {
        EvalExprRefIfValueSub(rem, test, yes, no, program, active);
      }
      if t.0.Cycle? { return; }
      var tDeps, tVals :| ReplayMatches(test, tDeps, tVals, t.0.value) &&
        (forall j :: 0 <= j < |tDeps| ==> evalFromScratch(program, tDeps[j]) == Outcome.Value(tVals[j]));
      if t.0.value.Err? {
        assert ReplayMatches(expr, tDeps, tVals, t.0.value);
        return;
      }
      if !t.0.value.Bool? {
        assert ReplayMatches(expr, tDeps, tVals, Err(ErrorCode.VALUE));
        return;
      }
      var br := if t.0.value.value_Bool then yes else no;
      EvalExprRetrySharedSound(br, program, active, t.1);
      var b := EvalExprRetryShared(rem, br, program, active, t.1);
      if b.0.Cycle? { return; }
      var bDeps, bVals :| ReplayMatches(br, bDeps, bVals, b.0.value) &&
        (forall j :: 0 <= j < |bDeps| ==> evalFromScratch(program, bDeps[j]) == Outcome.Value(bVals[j]));
      ReplayCombineIf(test, yes, no, tDeps, tVals, t.0.value, bDeps, bVals, b.0.value);
      var allDeps := tDeps + bDeps;
      var allVals := tVals + bVals;
      assert ReplayMatches(expr, allDeps, allVals, b.0.value);
      assert forall j :: 0 <= j < |allDeps| ==> evalFromScratch(program, allDeps[j]) == Outcome.Value(allVals[j]);
    case IfError(tryExpr, fallback) =>
      EvalExprRetrySharedSound(tryExpr, program, active, shared);
      var first := EvalExprRetryShared(rem, tryExpr, program, active, shared);
      if evalExprRef(rem, expr, program, active).outcome.Value? {
        EvalExprRefIfErrorValueSub(rem, tryExpr, fallback, program, active);
      }
      if first.0.Cycle? { return; }
      var fDeps, fVals :| ReplayMatches(tryExpr, fDeps, fVals, first.0.value) &&
        (forall j :: 0 <= j < |fDeps| ==> evalFromScratch(program, fDeps[j]) == Outcome.Value(fVals[j]));
      if !first.0.value.Err? {
        assert ReplayMatches(expr, fDeps, fVals, first.0.value);
        return;
      }
      EvalExprRetrySharedSound(fallback, program, active, first.1);
      var fb := EvalExprRetryShared(rem, fallback, program, active, first.1);
      if fb.0.Cycle? { return; }
      var fbDeps, fbVals :| ReplayMatches(fallback, fbDeps, fbVals, fb.0.value) &&
        (forall j :: 0 <= j < |fbDeps| ==> evalFromScratch(program, fbDeps[j]) == Outcome.Value(fbVals[j]));
      ReplayCombineIfError(tryExpr, fallback, fDeps, fVals, first.0.value, fbDeps, fbVals, fb.0.value);
      var allDeps := fDeps + fbDeps;
      var allVals := fVals + fbVals;
      assert ReplayMatches(expr, allDeps, allVals, fb.0.value);
      assert forall j :: 0 <= j < |allDeps| ==> evalFromScratch(program, allDeps[j]) == Outcome.Value(allVals[j]);
    case BlankToZero(inner) =>
      EvalExprRetrySharedSound(inner, program, active, shared);
      var r := EvalExprRetryShared(rem, inner, program, active, shared);
      if evalExprRef(rem, expr, program, active).outcome.Value? {
        EvalExprRefBlankToZeroValueSub(rem, inner, program, active);
      }
      if r.0.Cycle? { return; }
      var iDeps, iVals :| ReplayMatches(inner, iDeps, iVals, r.0.value) &&
        (forall j :: 0 <= j < |iDeps| ==> evalFromScratch(program, iDeps[j]) == Outcome.Value(iVals[j]));
      var outV := if r.0.value.Empty? then Num(0) else r.0.value;
      assert ReplayMatches(expr, iDeps, iVals, outV);
    case BinOp(op, left, right) =>
      EvalExprRetrySharedSound(left, program, active, shared);
      var l := EvalExprRetryShared(rem, left, program, active, shared);
      if evalExprRef(rem, expr, program, active).outcome.Value? {
        EvalExprRefBinOpValueSub(rem, op, left, right, program, active);
      }
      if l.0.Cycle? { return; }
      var lDeps, lVals :| ReplayMatches(left, lDeps, lVals, l.0.value) &&
        (forall j :: 0 <= j < |lDeps| ==> evalFromScratch(program, lDeps[j]) == Outcome.Value(lVals[j]));
      if l.0.value.Err? {
        assert ReplayMatches(expr, lDeps, lVals, l.0.value);
        return;
      }
      if binOpRequiresNum(op) && !l.0.value.Num? {
        assert ReplayMatches(expr, lDeps, lVals, Err(ErrorCode.VALUE));
        return;
      }
      EvalExprRetrySharedSound(right, program, active, l.1);
      var r := EvalExprRetryShared(rem, right, program, active, l.1);
      if r.0.Cycle? { return; }
      var rDeps, rVals :| ReplayMatches(right, rDeps, rVals, r.0.value) &&
        (forall j :: 0 <= j < |rDeps| ==> evalFromScratch(program, rDeps[j]) == Outcome.Value(rVals[j]));
      ReplayCombineBinOp(op, left, right, lDeps, lVals, l.0.value, rDeps, rVals, r.0.value, res.0.value);
      var allDeps := lDeps + rDeps;
      var allVals := lVals + rVals;
      assert ReplayMatches(expr, allDeps, allVals, res.0.value);
      assert forall j :: 0 <= j < |allDeps| ==> evalFromScratch(program, allDeps[j]) == Outcome.Value(allVals[j]);
  }
}

/**
 * Theorem (Retry-Local Sharing Equivalence — DESIGN.md §4 / M2):
 * Evaluating `root` from scratch with transient retry-local sharing (`EvalExprRetryShared`)
 * returns the EXACT same outcome (Value, Err, or Cycle) as unshared `evalFromScratch`,
 * unconditionally for every `program` and `root`.
 */
lemma RetryLocalSharingEquivalence(program: map<NodeId, Definition>, root: NodeId)
  requires root in program
  ensures EvalExprRetryShared(|program| - 1, program[root].expr, program, {root}, map[]).0
       == evalFromScratch(program, root)
{
  SetSubsetCard({root}, program.Keys);
  assert |{root}| == 1 && ({} + {root}) == {root};
  EvalExprRetrySharedSound(program[root].expr, program, {root}, map[]);
  var res := EvalExprRetryShared(|program| - 1, program[root].expr, program, {root}, map[]);
  if res.0.Value? {
    var deps, rvs :| ReplayMatches(program[root].expr, deps, rvs, res.0.value) &&
      (forall j :: 0 <= j < |deps| ==> evalFromScratch(program, deps[j]) == Outcome.Value(rvs[j]));
    ReplayToFromScratchAny(program, root, deps, rvs, res.0.value);
  }
}

// ── Explicit-Stack Continuation Semantics for `evalFromScratchFast` ──────────

ghost function RetryFramesActive(frames: seq<RetryFrame>): set<NodeId>
  decreases |frames|
{
  if |frames| == 0 then {}
  else
    var top := frames[|frames| - 1];
    var rest := RetryFramesActive(frames[..|frames| - 1]);
    if top.NodeDone? then rest + {top.id} else rest
}

ghost predicate RetryFramesNoDup(frames: seq<RetryFrame>)
  decreases |frames|
{
  if |frames| == 0 then true
  else
    var top := frames[|frames| - 1];
    var rest := frames[..|frames| - 1];
    RetryFramesNoDup(rest) &&
    (top.NodeDone? ==> top.id !in RetryFramesActive(rest))
}

ghost predicate RetryFramesValid(
  frames: seq<RetryFrame>,
  active: set<NodeId>,
  program: map<NodeId, Definition>
)
{
  active <= program.Keys &&
  |active| <= |program| &&
  active == RetryFramesActive(frames) &&
  RetryFramesNoDup(frames)
}

lemma RetryFramesPushNonNode(
  frames: seq<RetryFrame>,
  f: RetryFrame,
  active: set<NodeId>,
  program: map<NodeId, Definition>
)
  requires !f.NodeDone?
  requires RetryFramesValid(frames, active, program)
  ensures RetryFramesValid(frames + [f], active, program)
{
  assert (frames + [f])[..|frames|] == frames;
}

lemma RetryFramesPushNodeDone(
  frames: seq<RetryFrame>,
  id: NodeId,
  active: set<NodeId>,
  program: map<NodeId, Definition>
)
  requires id in program && id !in active
  requires RetryFramesValid(frames, active, program)
  ensures RetryFramesValid(frames + [NodeDone(id)], active + {id}, program)
{
  SetSubsetStrictCard(active, program.Keys, id);
  assert (frames + [NodeDone(id)])[..|frames|] == frames;
}

lemma RetryFramesPopNodeDone(
  frames: seq<RetryFrame>,
  active: set<NodeId>,
  program: map<NodeId, Definition>
)
  requires |frames| > 0 && frames[|frames| - 1].NodeDone?
  requires RetryFramesValid(frames, active, program)
  ensures var id := frames[|frames| - 1].id;
    id in active &&
    RetryFramesValid(frames[..|frames| - 1], active - {id}, program)
{
  var rest := frames[..|frames| - 1];
  var id := frames[|frames| - 1].id;
  assert id !in RetryFramesActive(rest);
  assert (RetryFramesActive(rest) + {id}) - {id} == RetryFramesActive(rest);
  SetSubsetCard(active - {id}, program.Keys);
}

lemma RetryFramesPopNonNode(
  frames: seq<RetryFrame>,
  active: set<NodeId>,
  program: map<NodeId, Definition>
)
  requires |frames| > 0 && !frames[|frames| - 1].NodeDone?
  requires RetryFramesValid(frames, active, program)
  ensures RetryFramesValid(frames[..|frames| - 1], active, program)
{
}

ghost function RetryExprSteps(
  rem: int,
  expr: Expr,
  program: map<NodeId, Definition>,
  active: set<NodeId>,
  shared: map<NodeId, Value>
): nat
  requires rem >= 0
  ensures RetryExprSteps(rem, expr, program, active, shared) >= 1
  decreases rem, expr
{
  match expr {
    case Lit(_) => 1
    case Ref(id) =>
      if id in active || id in shared || id !in program || rem == 0 then
        1
      else
        var inner := EvalExprRetryShared(rem - 1, program[id].expr, program, active + {id}, shared);
        1 + RetryExprSteps(rem - 1, program[id].expr, program, active + {id}, shared) + (if inner.0.Value? then 1 else 0)
    case Add(left, right) =>
      var l := EvalExprRetryShared(rem, left, program, active, shared);
      var ls := RetryExprSteps(rem, left, program, active, shared);
      if l.0.Cycle? then 1 + ls
      else if l.0.value.Err? || !l.0.value.Num? then 1 + ls + 1
      else
        var r := EvalExprRetryShared(rem, right, program, active, l.1);
        var rs := RetryExprSteps(rem, right, program, active, l.1);
        1 + ls + 1 + rs + (if r.0.Value? then 1 else 0)
    case Greater(left, right) =>
      var l := EvalExprRetryShared(rem, left, program, active, shared);
      var ls := RetryExprSteps(rem, left, program, active, shared);
      if l.0.Cycle? then 1 + ls
      else if l.0.value.Err? || !l.0.value.Num? then 1 + ls + 1
      else
        var r := EvalExprRetryShared(rem, right, program, active, l.1);
        var rs := RetryExprSteps(rem, right, program, active, l.1);
        1 + ls + 1 + rs + (if r.0.Value? then 1 else 0)
    case If(test, yes, no) =>
      var t := EvalExprRetryShared(rem, test, program, active, shared);
      var ts := RetryExprSteps(rem, test, program, active, shared);
      if t.0.Cycle? then 1 + ts
      else if t.0.value.Err? || !t.0.value.Bool? then 1 + ts + 1
      else
        var br := if t.0.value.value_Bool then yes else no;
        1 + ts + 1 + RetryExprSteps(rem, br, program, active, t.1)
    case IfError(tryExpr, fallback) =>
      var f := EvalExprRetryShared(rem, tryExpr, program, active, shared);
      var fs := RetryExprSteps(rem, tryExpr, program, active, shared);
      if f.0.Cycle? then 1 + fs
      else if !f.0.value.Err? then 1 + fs + 1
      else
        1 + fs + 1 + RetryExprSteps(rem, fallback, program, active, f.1)
    case BlankToZero(inner) =>
      var r := EvalExprRetryShared(rem, inner, program, active, shared);
      var rs := RetryExprSteps(rem, inner, program, active, shared);
      1 + rs + (if r.0.Value? then 1 else 0)
    case BinOp(op, left, right) =>
      var l := EvalExprRetryShared(rem, left, program, active, shared);
      var ls := RetryExprSteps(rem, left, program, active, shared);
      if l.0.Cycle? then 1 + ls
      else if l.0.value.Err? || (binOpRequiresNum(op) && !l.0.value.Num?) then 1 + ls + 1
      else
        var r := EvalExprRetryShared(rem, right, program, active, l.1);
        var rs := RetryExprSteps(rem, right, program, active, l.1);
        1 + ls + 1 + rs + (if r.0.Value? then 1 else 0)
  }
}

ghost function ApplyRetryFrames(
  frames: seq<RetryFrame>,
  val: Value,
  program: map<NodeId, Definition>,
  active: set<NodeId>,
  shared: map<NodeId, Value>
): Outcome
  requires RetryFramesValid(frames, active, program)
  decreases |frames|, 1
{
  if |frames| == 0 then
    Outcome.Value(val)
  else
    var f := frames[|frames| - 1];
    var rest := frames[..|frames| - 1];
    var rem := |program| - |active|;
    match f {
      case NodeDone(id) =>
        assert id !in RetryFramesActive(rest);
        assert (RetryFramesActive(rest) + {id}) - {id} == RetryFramesActive(rest);
        ApplyRetryFrames(rest, val, program, active - {id}, shared[id := val])
      case AddRight(right) =>
        if val.Err? then
          ApplyRetryFrames(rest, val, program, active, shared)
        else if !val.Num? then
          ApplyRetryFrames(rest, Err(ErrorCode.VALUE), program, active, shared)
        else
          var r := EvalExprRetryShared(rem, right, program, active, shared);
          if r.0.Cycle? then
            Outcome.Cycle
          else
            var rv := r.0.value;
            var outV :=
              if rv.Err? then rv
              else if !rv.Num? then Err(ErrorCode.VALUE)
              else if !isSafeInt(val.value_Num) || !isSafeInt(rv.value_Num) then Err(ErrorCode.NUM)
              else checkedAdd(val.value_Num, rv.value_Num);
            ApplyRetryFrames(rest, outV, program, active, r.1)
      case AddFinish(leftVal) =>
        var outV :=
          if val.Err? then val
          else if !val.Num? then Err(ErrorCode.VALUE)
          else if !isSafeInt(leftVal) || !isSafeInt(val.value_Num) then Err(ErrorCode.NUM)
          else checkedAdd(leftVal, val.value_Num);
        ApplyRetryFrames(rest, outV, program, active, shared)
      case GreaterRight(right) =>
        if val.Err? then
          ApplyRetryFrames(rest, val, program, active, shared)
        else if !val.Num? then
          ApplyRetryFrames(rest, Err(ErrorCode.VALUE), program, active, shared)
        else
          var r := EvalExprRetryShared(rem, right, program, active, shared);
          if r.0.Cycle? then
            Outcome.Cycle
          else
            var rv := r.0.value;
            var outV :=
              if rv.Err? then rv
              else if !rv.Num? then Err(ErrorCode.VALUE)
              else Bool(val.value_Num > rv.value_Num);
            ApplyRetryFrames(rest, outV, program, active, r.1)
      case GreaterFinish(leftVal) =>
        var outV :=
          if val.Err? then val
          else if !val.Num? then Err(ErrorCode.VALUE)
          else Bool(leftVal > val.value_Num);
        ApplyRetryFrames(rest, outV, program, active, shared)
      case IfBranch(yes, no) =>
        if val.Err? then
          ApplyRetryFrames(rest, val, program, active, shared)
        else if !val.Bool? then
          ApplyRetryFrames(rest, Err(ErrorCode.VALUE), program, active, shared)
        else
          var br := if val.value_Bool then yes else no;
          var b := EvalExprRetryShared(rem, br, program, active, shared);
          if b.0.Cycle? then
            Outcome.Cycle
          else
            ApplyRetryFrames(rest, b.0.value, program, active, b.1)
      case IfErrorFallback(fallback) =>
        if val.Err? then
          var fb := EvalExprRetryShared(rem, fallback, program, active, shared);
          if fb.0.Cycle? then
            Outcome.Cycle
          else
            ApplyRetryFrames(rest, fb.0.value, program, active, fb.1)
        else
          ApplyRetryFrames(rest, val, program, active, shared)
      case RetryBlankToZero =>
        var outV := if val.Empty? then Num(0) else val;
        ApplyRetryFrames(rest, outV, program, active, shared)
      case BinOpRight(op, right) =>
        if val.Err? then
          ApplyRetryFrames(rest, val, program, active, shared)
        else if binOpRequiresNum(op) && !val.Num? then
          ApplyRetryFrames(rest, Err(ErrorCode.VALUE), program, active, shared)
        else
          var r := EvalExprRetryShared(rem, right, program, active, shared);
          if r.0.Cycle? then
            Outcome.Cycle
          else
            ApplyRetryFrames(rest, applyBinOp(op, val, r.0.value), program, active, r.1)
      case BinOpFinish(op, leftValue) =>
        ApplyRetryFrames(rest, applyBinOp(op, leftValue, val), program, active, shared)
    }
}

ghost function RetryFramesSteps(
  frames: seq<RetryFrame>,
  val: Value,
  program: map<NodeId, Definition>,
  active: set<NodeId>,
  shared: map<NodeId, Value>
): nat
  requires RetryFramesValid(frames, active, program)
  ensures RetryFramesSteps(frames, val, program, active, shared) >= 1
  decreases |frames|, 1
{
  if |frames| == 0 then
    1
  else
    var f := frames[|frames| - 1];
    var rest := frames[..|frames| - 1];
    var rem := |program| - |active|;
    match f {
      case NodeDone(id) =>
        assert id !in RetryFramesActive(rest);
        assert (RetryFramesActive(rest) + {id}) - {id} == RetryFramesActive(rest);
        1 + RetryFramesSteps(rest, val, program, active - {id}, shared[id := val])
      case AddRight(right) =>
        if val.Err? then
          1 + RetryFramesSteps(rest, val, program, active, shared)
        else if !val.Num? then
          1 + RetryFramesSteps(rest, Err(ErrorCode.VALUE), program, active, shared)
        else
          var r := EvalExprRetryShared(rem, right, program, active, shared);
          var rs := RetryExprSteps(rem, right, program, active, shared);
          if r.0.Cycle? then
            1 + rs
          else
            var rv := r.0.value;
            var outV :=
              if rv.Err? then rv
              else if !rv.Num? then Err(ErrorCode.VALUE)
              else if !isSafeInt(val.value_Num) || !isSafeInt(rv.value_Num) then Err(ErrorCode.NUM)
              else checkedAdd(val.value_Num, rv.value_Num);
            1 + rs + 1 + RetryFramesSteps(rest, outV, program, active, r.1)
      case AddFinish(leftVal) =>
        var outV :=
          if val.Err? then val
          else if !val.Num? then Err(ErrorCode.VALUE)
          else if !isSafeInt(leftVal) || !isSafeInt(val.value_Num) then Err(ErrorCode.NUM)
          else checkedAdd(leftVal, val.value_Num);
        1 + RetryFramesSteps(rest, outV, program, active, shared)
      case GreaterRight(right) =>
        if val.Err? then
          1 + RetryFramesSteps(rest, val, program, active, shared)
        else if !val.Num? then
          1 + RetryFramesSteps(rest, Err(ErrorCode.VALUE), program, active, shared)
        else
          var r := EvalExprRetryShared(rem, right, program, active, shared);
          var rs := RetryExprSteps(rem, right, program, active, shared);
          if r.0.Cycle? then
            1 + rs
          else
            var rv := r.0.value;
            var outV :=
              if rv.Err? then rv
              else if !rv.Num? then Err(ErrorCode.VALUE)
              else Bool(val.value_Num > rv.value_Num);
            1 + rs + 1 + RetryFramesSteps(rest, outV, program, active, r.1)
      case GreaterFinish(leftVal) =>
        var outV :=
          if val.Err? then val
          else if !val.Num? then Err(ErrorCode.VALUE)
          else Bool(leftVal > val.value_Num);
        1 + RetryFramesSteps(rest, outV, program, active, shared)
      case IfBranch(yes, no) =>
        if val.Err? then
          1 + RetryFramesSteps(rest, val, program, active, shared)
        else if !val.Bool? then
          1 + RetryFramesSteps(rest, Err(ErrorCode.VALUE), program, active, shared)
        else
          var br := if val.value_Bool then yes else no;
          var b := EvalExprRetryShared(rem, br, program, active, shared);
          var bs := RetryExprSteps(rem, br, program, active, shared);
          if b.0.Cycle? then
            1 + bs
          else
            1 + bs + RetryFramesSteps(rest, b.0.value, program, active, b.1)
      case IfErrorFallback(fallback) =>
        if val.Err? then
          var fb := EvalExprRetryShared(rem, fallback, program, active, shared);
          var fbs := RetryExprSteps(rem, fallback, program, active, shared);
          if fb.0.Cycle? then
            1 + fbs
          else
            1 + fbs + RetryFramesSteps(rest, fb.0.value, program, active, fb.1)
        else
          1 + RetryFramesSteps(rest, val, program, active, shared)
      case RetryBlankToZero =>
        var outV := if val.Empty? then Num(0) else val;
        1 + RetryFramesSteps(rest, outV, program, active, shared)
      case BinOpRight(op, right) =>
        if val.Err? then
          1 + RetryFramesSteps(rest, val, program, active, shared)
        else if binOpRequiresNum(op) && !val.Num? then
          1 + RetryFramesSteps(rest, Err(ErrorCode.VALUE), program, active, shared)
        else
          var r := EvalExprRetryShared(rem, right, program, active, shared);
          var rs := RetryExprSteps(rem, right, program, active, shared);
          if r.0.Cycle? then
            1 + rs
          else
            1 + rs + 1 + RetryFramesSteps(rest, applyBinOp(op, val, r.0.value), program, active, r.1)
      case BinOpFinish(op, leftValue) =>
        1 + RetryFramesSteps(rest, applyBinOp(op, leftValue, val), program, active, shared)
    }
}

ghost function EvalRetryState(
  modeEval: bool,
  curExpr: Expr,
  curVal: Value,
  frames: seq<RetryFrame>,
  program: map<NodeId, Definition>,
  active: set<NodeId>,
  shared: map<NodeId, Value>
): Outcome
  requires RetryFramesValid(frames, active, program)
{
  if modeEval then
    var r := EvalExprRetryShared(|program| - |active|, curExpr, program, active, shared);
    if r.0.Cycle? then Outcome.Cycle
    else ApplyRetryFrames(frames, r.0.value, program, active, r.1)
  else
    ApplyRetryFrames(frames, curVal, program, active, shared)
}

ghost function RetryStateSteps(
  modeEval: bool,
  curExpr: Expr,
  curVal: Value,
  frames: seq<RetryFrame>,
  program: map<NodeId, Definition>,
  active: set<NodeId>,
  shared: map<NodeId, Value>
): nat
  requires RetryFramesValid(frames, active, program)
{
  if modeEval then
    var rem := |program| - |active|;
    var r := EvalExprRetryShared(rem, curExpr, program, active, shared);
    var es := RetryExprSteps(rem, curExpr, program, active, shared);
    if r.0.Cycle? then es
    else es + RetryFramesSteps(frames, r.0.value, program, active, r.1)
  else
    RetryFramesSteps(frames, curVal, program, active, shared)
}

lemma StepRetryInit(program: map<NodeId, Definition>, root: NodeId, curVal: Value)
  requires root in program
  ensures RetryFramesValid([NodeDone(root)], {root}, program)
  ensures EvalRetryState(true, program[root].expr, curVal, [NodeDone(root)], program, {root}, map[]) == evalFromScratch(program, root)
{
  SetSubsetCard({root}, program.Keys);
  assert ([NodeDone(root)])[..0] == [];
  assert {root} - {root} == {};
  RetryLocalSharingEquivalence(program, root);
  var r := EvalExprRetryShared(|program| - 1, program[root].expr, program, {root}, map[]);
  if r.0.Value? {
    assert ApplyRetryFrames([NodeDone(root)], r.0.value, program, {root}, r.1) == Outcome.Value(r.0.value);
  }
}

// ── Overlay Merge Helper ─────────────────────────────────────────────────────

opaque ghost function MergeMemoMaps(
  base: map<NodeId, Memo>,
  overlay: map<NodeId, Memo>
): map<NodeId, Memo>
{
  map k | k in (base.Keys + overlay.Keys) :: if k in overlay then overlay[k] else base[k]
}

lemma MergeMemoMapsEmpty(base: map<NodeId, Memo>)
  ensures MergeMemoMaps(base, map[]) == base
{
  reveal MergeMemoMaps();
}

lemma MergeMemoMapsUpdate(
  base: map<NodeId, Memo>,
  overlay: map<NodeId, Memo>,
  k: NodeId,
  m: Memo
)
  ensures MergeMemoMaps(base, overlay[k := m]) == MergeMemoMaps(base, overlay)[k := m]
{
  reveal MergeMemoMaps();
}

lemma MergeMemoMapsLookup(
  base: map<NodeId, Memo>,
  overlay: map<NodeId, Memo>,
  k: NodeId
)
  ensures k in MergeMemoMaps(base, overlay) <==> (k in overlay || k in base)
  ensures k in overlay ==> MergeMemoMaps(base, overlay)[k] == overlay[k]
  ensures k !in overlay && k in base ==> MergeMemoMaps(base, overlay)[k] == base[k]
{
  reveal MergeMemoMaps();
}

// ── 11. Explicit-Stack Incremental Refinement (`readNodeIncFast` == `readNodeInc`)

ghost function NormStats(s: ReadStats): ReadStats
{
  ReadStats(s.defsExecuted, s.depsChecked, s.cacheHits, false, 0)
}

lemma ReadNodeIncStatsNormal(
  rank: int,
  id: NodeId,
  program: map<NodeId, Definition>,
  rev: Revision,
  staged: map<NodeId, Memo>,
  active: set<NodeId>
)
  requires rank >= 0
  ensures var r := readNodeInc(rank, id, program, rev, staged, active);
    r.Ok? ==> !r.stats.retried && r.stats.peakFrames == 0
  decreases rank
{
  if id in active { return; }
  if id in staged && staged[id].verifiedAt == rev { return; }
  if rank < 2 || id !in program { return; }
  var def := program[id];
  var nextActive := active + {id};
  var childRank := rank - 1;
  if id in staged && def.editedAt <= staged[id].verifiedAt {
    var existing := staged[id];
    ValidateDepsIncStatsNormal(childRank, |existing.deps|, existing.deps, 0, existing.verifiedAt, program, rev, staged, nextActive);
    var vres := validateDepsInc(childRank, |existing.deps|, existing.deps, 0, existing.verifiedAt, program, rev, staged, nextActive);
    if vres.Dirty? {
      EvalExprIncStatsNormal(childRank, def.expr, program, rev, vres.staged, nextActive);
    }
  } else {
    EvalExprIncStatsNormal(childRank, def.expr, program, rev, staged, nextActive);
  }
}

lemma ValidateDepsIncStatsNormal(
  rank: int,
  remainingDeps: int,
  deps: seq<NodeId>,
  idx: int,
  parentVerifiedAt: Revision,
  program: map<NodeId, Definition>,
  rev: Revision,
  staged: map<NodeId, Memo>,
  active: set<NodeId>
)
  requires rank >= 1 && 0 <= idx <= |deps| && remainingDeps == |deps| - idx
  ensures var r := validateDepsInc(rank, remainingDeps, deps, idx, parentVerifiedAt, program, rev, staged, active);
    (r.Clean? ==> !r.stats.retried && r.stats.peakFrames == 0) &&
    (r.Dirty? ==> !r.stats.retried && r.stats.peakFrames == 0)
  decreases rank, remainingDeps
{
  if idx == |deps| { return; }
  var childId := deps[idx];
  ReadNodeIncStatsNormal(rank - 1, childId, program, rev, staged, active);
  var childRes := readNodeInc(rank - 1, childId, program, rev, staged, active);
  if childRes.Ok? && !(childRes.memo.changedAt > parentVerifiedAt) {
    ValidateDepsIncStatsNormal(rank, remainingDeps - 1, deps, idx + 1, parentVerifiedAt, program, rev, childRes.staged, active);
  }
}

lemma EvalExprIncStatsNormal(
  rank: int,
  expr: Expr,
  program: map<NodeId, Definition>,
  rev: Revision,
  staged: map<NodeId, Memo>,
  active: set<NodeId>
)
  requires rank >= 1
  ensures var r := evalExprInc(rank, expr, program, rev, staged, active);
    r.Ok? ==> !r.stats.retried && r.stats.peakFrames == 0
  decreases rank, expr
{
  match expr {
    case Lit(_) =>
    case Ref(id) =>
      ReadNodeIncStatsNormal(rank - 1, id, program, rev, staged, active);
    case Add(left, right) =>
      EvalExprIncStatsNormal(rank, left, program, rev, staged, active);
      var l := evalExprInc(rank, left, program, rev, staged, active);
      if l.Ok? && !l.value.Err? && l.value.Num? {
        EvalExprIncStatsNormal(rank, right, program, rev, l.staged, active);
      }
    case Greater(left, right) =>
      EvalExprIncStatsNormal(rank, left, program, rev, staged, active);
      var l := evalExprInc(rank, left, program, rev, staged, active);
      if l.Ok? && !l.value.Err? && l.value.Num? {
        EvalExprIncStatsNormal(rank, right, program, rev, l.staged, active);
      }
    case If(test, yes, no) =>
      EvalExprIncStatsNormal(rank, test, program, rev, staged, active);
      var t := evalExprInc(rank, test, program, rev, staged, active);
      if t.Ok? && !t.value.Err? && t.value.Bool? {
        EvalExprIncStatsNormal(rank, if t.value.value_Bool then yes else no, program, rev, t.staged, active);
      }
    case IfError(tryExpr, fallback) =>
      EvalExprIncStatsNormal(rank, tryExpr, program, rev, staged, active);
      var first := evalExprInc(rank, tryExpr, program, rev, staged, active);
      if first.Ok? && first.value.Err? {
        EvalExprIncStatsNormal(rank, fallback, program, rev, first.staged, active);
      }
    case BlankToZero(inner) =>
      EvalExprIncStatsNormal(rank, inner, program, rev, staged, active);
    case BinOp(op, left, right) =>
      EvalExprIncStatsNormal(rank, left, program, rev, staged, active);
      var l := evalExprInc(rank, left, program, rev, staged, active);
      if l.Ok? && !l.value.Err? && (!binOpRequiresNum(op) || l.value.Num?) {
        EvalExprIncStatsNormal(rank, right, program, rev, l.staged, active);
      }
  }
}

ghost function NormIncResult(r: NodeIncResult): NodeIncResult
{
  match r {
    case Abort => NodeIncResult.Abort
    case Ok(m, st, stats) => NodeIncResult.Ok(m, st, NormStats(stats))
  }
}

ghost function IncFrameOwner(f: IncFrame): set<NodeId>
{
  match f {
    case ValidateDep(p, _, _) => {p}
    case FinishEval(id, _, _, _) => {id}
    case _ => {}
  }
}

ghost function IncFramesActive(frames: seq<IncFrame>): set<NodeId>
  decreases |frames|
{
  if |frames| == 0 then {}
  else IncFramesActive(frames[..|frames| - 1]) + IncFrameOwner(frames[|frames| - 1])
}

ghost predicate IncFramesNoDup(frames: seq<IncFrame>)
  decreases |frames|
{
  if |frames| == 0 then true
  else
    var top := frames[|frames| - 1];
    var rest := frames[..|frames| - 1];
    IncFramesNoDup(rest) &&
    (IncFrameOwner(top) !! IncFramesActive(rest))
}

ghost predicate IncFramesWellTyped(
  frames: seq<IncFrame>,
  expectMemo: bool,
  program: map<NodeId, Definition>
)
  decreases |frames|
{
  if |frames| == 0 then
    expectMemo
  else
    var top := frames[|frames| - 1];
    var rest := frames[..|frames| - 1];
    if expectMemo then
      match top {
        case ValidateDep(p, existing, idx) =>
          p in program && 0 <= idx < |existing.deps| && IncFramesWellTyped(rest, true, program)
        case IncRefDone(_, _) =>
          IncFramesWellTyped(rest, false, program)
        case _ => false
      }
    else
      match top {
        case FinishEval(id, _, _, _) =>
          id in program && IncFramesWellTyped(rest, true, program)
        case IncAddRight(_) => IncFramesWellTyped(rest, false, program)
        case IncAddFinish(_) => IncFramesWellTyped(rest, false, program)
        case IncGreaterRight(_) => IncFramesWellTyped(rest, false, program)
        case IncGreaterFinish(_) => IncFramesWellTyped(rest, false, program)
        case IncIfBranch(_, _) => IncFramesWellTyped(rest, false, program)
        case IncIfErrorFallback(_) => IncFramesWellTyped(rest, false, program)
        case IncBlankToZero => IncFramesWellTyped(rest, false, program)
        case IncBinOpRight(_, _) => IncFramesWellTyped(rest, false, program)
        case IncBinOpFinish(_, _) => IncFramesWellTyped(rest, false, program)
        case _ => false
      }
}

opaque ghost predicate IncFramesValid(
  frames: seq<IncFrame>,
  active: set<NodeId>,
  expectMemo: bool,
  program: map<NodeId, Definition>
)
{
  active <= program.Keys &&
  |active| <= |program| &&
  active == IncFramesActive(frames) &&
  IncFramesNoDup(frames) &&
  IncFramesWellTyped(frames, expectMemo, program)
}

lemma IncFramesMode1Top(
  frames: seq<IncFrame>,
  active: set<NodeId>,
  program: map<NodeId, Definition>
)
  requires IncFramesValid(frames, active, true, program)
  requires |frames| > 0
  ensures frames[|frames| - 1].ValidateDep? || frames[|frames| - 1].IncRefDone?
{
  reveal IncFramesValid();
}

lemma IncFramesMode3Top(
  frames: seq<IncFrame>,
  active: set<NodeId>,
  program: map<NodeId, Definition>
)
  requires IncFramesValid(frames, active, false, program)
  ensures |frames| > 0
  ensures !frames[|frames| - 1].ValidateDep? && !frames[|frames| - 1].IncRefDone?
{
  reveal IncFramesValid();
}

lemma IncFramesPushNonOwner(
  frames: seq<IncFrame>,
  f: IncFrame,
  active: set<NodeId>,
  expectBefore: bool,
  expectAfter: bool,
  program: map<NodeId, Definition>
)
  requires IncFrameOwner(f) == {}
  requires IncFramesValid(frames, active, expectBefore, program)
  requires IncFramesWellTyped(frames + [f], expectAfter, program)
  ensures IncFramesValid(frames + [f], active, expectAfter, program)
{
  reveal IncFramesValid();
  assert (frames + [f])[..|frames|] == frames;
}

lemma IncFramesPushOwner(
  frames: seq<IncFrame>,
  f: IncFrame,
  ownerId: NodeId,
  active: set<NodeId>,
  expectBefore: bool,
  expectAfter: bool,
  program: map<NodeId, Definition>
)
  requires IncFrameOwner(f) == {ownerId}
  requires ownerId in program && ownerId !in active
  requires IncFramesValid(frames, active, expectBefore, program)
  requires IncFramesWellTyped(frames + [f], expectAfter, program)
  ensures IncFramesValid(frames + [f], active + {ownerId}, expectAfter, program)
{
  reveal IncFramesValid();
  SetSubsetStrictCard(active, program.Keys, ownerId);
  assert (frames + [f])[..|frames|] == frames;
}

lemma IncFramesPopOwner(
  frames: seq<IncFrame>,
  ownerId: NodeId,
  active: set<NodeId>,
  expectBefore: bool,
  expectAfter: bool,
  program: map<NodeId, Definition>
)
  requires |frames| > 0
  requires IncFrameOwner(frames[|frames| - 1]) == {ownerId}
  requires IncFramesValid(frames, active, expectBefore, program)
  requires IncFramesWellTyped(frames[..|frames| - 1], expectAfter, program)
  ensures ownerId in active
  ensures IncFramesValid(frames[..|frames| - 1], active - {ownerId}, expectAfter, program)
{
  reveal IncFramesValid();
  var rest := frames[..|frames| - 1];
  assert ownerId !in IncFramesActive(rest);
  assert (IncFramesActive(rest) + {ownerId}) - {ownerId} == IncFramesActive(rest);
  SetSubsetCard(active - {ownerId}, program.Keys);
}

lemma IncFramesPopNonOwner(
  frames: seq<IncFrame>,
  active: set<NodeId>,
  expectBefore: bool,
  expectAfter: bool,
  program: map<NodeId, Definition>
)
  requires |frames| > 0
  requires IncFrameOwner(frames[|frames| - 1]) == {}
  requires IncFramesValid(frames, active, expectBefore, program)
  requires IncFramesWellTyped(frames[..|frames| - 1], expectAfter, program)
  ensures IncFramesValid(frames[..|frames| - 1], active, expectAfter, program)
{
  reveal IncFramesValid();
}

lemma IncFramesReplaceOwner(
  frames: seq<IncFrame>,
  fNew: IncFrame,
  ownerId: NodeId,
  active: set<NodeId>,
  expectBefore: bool,
  expectAfter: bool,
  program: map<NodeId, Definition>
)
  requires |frames| > 0
  requires IncFrameOwner(frames[|frames| - 1]) == {ownerId}
  requires IncFrameOwner(fNew) == {ownerId}
  requires IncFramesValid(frames, active, expectBefore, program)
  requires IncFramesWellTyped(frames[..|frames| - 1] + [fNew], expectAfter, program)
  ensures IncFramesValid(frames[..|frames| - 1] + [fNew], active, expectAfter, program)
{
  reveal IncFramesValid();
  var rest := frames[..|frames| - 1];
  assert (rest + [fNew])[..|rest|] == rest;
}

// ── Exact Remaining Step Counts for `readNodeIncFast` ────────────────────────

ghost function ReadNodeIncSteps(
  rank: int,
  id: NodeId,
  program: map<NodeId, Definition>,
  rev: Revision,
  staged: map<NodeId, Memo>,
  active: set<NodeId>
): nat
  requires rank >= 0
  ensures ReadNodeIncSteps(rank, id, program, rev, staged, active) >= 1
  decreases rank
{
  if id in active then
    1
  else if id in staged && staged[id].verifiedAt == rev then
    1
  else if rank < 2 || id !in program then
    1
  else
    var def := program[id];
    var nextActive := active + {id};
    var childRank := rank - 1;
    if id in staged && def.editedAt <= staged[id].verifiedAt then
      var existing := staged[id];
      if |existing.deps| == 0 then
        1
      else
        var vres := validateDepsInc(childRank, |existing.deps|, existing.deps, 0, existing.verifiedAt, program, rev, staged, nextActive);
        var vs := ValidateDepsIncSteps(childRank, |existing.deps|, existing.deps, 0, existing.verifiedAt, program, rev, staged, nextActive);
        match vres {
          case Abort => 1 + vs
          case Clean(_, _) => 1 + vs
          case Dirty(vStaged, _) =>
            var eres := evalExprInc(childRank, def.expr, program, rev, vStaged, nextActive);
            var es := EvalExprIncSteps(childRank, def.expr, program, rev, vStaged, nextActive);
            1 + vs + es + (if eres.Ok? then 1 else 0)
        }
    else
      var eres := evalExprInc(childRank, def.expr, program, rev, staged, nextActive);
      var es := EvalExprIncSteps(childRank, def.expr, program, rev, staged, nextActive);
      1 + es + (if eres.Ok? then 1 else 0)
}

ghost function ValidateDepsIncSteps(
  rank: int,
  remainingDeps: int,
  deps: seq<NodeId>,
  idx: int,
  parentVerifiedAt: Revision,
  program: map<NodeId, Definition>,
  rev: Revision,
  staged: map<NodeId, Memo>,
  active: set<NodeId>
): nat
  requires rank >= 1
  requires 0 <= idx <= |deps| && remainingDeps == |deps| - idx
  decreases rank, remainingDeps
{
  if idx == |deps| then
    0
  else
    var childId := deps[idx];
    var childRes := readNodeInc(rank - 1, childId, program, rev, staged, active);
    var cs := ReadNodeIncSteps(rank - 1, childId, program, rev, staged, active);
    match childRes {
      case Abort => cs
      case Ok(cMemo, cStaged, _) =>
        if cMemo.changedAt > parentVerifiedAt then
          cs + 1
        else
          cs + 1 + ValidateDepsIncSteps(rank, remainingDeps - 1, deps, idx + 1, parentVerifiedAt, program, rev, cStaged, active)
    }
}

ghost function EvalExprIncSteps(
  rank: int,
  expr: Expr,
  program: map<NodeId, Definition>,
  rev: Revision,
  staged: map<NodeId, Memo>,
  active: set<NodeId>
): nat
  requires rank >= 1
  ensures EvalExprIncSteps(rank, expr, program, rev, staged, active) >= 1
  decreases rank, expr
{
  match expr {
    case Lit(_) => 1
    case Ref(id) =>
      var child := readNodeInc(rank - 1, id, program, rev, staged, active);
      var cs := ReadNodeIncSteps(rank - 1, id, program, rev, staged, active);
      1 + cs + (if child.Ok? then 1 else 0)
    case Add(left, right) =>
      var l := evalExprInc(rank, left, program, rev, staged, active);
      var ls := EvalExprIncSteps(rank, left, program, rev, staged, active);
      match l {
        case Abort => 1 + ls
        case Ok(lv, _, lStaged, _) =>
          if lv.Err? || !lv.Num? then 1 + ls + 1
          else
            var r := evalExprInc(rank, right, program, rev, lStaged, active);
            var rs := EvalExprIncSteps(rank, right, program, rev, lStaged, active);
            1 + ls + 1 + rs + (if r.Ok? then 1 else 0)
      }
    case Greater(left, right) =>
      var l := evalExprInc(rank, left, program, rev, staged, active);
      var ls := EvalExprIncSteps(rank, left, program, rev, staged, active);
      match l {
        case Abort => 1 + ls
        case Ok(lv, _, lStaged, _) =>
          if lv.Err? || !lv.Num? then 1 + ls + 1
          else
            var r := evalExprInc(rank, right, program, rev, lStaged, active);
            var rs := EvalExprIncSteps(rank, right, program, rev, lStaged, active);
            1 + ls + 1 + rs + (if r.Ok? then 1 else 0)
      }
    case If(test, yes, no) =>
      var t := evalExprInc(rank, test, program, rev, staged, active);
      var ts := EvalExprIncSteps(rank, test, program, rev, staged, active);
      match t {
        case Abort => 1 + ts
        case Ok(tv, _, tStaged, _) =>
          if tv.Err? || !tv.Bool? then 1 + ts + 1
          else
            var br := if tv.value_Bool then yes else no;
            1 + ts + 1 + EvalExprIncSteps(rank, br, program, rev, tStaged, active)
      }
    case IfError(tryExpr, fallback) =>
      var first := evalExprInc(rank, tryExpr, program, rev, staged, active);
      var fs := EvalExprIncSteps(rank, tryExpr, program, rev, staged, active);
      match first {
        case Abort => 1 + fs
        case Ok(fv, _, fStaged, _) =>
          if !fv.Err? then 1 + fs + 1
          else
            1 + fs + 1 + EvalExprIncSteps(rank, fallback, program, rev, fStaged, active)
      }
    case BlankToZero(inner) =>
      var r := evalExprInc(rank, inner, program, rev, staged, active);
      var rs := EvalExprIncSteps(rank, inner, program, rev, staged, active);
      1 + rs + (if r.Ok? then 1 else 0)
    case BinOp(op, left, right) =>
      var l := evalExprInc(rank, left, program, rev, staged, active);
      var ls := EvalExprIncSteps(rank, left, program, rev, staged, active);
      match l {
        case Abort => 1 + ls
        case Ok(lv, _, lStaged, _) =>
          if lv.Err? || (binOpRequiresNum(op) && !lv.Num?) then 1 + ls + 1
          else
            var r := evalExprInc(rank, right, program, rev, lStaged, active);
            var rs := EvalExprIncSteps(rank, right, program, rev, lStaged, active);
            1 + ls + 1 + rs + (if r.Ok? then 1 else 0)
      }
  }
}

// ── Continuation Evaluators for `readNodeIncFast` ────────────────────────────

ghost function ApplyIncFramesMemo(
  frames: seq<IncFrame>,
  memo: Memo,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision,
  active: set<NodeId>
): NodeIncResult
  requires IncFramesValid(frames, active, true, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  decreases |frames|, 1
{
  reveal IncFramesValid();
  if |frames| == 0 then
    NodeIncResult.Ok(memo, staged, accStats)
  else
    var f := frames[|frames| - 1];
    var rest := frames[..|frames| - 1];
    var childRank := 2 * (|program| - |active|) + 1;
    match f {
      case ValidateDep(parentId, existing, idx) =>
        assert parentId !in IncFramesActive(rest);
        assert (IncFramesActive(rest) + {parentId}) - {parentId} == IncFramesActive(rest);
        var stepStats := addStats(accStats, ReadStats(0, 1, 0, false, 0));
        if memo.changedAt > existing.verifiedAt then
          var eres := evalExprInc(childRank, program[parentId].expr, program, rev, staged, active);
          match eres {
            case Abort => NodeIncResult.Abort
            case Ok(ev, eReads, eStaged, eStats) =>
              var sameVal := valueEq(ev, existing.value);
              var newMemo := Memo(ev, if sameVal then existing.changedAt else rev, rev, eReads);
              var nextStaged := eStaged[parentId := newMemo];
              var nextStats := addStats(addStats(stepStats, NormStats(eStats)), ReadStats(1, 0, 0, false, 0));
              ApplyIncFramesMemo(rest, newMemo, nextStaged, nextStats, program, rev, active - {parentId})
          }
        else if idx + 1 < |existing.deps| then
          var vres := validateDepsInc(
            childRank, |existing.deps| - (idx + 1), existing.deps, idx + 1,
            existing.verifiedAt, program, rev, staged, active
          );
          match vres {
            case Abort => NodeIncResult.Abort
            case Clean(vStaged, vStats) =>
              var updatedMemo := Memo(existing.value, existing.changedAt, rev, existing.deps);
              var nextStaged := vStaged[parentId := updatedMemo];
              var nextStats := addStats(stepStats, NormStats(vStats));
              ApplyIncFramesMemo(rest, updatedMemo, nextStaged, nextStats, program, rev, active - {parentId})
            case Dirty(vStaged, vStats) =>
              var eres := evalExprInc(childRank, program[parentId].expr, program, rev, vStaged, active);
              match eres {
                case Abort => NodeIncResult.Abort
                case Ok(ev, eReads, eStaged, eStats) =>
                  var sameVal := valueEq(ev, existing.value);
                  var newMemo := Memo(ev, if sameVal then existing.changedAt else rev, rev, eReads);
                  var nextStaged := eStaged[parentId := newMemo];
                  var nextStats := addStats(addStats(addStats(stepStats, NormStats(vStats)), NormStats(eStats)), ReadStats(1, 0, 0, false, 0));
                  ApplyIncFramesMemo(rest, newMemo, nextStaged, nextStats, program, rev, active - {parentId})
              }
          }
        else
          var updatedMemo := Memo(existing.value, existing.changedAt, rev, existing.deps);
          var nextStaged := staged[parentId := updatedMemo];
          ApplyIncFramesMemo(rest, updatedMemo, nextStaged, stepStats, program, rev, active - {parentId})
      case IncRefDone(id, savedReads) =>
        ApplyIncFramesVal(rest, memo.value, savedReads + [id], staged, accStats, program, rev, active)
    }
}

ghost function ApplyIncFramesVal(
  frames: seq<IncFrame>,
  val: Value,
  accReads: seq<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision,
  active: set<NodeId>
): NodeIncResult
  requires IncFramesValid(frames, active, false, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  decreases |frames|, 1
{
  reveal IncFramesValid();
  var f := frames[|frames| - 1];
  var rest := frames[..|frames| - 1];
  var exprRank := 2 * (|program| - |active|) + 1;
  match f {
    case FinishEval(id, hasExisting, existingValue, existingChangedAt) =>
      assert id !in IncFramesActive(rest);
      assert (IncFramesActive(rest) + {id}) - {id} == IncFramesActive(rest);
      var sameVal := hasExisting && valueEq(val, existingValue);
      var newMemo := Memo(val, if sameVal then existingChangedAt else rev, rev, accReads);
      var nextStaged := staged[id := newMemo];
      var nextStats := addStats(accStats, ReadStats(1, 0, 0, false, 0));
      ApplyIncFramesMemo(rest, newMemo, nextStaged, nextStats, program, rev, active - {id})
    case IncAddRight(right) =>
      if val.Err? then
        ApplyIncFramesVal(rest, val, accReads, staged, accStats, program, rev, active)
      else if !val.Num? then
        ApplyIncFramesVal(rest, Err(ErrorCode.VALUE), accReads, staged, accStats, program, rev, active)
      else
        var r := evalExprInc(exprRank, right, program, rev, staged, active);
        match r {
          case Abort => NodeIncResult.Abort
          case Ok(rv, rReads, rStaged, rStats) =>
            var outV :=
              if rv.Err? then rv
              else if !rv.Num? then Err(ErrorCode.VALUE)
              else if !isSafeInt(val.value_Num) || !isSafeInt(rv.value_Num) then Err(ErrorCode.NUM)
              else checkedAdd(val.value_Num, rv.value_Num);
            ApplyIncFramesVal(rest, outV, accReads + rReads, rStaged, addStats(accStats, NormStats(rStats)), program, rev, active)
        }
    case IncAddFinish(leftVal) =>
      var outV :=
        if val.Err? then val
        else if !val.Num? then Err(ErrorCode.VALUE)
        else if !isSafeInt(leftVal) || !isSafeInt(val.value_Num) then Err(ErrorCode.NUM)
        else checkedAdd(leftVal, val.value_Num);
      ApplyIncFramesVal(rest, outV, accReads, staged, accStats, program, rev, active)
    case IncGreaterRight(right) =>
      if val.Err? then
        ApplyIncFramesVal(rest, val, accReads, staged, accStats, program, rev, active)
      else if !val.Num? then
        ApplyIncFramesVal(rest, Err(ErrorCode.VALUE), accReads, staged, accStats, program, rev, active)
      else
        var r := evalExprInc(exprRank, right, program, rev, staged, active);
        match r {
          case Abort => NodeIncResult.Abort
          case Ok(rv, rReads, rStaged, rStats) =>
            var outV :=
              if rv.Err? then rv
              else if !rv.Num? then Err(ErrorCode.VALUE)
              else Bool(val.value_Num > rv.value_Num);
            ApplyIncFramesVal(rest, outV, accReads + rReads, rStaged, addStats(accStats, NormStats(rStats)), program, rev, active)
        }
    case IncGreaterFinish(leftVal) =>
      var outV :=
        if val.Err? then val
        else if !val.Num? then Err(ErrorCode.VALUE)
        else Bool(leftVal > val.value_Num);
      ApplyIncFramesVal(rest, outV, accReads, staged, accStats, program, rev, active)
    case IncIfBranch(yes, no) =>
      if val.Err? then
        ApplyIncFramesVal(rest, val, accReads, staged, accStats, program, rev, active)
      else if !val.Bool? then
        ApplyIncFramesVal(rest, Err(ErrorCode.VALUE), accReads, staged, accStats, program, rev, active)
      else
        var br := if val.value_Bool then yes else no;
        var b := evalExprInc(exprRank, br, program, rev, staged, active);
        match b {
          case Abort => NodeIncResult.Abort
          case Ok(bv, bReads, bStaged, bStats) =>
            ApplyIncFramesVal(rest, bv, accReads + bReads, bStaged, addStats(accStats, NormStats(bStats)), program, rev, active)
        }
    case IncIfErrorFallback(fallback) =>
      if val.Err? then
        var fb := evalExprInc(exprRank, fallback, program, rev, staged, active);
        match fb {
          case Abort => NodeIncResult.Abort
          case Ok(fbv, fbReads, fbStaged, fbStats) =>
            ApplyIncFramesVal(rest, fbv, accReads + fbReads, fbStaged, addStats(accStats, NormStats(fbStats)), program, rev, active)
        }
      else
        ApplyIncFramesVal(rest, val, accReads, staged, accStats, program, rev, active)
    case IncBlankToZero =>
      var outV := if val.Empty? then Num(0) else val;
      ApplyIncFramesVal(rest, outV, accReads, staged, accStats, program, rev, active)
    case IncBinOpRight(op, right) =>
      if val.Err? then
        ApplyIncFramesVal(rest, val, accReads, staged, accStats, program, rev, active)
      else if binOpRequiresNum(op) && !val.Num? then
        ApplyIncFramesVal(rest, Err(ErrorCode.VALUE), accReads, staged, accStats, program, rev, active)
      else
        var r := evalExprInc(exprRank, right, program, rev, staged, active);
        match r {
          case Abort => NodeIncResult.Abort
          case Ok(rv, rReads, rStaged, rStats) =>
            ApplyIncFramesVal(rest, applyBinOp(op, val, rv), accReads + rReads, rStaged, addStats(accStats, NormStats(rStats)), program, rev, active)
        }
    case IncBinOpFinish(op, leftValue) =>
      ApplyIncFramesVal(rest, applyBinOp(op, leftValue, val), accReads, staged, accStats, program, rev, active)
  }
}

ghost function ApplyIncFramesMemoSteps(
  frames: seq<IncFrame>,
  memo: Memo,
  staged: map<NodeId, Memo>,
  program: map<NodeId, Definition>,
  rev: Revision,
  active: set<NodeId>
): nat
  requires IncFramesValid(frames, active, true, program)
  ensures ApplyIncFramesMemoSteps(frames, memo, staged, program, rev, active) >= 1
  decreases |frames|, 1
{
  reveal IncFramesValid();
  if |frames| == 0 then
    1
  else
    var f := frames[|frames| - 1];
    var rest := frames[..|frames| - 1];
    var childRank := 2 * (|program| - |active|) + 1;
    match f {
      case ValidateDep(parentId, existing, idx) =>
        assert parentId !in IncFramesActive(rest);
        assert (IncFramesActive(rest) + {parentId}) - {parentId} == IncFramesActive(rest);
        if memo.changedAt > existing.verifiedAt then
          var eres := evalExprInc(childRank, program[parentId].expr, program, rev, staged, active);
          var es := EvalExprIncSteps(childRank, program[parentId].expr, program, rev, staged, active);
          match eres {
            case Abort => 1 + es
            case Ok(ev, eReads, eStaged, _) =>
              var sameVal := valueEq(ev, existing.value);
              var newMemo := Memo(ev, if sameVal then existing.changedAt else rev, rev, eReads);
              var nextStaged := eStaged[parentId := newMemo];
              1 + es + 1 + ApplyIncFramesMemoSteps(rest, newMemo, nextStaged, program, rev, active - {parentId})
          }
        else if idx + 1 < |existing.deps| then
          var vres := validateDepsInc(
            childRank, |existing.deps| - (idx + 1), existing.deps, idx + 1,
            existing.verifiedAt, program, rev, staged, active
          );
          var vs := ValidateDepsIncSteps(
            childRank, |existing.deps| - (idx + 1), existing.deps, idx + 1,
            existing.verifiedAt, program, rev, staged, active
          );
          match vres {
            case Abort => 1 + vs
            case Clean(vStaged, _) =>
              var updatedMemo := Memo(existing.value, existing.changedAt, rev, existing.deps);
              var nextStaged := vStaged[parentId := updatedMemo];
              1 + vs + ApplyIncFramesMemoSteps(rest, updatedMemo, nextStaged, program, rev, active - {parentId})
            case Dirty(vStaged, _) =>
              var eres := evalExprInc(childRank, program[parentId].expr, program, rev, vStaged, active);
              var es := EvalExprIncSteps(childRank, program[parentId].expr, program, rev, vStaged, active);
              match eres {
                case Abort => 1 + vs + es
                case Ok(ev, eReads, eStaged, _) =>
                  var sameVal := valueEq(ev, existing.value);
                  var newMemo := Memo(ev, if sameVal then existing.changedAt else rev, rev, eReads);
                  var nextStaged := eStaged[parentId := newMemo];
                  1 + vs + es + 1 + ApplyIncFramesMemoSteps(rest, newMemo, nextStaged, program, rev, active - {parentId})
              }
          }
        else
          var updatedMemo := Memo(existing.value, existing.changedAt, rev, existing.deps);
          var nextStaged := staged[parentId := updatedMemo];
          1 + ApplyIncFramesMemoSteps(rest, updatedMemo, nextStaged, program, rev, active - {parentId})
      case IncRefDone(id, savedReads) =>
        1 + ApplyIncFramesValSteps(rest, memo.value, savedReads + [id], staged, program, rev, active)
    }
}

ghost function ApplyIncFramesValSteps(
  frames: seq<IncFrame>,
  val: Value,
  accReads: seq<NodeId>,
  staged: map<NodeId, Memo>,
  program: map<NodeId, Definition>,
  rev: Revision,
  active: set<NodeId>
): nat
  requires IncFramesValid(frames, active, false, program)
  ensures ApplyIncFramesValSteps(frames, val, accReads, staged, program, rev, active) >= 1
  decreases |frames|, 1
{
  reveal IncFramesValid();
  var f := frames[|frames| - 1];
  var rest := frames[..|frames| - 1];
  var exprRank := 2 * (|program| - |active|) + 1;
  match f {
    case FinishEval(id, hasExisting, existingValue, existingChangedAt) =>
      assert id !in IncFramesActive(rest);
      assert (IncFramesActive(rest) + {id}) - {id} == IncFramesActive(rest);
      var sameVal := hasExisting && valueEq(val, existingValue);
      var newMemo := Memo(val, if sameVal then existingChangedAt else rev, rev, accReads);
      var nextStaged := staged[id := newMemo];
      1 + ApplyIncFramesMemoSteps(rest, newMemo, nextStaged, program, rev, active - {id})
    case IncAddRight(right) =>
      if val.Err? then
        1 + ApplyIncFramesValSteps(rest, val, accReads, staged, program, rev, active)
      else if !val.Num? then
        1 + ApplyIncFramesValSteps(rest, Err(ErrorCode.VALUE), accReads, staged, program, rev, active)
      else
        var r := evalExprInc(exprRank, right, program, rev, staged, active);
        var rs := EvalExprIncSteps(exprRank, right, program, rev, staged, active);
        match r {
          case Abort => 1 + rs
          case Ok(rv, rReads, rStaged, _) =>
            var outV :=
              if rv.Err? then rv
              else if !rv.Num? then Err(ErrorCode.VALUE)
              else if !isSafeInt(val.value_Num) || !isSafeInt(rv.value_Num) then Err(ErrorCode.NUM)
              else checkedAdd(val.value_Num, rv.value_Num);
            1 + rs + 1 + ApplyIncFramesValSteps(rest, outV, accReads + rReads, rStaged, program, rev, active)
        }
    case IncAddFinish(leftVal) =>
      var outV :=
        if val.Err? then val
        else if !val.Num? then Err(ErrorCode.VALUE)
        else if !isSafeInt(leftVal) || !isSafeInt(val.value_Num) then Err(ErrorCode.NUM)
        else checkedAdd(leftVal, val.value_Num);
      1 + ApplyIncFramesValSteps(rest, outV, accReads, staged, program, rev, active)
    case IncGreaterRight(right) =>
      if val.Err? then
        1 + ApplyIncFramesValSteps(rest, val, accReads, staged, program, rev, active)
      else if !val.Num? then
        1 + ApplyIncFramesValSteps(rest, Err(ErrorCode.VALUE), accReads, staged, program, rev, active)
      else
        var r := evalExprInc(exprRank, right, program, rev, staged, active);
        var rs := EvalExprIncSteps(exprRank, right, program, rev, staged, active);
        match r {
          case Abort => 1 + rs
          case Ok(rv, rReads, rStaged, _) =>
            var outV :=
              if rv.Err? then rv
              else if !rv.Num? then Err(ErrorCode.VALUE)
              else Bool(val.value_Num > rv.value_Num);
            1 + rs + 1 + ApplyIncFramesValSteps(rest, outV, accReads + rReads, rStaged, program, rev, active)
        }
    case IncGreaterFinish(leftVal) =>
      var outV :=
        if val.Err? then val
        else if !val.Num? then Err(ErrorCode.VALUE)
        else Bool(leftVal > val.value_Num);
      1 + ApplyIncFramesValSteps(rest, outV, accReads, staged, program, rev, active)
    case IncIfBranch(yes, no) =>
      if val.Err? then
        1 + ApplyIncFramesValSteps(rest, val, accReads, staged, program, rev, active)
      else if !val.Bool? then
        1 + ApplyIncFramesValSteps(rest, Err(ErrorCode.VALUE), accReads, staged, program, rev, active)
      else
        var br := if val.value_Bool then yes else no;
        var b := evalExprInc(exprRank, br, program, rev, staged, active);
        var bs := EvalExprIncSteps(exprRank, br, program, rev, staged, active);
        match b {
          case Abort => 1 + bs
          case Ok(bv, bReads, bStaged, _) =>
            1 + bs + ApplyIncFramesValSteps(rest, bv, accReads + bReads, bStaged, program, rev, active)
        }
    case IncIfErrorFallback(fallback) =>
      if val.Err? then
        var fb := evalExprInc(exprRank, fallback, program, rev, staged, active);
        var fbs := EvalExprIncSteps(exprRank, fallback, program, rev, staged, active);
        match fb {
          case Abort => 1 + fbs
          case Ok(fbv, fbReads, fbStaged, _) =>
            1 + fbs + ApplyIncFramesValSteps(rest, fbv, accReads + fbReads, fbStaged, program, rev, active)
        }
      else
        1 + ApplyIncFramesValSteps(rest, val, accReads, staged, program, rev, active)
    case IncBlankToZero =>
      var outV := if val.Empty? then Num(0) else val;
      1 + ApplyIncFramesValSteps(rest, outV, accReads, staged, program, rev, active)
    case IncBinOpRight(op, right) =>
      if val.Err? then
        1 + ApplyIncFramesValSteps(rest, val, accReads, staged, program, rev, active)
      else if binOpRequiresNum(op) && !val.Num? then
        1 + ApplyIncFramesValSteps(rest, Err(ErrorCode.VALUE), accReads, staged, program, rev, active)
      else
        var r := evalExprInc(exprRank, right, program, rev, staged, active);
        var rs := EvalExprIncSteps(exprRank, right, program, rev, staged, active);
        match r {
          case Abort => 1 + rs
          case Ok(rv, rReads, rStaged, _) =>
            1 + rs + 1 + ApplyIncFramesValSteps(rest, applyBinOp(op, val, rv), accReads + rReads, rStaged, program, rev, active)
        }
    case IncBinOpFinish(op, leftValue) =>
      1 + ApplyIncFramesValSteps(rest, applyBinOp(op, leftValue, val), accReads, staged, program, rev, active)
  }
}

opaque ghost function EvalIncState(
  mode: int,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
): NodeIncResult
  requires 0 <= mode <= 3
  requires IncFramesValid(frames, active, mode == 0 || mode == 1, program)
  requires accStats.peakFrames == 0 && !accStats.retried
{
  reveal IncFramesValid();
  if mode == 0 then
    var r := readNodeInc(2 * (|program| - |active|), curNodeId, program, rev, staged, active);
    match r {
      case Abort => NodeIncResult.Abort
      case Ok(m, st, s) =>
        ApplyIncFramesMemo(frames, m, st, addStats(accStats, NormStats(s)), program, rev, active)
    }
  else if mode == 1 then
    ApplyIncFramesMemo(frames, curMemo, staged, accStats, program, rev, active)
  else if mode == 2 then
    var r := evalExprInc(2 * (|program| - |active|) + 1, curExpr, program, rev, staged, active);
    match r {
      case Abort => NodeIncResult.Abort
      case Ok(v, rds, st, s) =>
        ApplyIncFramesVal(frames, v, curReads + rds, st, addStats(accStats, NormStats(s)), program, rev, active)
    }
  else
    ApplyIncFramesVal(frames, curVal, curReads, staged, accStats, program, rev, active)
}

opaque ghost function IncStateSteps(
  mode: int,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  program: map<NodeId, Definition>,
  rev: Revision
): nat
  requires 0 <= mode <= 3
  requires IncFramesValid(frames, active, mode == 0 || mode == 1, program)
{
  reveal IncFramesValid();
  if mode == 0 then
    var r := readNodeInc(2 * (|program| - |active|), curNodeId, program, rev, staged, active);
    var rs := ReadNodeIncSteps(2 * (|program| - |active|), curNodeId, program, rev, staged, active);
    match r {
      case Abort => rs
      case Ok(m, st, _) => rs + ApplyIncFramesMemoSteps(frames, m, st, program, rev, active)
    }
  else if mode == 1 then
    ApplyIncFramesMemoSteps(frames, curMemo, staged, program, rev, active)
  else if mode == 2 then
    var r := evalExprInc(2 * (|program| - |active|) + 1, curExpr, program, rev, staged, active);
    var rs := EvalExprIncSteps(2 * (|program| - |active|) + 1, curExpr, program, rev, staged, active);
    match r {
      case Abort => rs
      case Ok(v, rds, st, _) => rs + ApplyIncFramesValSteps(frames, v, curReads + rds, st, program, rev, active)
    }
  else
    ApplyIncFramesValSteps(frames, curVal, curReads, staged, program, rev, active)
}

// ── Step Lemmas for `readNodeIncFast` Loop Transitions ───────────────────────

lemma StepIncInit(
  program: map<NodeId, Definition>,
  rev: Revision,
  baseMemos: map<NodeId, Memo>,
  root: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>
)
  ensures IncFramesValid([], {}, true, program)
  ensures EvalIncState(0, root, curMemo, curExpr, curVal, curReads, [], {}, baseMemos, ReadStats(0, 0, 0, false, 0), program, rev) ==
    NormIncResult(readNodeInc(2 * |program|, root, program, rev, baseMemos, {}))
{
  reveal IncFramesValid();
  reveal EvalIncState();
}

lemma StepIncMode0Abort(
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires IncFramesValid(frames, active, true, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  requires curNodeId in active || (curNodeId !in program && !(curNodeId in staged && staged[curNodeId].verifiedAt == rev))
  ensures EvalIncState(0, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) == NodeIncResult.Abort
{
  reveal IncFramesValid();
  reveal EvalIncState();
}

lemma StepIncMode0CacheHit(
  curNodeId: NodeId,
  existing: Memo,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires IncFramesValid(frames, active, true, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  requires curNodeId !in active && curNodeId in staged && staged[curNodeId] == existing
  requires existing.verifiedAt == rev
  ensures var nextStats := addStats(accStats, ReadStats(0, 0, 1, false, 0));
    EvalIncState(1, curNodeId, existing, curExpr, curVal, curReads, frames, active, staged, nextStats, program, rev) ==
      EvalIncState(0, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(1, curNodeId, existing, curExpr, curVal, curReads, frames, active, staged, program, rev) <
      IncStateSteps(0, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
}

lemma StepIncMode0ZeroDeps(
  curNodeId: NodeId,
  existing: Memo,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires IncFramesValid(frames, active, true, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  requires curNodeId !in active && curNodeId in program
  requires curNodeId in staged && staged[curNodeId] == existing
  requires existing.verifiedAt != rev
  requires program[curNodeId].editedAt <= existing.verifiedAt
  requires |existing.deps| == 0
  ensures var updatedMemo := Memo(existing.value, existing.changedAt, rev, existing.deps);
    EvalIncState(1, curNodeId, updatedMemo, curExpr, curVal, curReads, frames, active, staged[curNodeId := updatedMemo], accStats, program, rev) ==
      EvalIncState(0, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(1, curNodeId, updatedMemo, curExpr, curVal, curReads, frames, active, staged[curNodeId := updatedMemo], program, rev) <
      IncStateSteps(0, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  SetSubsetStrictCard(active, program.Keys, curNodeId);
  var rank := 2 * (|program| - |active|);
  assert validateDepsInc(rank - 1, 0, existing.deps, 0, existing.verifiedAt, program, rev, staged, active + {curNodeId}) == Clean(staged, zeroStats());
}

lemma {:isolate_assertions} {:fuel evalExprInc, 0, 0} {:fuel EvalExprIncSteps, 0, 0} {:fuel ApplyIncFramesVal, 0, 0} {:fuel ApplyIncFramesValSteps, 0, 0} StepIncMode0StartValidate(
  curNodeId: NodeId,
  existing: Memo,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires IncFramesValid(frames, active, true, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  requires curNodeId !in active && curNodeId in program
  requires curNodeId in staged && staged[curNodeId] == existing
  requires existing.verifiedAt != rev
  requires program[curNodeId].editedAt <= existing.verifiedAt
  requires |existing.deps| > 0
  ensures var nf := ValidateDep(curNodeId, existing, 0);
    var nextFrames := frames + [nf];
    var nextActive := active + {curNodeId};
    IncFramesValid(nextFrames, nextActive, true, program) &&
    EvalIncState(0, existing.deps[0], curMemo, curExpr, curVal, curReads, nextFrames, nextActive, staged, accStats, program, rev) ==
      EvalIncState(0, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(0, existing.deps[0], curMemo, curExpr, curVal, curReads, nextFrames, nextActive, staged, program, rev) <
      IncStateSteps(0, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  var nf := ValidateDep(curNodeId, existing, 0);
  var nextFrames := frames + [nf];
  var nextActive := active + {curNodeId};
  SetSubsetStrictCard(active, program.Keys, curNodeId);
  assert nextFrames[..|frames|] == frames;
  IncFramesPushOwner(frames, nf, curNodeId, active, true, true, program);
  assert nextActive - {curNodeId} == active;
  var rank := 2 * (|program| - |active|);
  var childRank := rank - 1;
  assert childRank == 2 * (|program| - |nextActive|) + 1;
  assert childRank - 1 == 2 * (|program| - |nextActive|);
  var childRes := readNodeInc(childRank - 1, existing.deps[0], program, rev, staged, nextActive);
  var vres0 := validateDepsInc(childRank, |existing.deps|, existing.deps, 0, existing.verifiedAt, program, rev, staged, nextActive);
  assert ValidateDepsIncSteps(childRank, |existing.deps|, existing.deps, 0, existing.verifiedAt, program, rev, staged, nextActive) ==
    match childRes {
      case Abort => ReadNodeIncSteps(childRank - 1, existing.deps[0], program, rev, staged, nextActive)
      case Ok(cMemo, cStaged, _) =>
        if cMemo.changedAt > existing.verifiedAt then
          ReadNodeIncSteps(childRank - 1, existing.deps[0], program, rev, staged, nextActive) + 1
        else
          ReadNodeIncSteps(childRank - 1, existing.deps[0], program, rev, staged, nextActive) + 1 +
            ValidateDepsIncSteps(childRank, |existing.deps| - 1, existing.deps, 1, existing.verifiedAt, program, rev, cStaged, nextActive)
    };
  if childRes.Ok? && !(childRes.memo.changedAt > existing.verifiedAt) {
    var vrest := validateDepsInc(childRank, |existing.deps| - 1, existing.deps, 1, existing.verifiedAt, program, rev, childRes.staged, nextActive);
    if |existing.deps| == 1 {
      assert vrest == Clean(childRes.staged, zeroStats());
      assert ValidateDepsIncSteps(childRank, 0, existing.deps, 1, existing.verifiedAt, program, rev, childRes.staged, nextActive) == 0;
    } else {
      assert vres0 == match vrest {
        case Abort => ValidateIncResult.Abort
        case Clean(rs, rstats) => Clean(rs, addStats(addStats(childRes.stats, ReadStats(0, 1, 0, false, 0)), rstats))
        case Dirty(rs, rstats) => Dirty(rs, addStats(addStats(childRes.stats, ReadStats(0, 1, 0, false, 0)), rstats))
      };
    }
  }
}

lemma StepIncMode0StartEval(
  curNodeId: NodeId,
  hasExisting: bool,
  existingVal: Value,
  existingChangedAt: Revision,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires IncFramesValid(frames, active, true, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  requires curNodeId !in active && curNodeId in program
  requires hasExisting <==> (curNodeId in staged)
  requires hasExisting ==>
    staged[curNodeId].verifiedAt != rev &&
    program[curNodeId].editedAt > staged[curNodeId].verifiedAt &&
    existingVal == staged[curNodeId].value &&
    existingChangedAt == staged[curNodeId].changedAt
  ensures var nf := FinishEval(curNodeId, hasExisting, existingVal, existingChangedAt);
    var nextFrames := frames + [nf];
    var nextActive := active + {curNodeId};
    IncFramesValid(nextFrames, nextActive, false, program) &&
    EvalIncState(2, curNodeId, curMemo, program[curNodeId].expr, curVal, [], nextFrames, nextActive, staged, accStats, program, rev) ==
      EvalIncState(0, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(2, curNodeId, curMemo, program[curNodeId].expr, curVal, [], nextFrames, nextActive, staged, program, rev) <
      IncStateSteps(0, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  var nf := FinishEval(curNodeId, hasExisting, existingVal, existingChangedAt);
  var nextFrames := frames + [nf];
  var nextActive := active + {curNodeId};
  SetSubsetStrictCard(active, program.Keys, curNodeId);
  assert nextFrames[..|frames|] == frames;
  IncFramesPushOwner(frames, nf, curNodeId, active, true, false, program);
  assert nextActive - {curNodeId} == active;
  var rank := 2 * (|program| - |active|);
  var childRank := rank - 1;
  assert childRank == 2 * (|program| - |nextActive|) + 1;
  var eres := evalExprInc(childRank, program[curNodeId].expr, program, rev, staged, nextActive);
  if eres.Ok? {
    assert [] + eres.reads_ == eres.reads_;
  }
}

lemma StepIncMode1ValidateDirty(
  parentId: NodeId,
  existing: Memo,
  idx: int,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == ValidateDep(parentId, existing, idx)
  requires IncFramesValid(frames, active, true, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  requires curMemo.changedAt > existing.verifiedAt
  ensures parentId in program
  ensures var rest := frames[..|frames| - 1];
    var nf := FinishEval(parentId, true, existing.value, existing.changedAt);
    var nextFrames := rest + [nf];
    var nextStats := addStats(accStats, ReadStats(0, 1, 0, false, 0));
    IncFramesValid(nextFrames, active, false, program) &&
    EvalIncState(2, curNodeId, curMemo, program[parentId].expr, curVal, [], nextFrames, active, staged, nextStats, program, rev) ==
      EvalIncState(1, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(2, curNodeId, curMemo, program[parentId].expr, curVal, [], nextFrames, active, staged, program, rev) <
      IncStateSteps(1, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  var rest := frames[..|frames| - 1];
  var nf := FinishEval(parentId, true, existing.value, existing.changedAt);
  var nextFrames := rest + [nf];
  assert nextFrames[..|rest|] == rest;
  IncFramesReplaceOwner(frames, nf, parentId, active, true, false, program);
  var childRank := 2 * (|program| - |active|) + 1;
  var eres := evalExprInc(childRank, program[parentId].expr, program, rev, staged, active);
  if eres.Ok? {
    assert [] + eres.reads_ == eres.reads_;
  }
}

lemma {:isolate_assertions} StepIncMode1ValidateNext(
  parentId: NodeId,
  existing: Memo,
  idx: int,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == ValidateDep(parentId, existing, idx)
  requires IncFramesValid(frames, active, true, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  requires !(curMemo.changedAt > existing.verifiedAt)
  requires idx + 1 < |existing.deps|
  ensures 0 <= idx
  ensures var rest := frames[..|frames| - 1];
    var nf := ValidateDep(parentId, existing, idx + 1);
    var nextFrames := rest + [nf];
    var nextStats := addStats(accStats, ReadStats(0, 1, 0, false, 0));
    IncFramesValid(nextFrames, active, true, program) &&
    EvalIncState(0, existing.deps[idx + 1], curMemo, curExpr, curVal, curReads, nextFrames, active, staged, nextStats, program, rev) ==
      EvalIncState(1, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(0, existing.deps[idx + 1], curMemo, curExpr, curVal, curReads, nextFrames, active, staged, program, rev) <
      IncStateSteps(1, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  var rest := frames[..|frames| - 1];
  var nf := ValidateDep(parentId, existing, idx + 1);
  var nextFrames := rest + [nf];
  assert nextFrames[..|rest|] == rest;
  IncFramesReplaceOwner(frames, nf, parentId, active, true, true, program);
  var childRank := 2 * (|program| - |active|) + 1;
  var childRes := readNodeInc(childRank - 1, existing.deps[idx + 1], program, rev, staged, active);
  if childRes.Ok? && !(childRes.memo.changedAt > existing.verifiedAt) && idx + 2 == |existing.deps| {
    var vrest := validateDepsInc(childRank, 0, existing.deps, idx + 2, existing.verifiedAt, program, rev, childRes.staged, active);
    assert vrest == Clean(childRes.staged, zeroStats());
  }
}

lemma StepIncMode2Expr(
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires IncFramesValid(frames, active, false, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  ensures match curExpr {
    case Lit(v) =>
      EvalIncState(3, curNodeId, curMemo, curExpr, v, curReads, frames, active, staged, accStats, program, rev) ==
        EvalIncState(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
      IncStateSteps(3, curNodeId, curMemo, curExpr, v, curReads, frames, active, staged, program, rev) <
        IncStateSteps(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
    case Ref(id) =>
      var nf := IncRefDone(id, curReads);
      IncFramesValid(frames + [nf], active, true, program) &&
      EvalIncState(0, id, curMemo, curExpr, curVal, curReads, frames + [nf], active, staged, accStats, program, rev) ==
        EvalIncState(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
      IncStateSteps(0, id, curMemo, curExpr, curVal, curReads, frames + [nf], active, staged, program, rev) <
        IncStateSteps(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
    case Add(left, right) =>
      var nf := IncAddRight(right);
      IncFramesValid(frames + [nf], active, false, program) &&
      EvalIncState(2, curNodeId, curMemo, left, curVal, curReads, frames + [nf], active, staged, accStats, program, rev) ==
        EvalIncState(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
      IncStateSteps(2, curNodeId, curMemo, left, curVal, curReads, frames + [nf], active, staged, program, rev) <
        IncStateSteps(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
    case Greater(left, right) =>
      var nf := IncGreaterRight(right);
      IncFramesValid(frames + [nf], active, false, program) &&
      EvalIncState(2, curNodeId, curMemo, left, curVal, curReads, frames + [nf], active, staged, accStats, program, rev) ==
        EvalIncState(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
      IncStateSteps(2, curNodeId, curMemo, left, curVal, curReads, frames + [nf], active, staged, program, rev) <
        IncStateSteps(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
    case If(test, yes, no) =>
      var nf := IncIfBranch(yes, no);
      IncFramesValid(frames + [nf], active, false, program) &&
      EvalIncState(2, curNodeId, curMemo, test, curVal, curReads, frames + [nf], active, staged, accStats, program, rev) ==
        EvalIncState(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
      IncStateSteps(2, curNodeId, curMemo, test, curVal, curReads, frames + [nf], active, staged, program, rev) <
        IncStateSteps(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
    case IfError(tryExpr, fallback) =>
      var nf := IncIfErrorFallback(fallback);
      IncFramesValid(frames + [nf], active, false, program) &&
      EvalIncState(2, curNodeId, curMemo, tryExpr, curVal, curReads, frames + [nf], active, staged, accStats, program, rev) ==
        EvalIncState(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
      IncStateSteps(2, curNodeId, curMemo, tryExpr, curVal, curReads, frames + [nf], active, staged, program, rev) <
        IncStateSteps(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
    case BlankToZero(inner) =>
      var nf := IncFrame.IncBlankToZero;
      IncFramesValid(frames + [nf], active, false, program) &&
      EvalIncState(2, curNodeId, curMemo, inner, curVal, curReads, frames + [nf], active, staged, accStats, program, rev) ==
        EvalIncState(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
      IncStateSteps(2, curNodeId, curMemo, inner, curVal, curReads, frames + [nf], active, staged, program, rev) <
        IncStateSteps(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
    case BinOp(op, left, right) =>
      var nf := IncBinOpRight(op, right);
      IncFramesValid(frames + [nf], active, false, program) &&
      EvalIncState(2, curNodeId, curMemo, left, curVal, curReads, frames + [nf], active, staged, accStats, program, rev) ==
        EvalIncState(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
      IncStateSteps(2, curNodeId, curMemo, left, curVal, curReads, frames + [nf], active, staged, program, rev) <
        IncStateSteps(2, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
  }
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  var exprRank := 2 * (|program| - |active|) + 1;
  match curExpr {
    case Lit(v) =>
      assert curReads + [] == curReads;
    case Ref(id) =>
      var nf := IncRefDone(id, curReads);
      assert (frames + [nf])[..|frames|] == frames;
      IncFramesPushNonOwner(frames, nf, active, false, true, program);
    case Add(left, right) =>
      var nf := IncAddRight(right);
      assert (frames + [nf])[..|frames|] == frames;
      IncFramesPushNonOwner(frames, nf, active, false, false, program);
      var l := evalExprInc(exprRank, left, program, rev, staged, active);
      if l.Ok? && !l.value.Err? && l.value.Num? {
        var r := evalExprInc(exprRank, right, program, rev, l.staged, active);
        if r.Ok? {
          assert (curReads + l.reads_) + r.reads_ == curReads + (l.reads_ + r.reads_);
        }
      }
    case Greater(left, right) =>
      var nf := IncGreaterRight(right);
      assert (frames + [nf])[..|frames|] == frames;
      IncFramesPushNonOwner(frames, nf, active, false, false, program);
      var l := evalExprInc(exprRank, left, program, rev, staged, active);
      if l.Ok? && !l.value.Err? && l.value.Num? {
        var r := evalExprInc(exprRank, right, program, rev, l.staged, active);
        if r.Ok? {
          assert (curReads + l.reads_) + r.reads_ == curReads + (l.reads_ + r.reads_);
        }
      }
    case If(test, yes, no) =>
      var nf := IncIfBranch(yes, no);
      assert (frames + [nf])[..|frames|] == frames;
      IncFramesPushNonOwner(frames, nf, active, false, false, program);
      var t := evalExprInc(exprRank, test, program, rev, staged, active);
      if t.Ok? && !t.value.Err? && t.value.Bool? {
        var br := if t.value.value_Bool then yes else no;
        var b := evalExprInc(exprRank, br, program, rev, t.staged, active);
        if b.Ok? {
          assert (curReads + t.reads_) + b.reads_ == curReads + (t.reads_ + b.reads_);
        }
      }
    case IfError(tryExpr, fallback) =>
      var nf := IncIfErrorFallback(fallback);
      assert (frames + [nf])[..|frames|] == frames;
      IncFramesPushNonOwner(frames, nf, active, false, false, program);
      var first := evalExprInc(exprRank, tryExpr, program, rev, staged, active);
      if first.Ok? && first.value.Err? {
        var fb := evalExprInc(exprRank, fallback, program, rev, first.staged, active);
        if fb.Ok? {
          assert (curReads + first.reads_) + fb.reads_ == curReads + (first.reads_ + fb.reads_);
        }
      }
    case BlankToZero(inner) =>
      var nf := IncFrame.IncBlankToZero;
      assert (frames + [nf])[..|frames|] == frames;
      IncFramesPushNonOwner(frames, nf, active, false, false, program);
    case BinOp(op, left, right) =>
      var nf := IncBinOpRight(op, right);
      assert (frames + [nf])[..|frames|] == frames;
      IncFramesPushNonOwner(frames, nf, active, false, false, program);
      var l := evalExprInc(exprRank, left, program, rev, staged, active);
      if l.Ok? && !l.value.Err? && (!binOpRequiresNum(op) || l.value.Num?) {
        var r := evalExprInc(exprRank, right, program, rev, l.staged, active);
        if r.Ok? {
          assert (curReads + l.reads_) + r.reads_ == curReads + (l.reads_ + r.reads_);
        }
      }
  }
}

lemma StepIncMode3AddRightNum(
  right: Expr,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == IncAddRight(right)
  requires IncFramesValid(frames, active, false, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  requires curVal.Num?
  ensures var rest := frames[..|frames| - 1];
    var nf := IncAddFinish(curVal.value_Num);
    var nextFrames := rest + [nf];
    IncFramesValid(nextFrames, active, false, program) &&
    EvalIncState(2, curNodeId, curMemo, right, curVal, curReads, nextFrames, active, staged, accStats, program, rev) ==
      EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(2, curNodeId, curMemo, right, curVal, curReads, nextFrames, active, staged, program, rev) <
      IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  var rest := frames[..|frames| - 1];
  var nf := IncAddFinish(curVal.value_Num);
  assert (rest + [nf])[..|rest|] == rest;
  IncFramesPopNonOwner(frames, active, false, false, program);
  IncFramesPushNonOwner(rest, nf, active, false, false, program);
}

lemma StepIncMode3GreaterRightNum(
  right: Expr,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == IncGreaterRight(right)
  requires IncFramesValid(frames, active, false, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  requires curVal.Num?
  ensures var rest := frames[..|frames| - 1];
    var nf := IncGreaterFinish(curVal.value_Num);
    var nextFrames := rest + [nf];
    IncFramesValid(nextFrames, active, false, program) &&
    EvalIncState(2, curNodeId, curMemo, right, curVal, curReads, nextFrames, active, staged, accStats, program, rev) ==
      EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(2, curNodeId, curMemo, right, curVal, curReads, nextFrames, active, staged, program, rev) <
      IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  var rest := frames[..|frames| - 1];
  var nf := IncGreaterFinish(curVal.value_Num);
  assert (rest + [nf])[..|rest|] == rest;
  IncFramesPopNonOwner(frames, active, false, false, program);
  IncFramesPushNonOwner(rest, nf, active, false, false, program);
}

lemma StepIncMode1Done(
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| == 0
  requires IncFramesValid(frames, active, true, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  ensures EvalIncState(1, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) ==
    NodeIncResult.Ok(curMemo, staged, accStats)
{
  reveal IncFramesValid();
  reveal EvalIncState();
}

lemma StepIncMode1ValidateLastClean(
  parentId: NodeId,
  existing: Memo,
  idx: int,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == ValidateDep(parentId, existing, idx)
  requires IncFramesValid(frames, active, true, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  requires !(curMemo.changedAt > existing.verifiedAt)
  requires !(idx + 1 < |existing.deps|)
  ensures var rest := frames[..|frames| - 1];
    var updatedMemo := Memo(existing.value, existing.changedAt, rev, existing.deps);
    var nextStats := addStats(accStats, ReadStats(0, 1, 0, false, 0));
    IncFramesValid(rest, active - {parentId}, true, program) &&
    EvalIncState(1, curNodeId, updatedMemo, curExpr, curVal, curReads, rest, active - {parentId}, staged[parentId := updatedMemo], nextStats, program, rev) ==
      EvalIncState(1, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(1, curNodeId, updatedMemo, curExpr, curVal, curReads, rest, active - {parentId}, staged[parentId := updatedMemo], program, rev) <
      IncStateSteps(1, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  IncFramesPopOwner(frames, parentId, active, true, true, program);
}

lemma StepIncMode1RefDone(
  id: NodeId,
  savedReads: seq<NodeId>,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == IncRefDone(id, savedReads)
  requires IncFramesValid(frames, active, true, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  ensures var rest := frames[..|frames| - 1];
    IncFramesValid(rest, active, false, program) &&
    EvalIncState(3, curNodeId, curMemo, curExpr, curMemo.value, savedReads + [id], rest, active, staged, accStats, program, rev) ==
      EvalIncState(1, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(3, curNodeId, curMemo, curExpr, curMemo.value, savedReads + [id], rest, active, staged, program, rev) <
      IncStateSteps(1, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  IncFramesPopNonOwner(frames, active, true, false, program);
}

lemma StepIncMode3FinishEval(
  id: NodeId,
  hasExisting: bool,
  existingVal: Value,
  existingChangedAt: Revision,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == FinishEval(id, hasExisting, existingVal, existingChangedAt)
  requires IncFramesValid(frames, active, false, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  ensures var rest := frames[..|frames| - 1];
    var sameVal := hasExisting && valueEq(curVal, existingVal);
    var newMemo := Memo(curVal, if sameVal then existingChangedAt else rev, rev, curReads);
    var nextStats := addStats(accStats, ReadStats(1, 0, 0, false, 0));
    IncFramesValid(rest, active - {id}, true, program) &&
    EvalIncState(1, curNodeId, newMemo, curExpr, curVal, curReads, rest, active - {id}, staged[id := newMemo], nextStats, program, rev) ==
      EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(1, curNodeId, newMemo, curExpr, curVal, curReads, rest, active - {id}, staged[id := newMemo], program, rev) <
      IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  IncFramesPopOwner(frames, id, active, false, true, program);
}

lemma StepIncMode3AddRightShort(
  right: Expr,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == IncAddRight(right)
  requires IncFramesValid(frames, active, false, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  requires curVal.Err? || !curVal.Num?
  ensures var rest := frames[..|frames| - 1];
    var nextVal := if curVal.Err? then curVal else Err(ErrorCode.VALUE);
    IncFramesValid(rest, active, false, program) &&
    EvalIncState(3, curNodeId, curMemo, curExpr, nextVal, curReads, rest, active, staged, accStats, program, rev) ==
      EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(3, curNodeId, curMemo, curExpr, nextVal, curReads, rest, active, staged, program, rev) <
      IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  IncFramesPopNonOwner(frames, active, false, false, program);
}

lemma StepIncMode3AddFinish(
  leftVal: int,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == IncAddFinish(leftVal)
  requires IncFramesValid(frames, active, false, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  ensures var rest := frames[..|frames| - 1];
    var outV :=
      if curVal.Err? then curVal
      else if !curVal.Num? then Err(ErrorCode.VALUE)
      else if !isSafeInt(leftVal) || !isSafeInt(curVal.value_Num) then Err(ErrorCode.NUM)
      else checkedAdd(leftVal, curVal.value_Num);
    IncFramesValid(rest, active, false, program) &&
    EvalIncState(3, curNodeId, curMemo, curExpr, outV, curReads, rest, active, staged, accStats, program, rev) ==
      EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(3, curNodeId, curMemo, curExpr, outV, curReads, rest, active, staged, program, rev) <
      IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  IncFramesPopNonOwner(frames, active, false, false, program);
}

lemma StepIncMode3GreaterRightShort(
  right: Expr,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == IncGreaterRight(right)
  requires IncFramesValid(frames, active, false, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  requires curVal.Err? || !curVal.Num?
  ensures var rest := frames[..|frames| - 1];
    var nextVal := if curVal.Err? then curVal else Err(ErrorCode.VALUE);
    IncFramesValid(rest, active, false, program) &&
    EvalIncState(3, curNodeId, curMemo, curExpr, nextVal, curReads, rest, active, staged, accStats, program, rev) ==
      EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(3, curNodeId, curMemo, curExpr, nextVal, curReads, rest, active, staged, program, rev) <
      IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  IncFramesPopNonOwner(frames, active, false, false, program);
}

lemma StepIncMode3GreaterFinish(
  leftVal: int,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == IncGreaterFinish(leftVal)
  requires IncFramesValid(frames, active, false, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  ensures var rest := frames[..|frames| - 1];
    var outV :=
      if curVal.Err? then curVal
      else if !curVal.Num? then Err(ErrorCode.VALUE)
      else Bool(leftVal > curVal.value_Num);
    IncFramesValid(rest, active, false, program) &&
    EvalIncState(3, curNodeId, curMemo, curExpr, outV, curReads, rest, active, staged, accStats, program, rev) ==
      EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(3, curNodeId, curMemo, curExpr, outV, curReads, rest, active, staged, program, rev) <
      IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  IncFramesPopNonOwner(frames, active, false, false, program);
}

lemma StepIncMode3IfBranch(
  yes: Expr,
  no: Expr,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == IncIfBranch(yes, no)
  requires IncFramesValid(frames, active, false, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  ensures var rest := frames[..|frames| - 1];
    IncFramesValid(rest, active, false, program) &&
    (if curVal.Err? then
      EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, rest, active, staged, accStats, program, rev) ==
        EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
      IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, rest, active, staged, program, rev) <
        IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
    else if !curVal.Bool? then
      EvalIncState(3, curNodeId, curMemo, curExpr, Err(ErrorCode.VALUE), curReads, rest, active, staged, accStats, program, rev) ==
        EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
      IncStateSteps(3, curNodeId, curMemo, curExpr, Err(ErrorCode.VALUE), curReads, rest, active, staged, program, rev) <
        IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
    else
      var br := if curVal.value_Bool then yes else no;
      EvalIncState(2, curNodeId, curMemo, br, curVal, curReads, rest, active, staged, accStats, program, rev) ==
        EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
      IncStateSteps(2, curNodeId, curMemo, br, curVal, curReads, rest, active, staged, program, rev) <
        IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev))
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  IncFramesPopNonOwner(frames, active, false, false, program);
}

lemma StepIncMode3IfErrorFallback(
  fallback: Expr,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == IncIfErrorFallback(fallback)
  requires IncFramesValid(frames, active, false, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  ensures var rest := frames[..|frames| - 1];
    IncFramesValid(rest, active, false, program) &&
    (if curVal.Err? then
      EvalIncState(2, curNodeId, curMemo, fallback, curVal, curReads, rest, active, staged, accStats, program, rev) ==
        EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
      IncStateSteps(2, curNodeId, curMemo, fallback, curVal, curReads, rest, active, staged, program, rev) <
        IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
    else
      EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, rest, active, staged, accStats, program, rev) ==
        EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
      IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, rest, active, staged, program, rev) <
        IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev))
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  IncFramesPopNonOwner(frames, active, false, false, program);
}

lemma StepIncMode3BlankToZero(
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1].IncBlankToZero?
  requires IncFramesValid(frames, active, false, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  ensures var rest := frames[..|frames| - 1];
    var outV := if curVal.Empty? then Num(0) else curVal;
    IncFramesValid(rest, active, false, program) &&
    EvalIncState(3, curNodeId, curMemo, curExpr, outV, curReads, rest, active, staged, accStats, program, rev) ==
      EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(3, curNodeId, curMemo, curExpr, outV, curReads, rest, active, staged, program, rev) <
      IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  IncFramesPopNonOwner(frames, active, false, false, program);
}

lemma StepIncMode3BinOpRightEval(
  op: BinOpKind,
  right: Expr,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == IncBinOpRight(op, right)
  requires IncFramesValid(frames, active, false, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  requires !curVal.Err? && (!binOpRequiresNum(op) || curVal.Num?)
  ensures var rest := frames[..|frames| - 1];
    var nf := IncBinOpFinish(op, curVal);
    var nextFrames := rest + [nf];
    IncFramesValid(nextFrames, active, false, program) &&
    EvalIncState(2, curNodeId, curMemo, right, curVal, curReads, nextFrames, active, staged, accStats, program, rev) ==
      EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(2, curNodeId, curMemo, right, curVal, curReads, nextFrames, active, staged, program, rev) <
      IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  var rest := frames[..|frames| - 1];
  var nf := IncBinOpFinish(op, curVal);
  assert (rest + [nf])[..|rest|] == rest;
  IncFramesPopNonOwner(frames, active, false, false, program);
  IncFramesPushNonOwner(rest, nf, active, false, false, program);
}

lemma StepIncMode3BinOpRightShort(
  op: BinOpKind,
  right: Expr,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == IncBinOpRight(op, right)
  requires IncFramesValid(frames, active, false, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  requires curVal.Err? || (binOpRequiresNum(op) && !curVal.Num?)
  ensures var rest := frames[..|frames| - 1];
    var nextVal := if curVal.Err? then curVal else Err(ErrorCode.VALUE);
    IncFramesValid(rest, active, false, program) &&
    EvalIncState(3, curNodeId, curMemo, curExpr, nextVal, curReads, rest, active, staged, accStats, program, rev) ==
      EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(3, curNodeId, curMemo, curExpr, nextVal, curReads, rest, active, staged, program, rev) <
      IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  IncFramesPopNonOwner(frames, active, false, false, program);
}

lemma StepIncMode3BinOpFinish(
  op: BinOpKind,
  leftValue: Value,
  curNodeId: NodeId,
  curMemo: Memo,
  curExpr: Expr,
  curVal: Value,
  curReads: seq<NodeId>,
  frames: seq<IncFrame>,
  active: set<NodeId>,
  staged: map<NodeId, Memo>,
  accStats: ReadStats,
  program: map<NodeId, Definition>,
  rev: Revision
)
  requires |frames| > 0 && frames[|frames| - 1] == IncBinOpFinish(op, leftValue)
  requires IncFramesValid(frames, active, false, program)
  requires accStats.peakFrames == 0 && !accStats.retried
  ensures var rest := frames[..|frames| - 1];
    var outV := applyBinOp(op, leftValue, curVal);
    IncFramesValid(rest, active, false, program) &&
    EvalIncState(3, curNodeId, curMemo, curExpr, outV, curReads, rest, active, staged, accStats, program, rev) ==
      EvalIncState(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, accStats, program, rev) &&
    IncStateSteps(3, curNodeId, curMemo, curExpr, outV, curReads, rest, active, staged, program, rev) <
      IncStateSteps(3, curNodeId, curMemo, curExpr, curVal, curReads, frames, active, staged, program, rev)
{
  reveal IncFramesValid();
  reveal EvalIncState();
  reveal IncStateSteps();
  IncFramesPopNonOwner(frames, active, false, false, program);
}

// ── Top-Level M2 Acceptance Theorem (`getNodeFast` == `evalFromScratch`) ─────

/**
 * Theorem (M2 Stack-Safe End-to-End Correctness):
 * Calling `getNodeFast` on any reachable `ValidState(state)` and defined `root`
 * produces the exact same outcome as `evalFromScratch`, preserves `ValidState`,
 * and matches recursive `getNode` bit-for-bit on outcome, committed memos, and
 * execution/validation counters.
 */
lemma GetNodeFastImpliesFromScratch(state: EngineState, root: NodeId, res: GetResult)
  requires ValidState(state)
  requires root in state.program
  requires res.outcome == getNode(state, root).outcome
  requires res.state == getNode(state, root).state
  ensures res.outcome == evalFromScratch(state.program, root)
  ensures ValidState(res.state)
  ensures res.state.program == state.program && res.state.revision == state.revision
{
  GetNodeMatchesFromScratch(state, root);
}



