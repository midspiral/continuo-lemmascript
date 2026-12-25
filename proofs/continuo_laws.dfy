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

lemma ReplayCombineIfError(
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
  EvalExprReplayShift(fallback, fbDeps, fbVals, 0, allDeps, allVals, |fDeps|);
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
      MonoRefPre(rem1, id, program, active1);
      AllRefsDefinedAt(program, id);
      if id !in active2 {
        SetSubsetStrictCard(active2, program.Keys, id);
        ActiveSubsetMonotonicity(program[id].expr, program, active1 + {id}, active2 + {id});
      }
      MonoRefCase(rem1, rem2, id, program, active1, active2);
    case Add(left, right) =>
      EvalExprRefAddValueSub(rem1, left, right, program, active1);
      var l1 := evalExprRef(rem1, left, program, active1);
      ActiveSubsetMonotonicity(left, program, active1, active2);
      if !l1.outcome.value.Err? && l1.outcome.value.Num? {
        ActiveSubsetMonotonicity(right, program, active1, active2);
      }
      MonoAddCase(rem1, rem2, left, right, program, active1, active2);
    case Greater(left, right) =>
      EvalExprRefGreaterValueSub(rem1, left, right, program, active1);
      var l1 := evalExprRef(rem1, left, program, active1);
      ActiveSubsetMonotonicity(left, program, active1, active2);
      if !l1.outcome.value.Err? && l1.outcome.value.Num? {
        ActiveSubsetMonotonicity(right, program, active1, active2);
      }
      MonoGreaterCase(rem1, rem2, left, right, program, active1, active2);
    case If(test, yes, no) =>
      EvalExprRefIfValueSub(rem1, test, yes, no, program, active1);
      var t1 := evalExprRef(rem1, test, program, active1);
      ActiveSubsetMonotonicity(test, program, active1, active2);
      if !t1.outcome.value.Err? && t1.outcome.value.Bool? {
        if t1.outcome.value.value_Bool {
          ActiveSubsetMonotonicity(yes, program, active1, active2);
        } else {
          ActiveSubsetMonotonicity(no, program, active1, active2);
        }
      }
      MonoIfCase(rem1, rem2, test, yes, no, program, active1, active2);
    case IfError(tryExpr, fallback) =>
      EvalExprRefIfErrorValueSub(rem1, tryExpr, fallback, program, active1);
      var f1 := evalExprRef(rem1, tryExpr, program, active1);
      ActiveSubsetMonotonicity(tryExpr, program, active1, active2);
      if f1.outcome.value.Err? {
        ActiveSubsetMonotonicity(fallback, program, active1, active2);
      }
      MonoIfErrorCase(rem1, rem2, tryExpr, fallback, program, active1, active2);
  }
}

lemma {:isolate_assertions} ReplayStepUnderActive(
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
  decreases expr
{
  SetSubsetCard(active, program.Keys);
  var rem := |program| - |active|;
  var r := EvalExprReplay(expr, deps, readVals, pos);
  match expr {
    case Lit(v) =>
      assert deps[pos..pos] == [];
    case Ref(id) =>
      assert r.endPos == pos + 1 && deps[pos] == id;
      assert deps[pos..pos + 1] == [id];
      if id in active {
        assert evalExprRef(rem, expr, program, active).outcome.Cycle?;
      } else {
        AllRefsDefinedAt(program, id);
        SetSubsetStrictCard(active, program.Keys, id);
        assert {id} <= active + {id} <= program.Keys;
        assert evalFromScratch(program, id) == evalExprRef(|program| - 1, program[id].expr, program, {id}).outcome;
        assert |{id}| == 1;
        ActiveSubsetMonotonicity(program[id].expr, program, {id}, active + {id});
      }
    case Add(left, right) =>
      var l := EvalExprReplay(left, deps, readVals, pos);
      ReplayStepUnderActive(left, deps, readVals, pos, program, active);
      var lres := evalExprRef(rem, left, program, active);
      if lres.outcome.Cycle? {
      } else if l.val.Err? || !l.val.Num? {
      } else {
        var rr := EvalExprReplay(right, deps, readVals, l.endPos);
        ReplayStepUnderActive(right, deps, readVals, l.endPos, program, active);
        var rres := evalExprRef(rem, right, program, active);
        if rres.outcome.Value? {
          assert deps[pos..l.endPos] + deps[l.endPos..rr.endPos] == deps[pos..rr.endPos];
        }
      }
    case Greater(left, right) =>
      var l := EvalExprReplay(left, deps, readVals, pos);
      ReplayStepUnderActive(left, deps, readVals, pos, program, active);
      var lres := evalExprRef(rem, left, program, active);
      if lres.outcome.Cycle? {
      } else if l.val.Err? || !l.val.Num? {
      } else {
        var rr := EvalExprReplay(right, deps, readVals, l.endPos);
        ReplayStepUnderActive(right, deps, readVals, l.endPos, program, active);
        var rres := evalExprRef(rem, right, program, active);
        if rres.outcome.Value? {
          assert deps[pos..l.endPos] + deps[l.endPos..rr.endPos] == deps[pos..rr.endPos];
        }
      }
    case If(test, yes, no) =>
      var t := EvalExprReplay(test, deps, readVals, pos);
      ReplayStepUnderActive(test, deps, readVals, pos, program, active);
      var tres := evalExprRef(rem, test, program, active);
      if tres.outcome.Cycle? {
      } else if t.val.Err? || !t.val.Bool? {
      } else {
        var br := if t.val.value_Bool then yes else no;
        var b := EvalExprReplay(br, deps, readVals, t.endPos);
        ReplayStepUnderActive(br, deps, readVals, t.endPos, program, active);
        var bres := evalExprRef(rem, br, program, active);
        if bres.outcome.Value? {
          assert deps[pos..t.endPos] + deps[t.endPos..b.endPos] == deps[pos..b.endPos];
        }
      }
    case IfError(tryExpr, fallback) =>
      var first := EvalExprReplay(tryExpr, deps, readVals, pos);
      ReplayStepUnderActive(tryExpr, deps, readVals, pos, program, active);
      var fres := evalExprRef(rem, tryExpr, program, active);
      if fres.outcome.Cycle? {
      } else if first.val.Err? {
        var fb := EvalExprReplay(fallback, deps, readVals, first.endPos);
        ReplayStepUnderActive(fallback, deps, readVals, first.endPos, program, active);
        var fbres := evalExprRef(rem, fallback, program, active);
        if fbres.outcome.Value? {
          assert deps[pos..first.endPos] + deps[first.endPos..fb.endPos] == deps[pos..fb.endPos];
        }
      }
  }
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

lemma {:isolate_assertions} EvalExprRefCannotEnterCycleNode(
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
      AllRefsDefinedAt(program, id);
      SetSubsetStrictCard(active, program.Keys, id);
      if id == u {
        NodeCyclesWhenContainsAt(program, u, d, active);
        assert evalExprRef(rem1 - 1, program[u].expr, program, active + {u}).outcome.Cycle?;
        assert false;
      } else {
        assert id !in active + {u};
        SetSubsetStrictCard(active + {u}, program.Keys, id);
        assert (active + {id}) + {u} == (active + {u}) + {id};
        EvalExprRefCannotEnterCycleNode(program[id].expr, program, active + {id}, u, d);
      }
    case Add(left, right) =>
      var l1 := evalExprRef(rem1, left, program, active);
      assert l1.outcome.Value?;
      EvalExprRefCannotEnterCycleNode(left, program, active, u, d);
      if !l1.outcome.value.Err? && l1.outcome.value.Num? {
        EvalExprRefCannotEnterCycleNode(right, program, active, u, d);
      }
    case Greater(left, right) =>
      var l1 := evalExprRef(rem1, left, program, active);
      assert l1.outcome.Value?;
      EvalExprRefCannotEnterCycleNode(left, program, active, u, d);
      if !l1.outcome.value.Err? && l1.outcome.value.Num? {
        EvalExprRefCannotEnterCycleNode(right, program, active, u, d);
      }
    case If(test, yes, no) =>
      var t1 := evalExprRef(rem1, test, program, active);
      assert t1.outcome.Value?;
      EvalExprRefCannotEnterCycleNode(test, program, active, u, d);
      if !t1.outcome.value.Err? && t1.outcome.value.Bool? {
        if t1.outcome.value.value_Bool {
          EvalExprRefCannotEnterCycleNode(yes, program, active, u, d);
        } else {
          EvalExprRefCannotEnterCycleNode(no, program, active, u, d);
        }
      }
    case IfError(tryExpr, fallback) =>
      var f1 := evalExprRef(rem1, tryExpr, program, active);
      assert f1.outcome.Value?;
      EvalExprRefCannotEnterCycleNode(tryExpr, program, active, u, d);
      if f1.outcome.value.Err? {
        EvalExprRefCannotEnterCycleNode(fallback, program, active, u, d);
      }
  }
}

lemma {:isolate_assertions} ReplayExecutesExactChildren(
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
  decreases expr
{
  SetSubsetCard(active, program.Keys);
  var rem := |program| - |active|;
  var r := EvalExprReplay(expr, deps, readVals, pos);
  match expr {
    case Lit(v) =>
      assert deps[pos..pos] == [];
    case Ref(id) =>
      assert r.endPos == pos + 1 && deps[pos] == id;
      assert deps[pos..pos + 1] == [id];
      SetSubsetStrictCard(active, program.Keys, id);
    case Add(left, right) =>
      var l := EvalExprReplay(left, deps, readVals, pos);
      ReplayExecutesExactChildren(left, deps, readVals, pos, program, active);
      if !l.val.Err? && l.val.Num? {
        var rr := EvalExprReplay(right, deps, readVals, l.endPos);
        ReplayExecutesExactChildren(right, deps, readVals, l.endPos, program, active);
        assert deps[pos..l.endPos] + deps[l.endPos..rr.endPos] == deps[pos..rr.endPos];
      }
    case Greater(left, right) =>
      var l := EvalExprReplay(left, deps, readVals, pos);
      ReplayExecutesExactChildren(left, deps, readVals, pos, program, active);
      if !l.val.Err? && l.val.Num? {
        var rr := EvalExprReplay(right, deps, readVals, l.endPos);
        ReplayExecutesExactChildren(right, deps, readVals, l.endPos, program, active);
        assert deps[pos..l.endPos] + deps[l.endPos..rr.endPos] == deps[pos..rr.endPos];
      }
    case If(test, yes, no) =>
      var t := EvalExprReplay(test, deps, readVals, pos);
      ReplayExecutesExactChildren(test, deps, readVals, pos, program, active);
      if !t.val.Err? && t.val.Bool? {
        var br := if t.val.value_Bool then yes else no;
        var b := EvalExprReplay(br, deps, readVals, t.endPos);
        ReplayExecutesExactChildren(br, deps, readVals, t.endPos, program, active);
        assert deps[pos..t.endPos] + deps[t.endPos..b.endPos] == deps[pos..b.endPos];
      }
    case IfError(tryExpr, fallback) =>
      var first := EvalExprReplay(tryExpr, deps, readVals, pos);
      ReplayExecutesExactChildren(tryExpr, deps, readVals, pos, program, active);
      if first.val.Err? {
        var fb := EvalExprReplay(fallback, deps, readVals, first.endPos);
        ReplayExecutesExactChildren(fallback, deps, readVals, first.endPos, program, active);
        assert deps[pos..first.endPos] + deps[first.endPos..fb.endPos] == deps[pos..fb.endPos];
      }
  }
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
  AllRefsDefinedAt(program, u);
  forall j | 0 <= j < |deps|
    ensures deps[j] != u
    ensures |{u} + {deps[j]}| <= |program|
    ensures evalExprRef(|program| - |{u} + {deps[j]}|, program[deps[j]].expr, program, {u} + {deps[j]}).outcome
         == Outcome.Value(readVals[j])
  {
    var d := deps[j];
    AllRefsDefinedAt(program, d);
    ProveNodeCyclesWhenContains(program, u, deps, readVals, val, j);
    if d == u {
      SetSubsetCard({u}, program.Keys);
      ReplayStepUnderActive(program[u].expr, deps, readVals, 0, program, {u});
      assert d in {u};
      assert |{u}| == 1;
      assert ({} + {u}) == {u};
      assert evalFromScratch(program, u) == evalExprRef(|program| - 1, program[u].expr, program, {u}).outcome;
      assert evalFromScratch(program, u).Cycle?;
      assert false;
    } else {
      SetSubsetCard({d}, program.Keys);
      SetSubsetStrictCard({d}, program.Keys, u);
      assert {d} <= program.Keys && d in {d} && u !in {d};
      assert |{d}| == 1;
      assert ({} + {d}) == {d};
      assert evalFromScratch(program, d) == evalExprRef(|program| - 1, program[d].expr, program, {d}).outcome;
      EvalExprRefCannotEnterCycleNode(program[d].expr, program, {d}, u, d);
      assert {d} + {u} == {u} + {d};
    }
  }
  SetSubsetCard({u}, program.Keys);
  assert {u} <= program.Keys && |{u}| == 1;
  assert ({} + {u}) == {u};
  ReplayExecutesExactChildren(program[u].expr, deps, readVals, 0, program, {u});
  assert deps[0..|deps|] == deps;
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
      forall j | 0 <= j < |allDeps|
        ensures allDeps[j] in r.staged
        ensures r.staged[allDeps[j]].verifiedAt == rev
        ensures r.staged[allDeps[j]].value == allVals[j]
      {
        if j < |l.reads_| {
          assert l.staged[l.reads_[j]].verifiedAt == rev;
          assert r.staged[l.reads_[j]] == l.staged[l.reads_[j]];
        }
      }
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
      forall j | 0 <= j < |allDeps|
        ensures allDeps[j] in r.staged
        ensures r.staged[allDeps[j]].verifiedAt == rev
        ensures r.staged[allDeps[j]].value == allVals[j]
      {
        if j < |l.reads_| {
          assert l.staged[l.reads_[j]].verifiedAt == rev;
          assert r.staged[l.reads_[j]] == l.staged[l.reads_[j]];
        }
      }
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
      forall j | 0 <= j < |allDeps|
        ensures allDeps[j] in b.staged
        ensures b.staged[allDeps[j]].verifiedAt == rev
        ensures b.staged[allDeps[j]].value == allVals[j]
      {
        if j < |t.reads_| {
          assert t.staged[t.reads_[j]].verifiedAt == rev;
          assert b.staged[t.reads_[j]] == t.staged[t.reads_[j]];
        }
      }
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
      forall j | 0 <= j < |allDeps|
        ensures allDeps[j] in fb.staged
        ensures fb.staged[allDeps[j]].verifiedAt == rev
        ensures fb.staged[allDeps[j]].value == allVals[j]
      {
        if j < |first.reads_| {
          assert first.staged[first.reads_[j]].verifiedAt == rev;
          assert fb.staged[first.reads_[j]] == first.staged[first.reads_[j]];
        }
      }
      assert |allVals| == |allDeps| && ReplayMatches(expr, allDeps, allVals, fb.value);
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
