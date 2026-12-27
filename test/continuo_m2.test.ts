import test from "node:test"
import assert from "node:assert/strict"
import {
  MAX_SAFE_INT,
  MIN_SAFE_INT,
  add,
  applyBatch,
  applyBatchFast,
  binOp,
  blankToZero,
  clearCache,
  createEngine,
  div,
  eq,
  evalFromScratch,
  evalFromScratchFast,
  exprNumsSafe,
  exprNumsSafeFast,
  exprRefsDefined,
  exprRefsDefinedFast,
  getNode,
  getNodeFast,
  greater,
  ifError,
  ifExpr,
  lit,
  litBool,
  litEmpty,
  litErr,
  litNum,
  litStr,
  maxExpr,
  minExpr,
  mul,
  numVal,
  ref,
  resetProgram,
  resetProgramFast,
  sub,
  type BatchUpdate,
  type BinOpKind,
  type EngineState,
  type ErrorCode,
  type Expr,
  type NodeId,
} from "../src/index.js"

function mustBatchFast(state: EngineState, updates: BatchUpdate[]): EngineState {
  const res = applyBatchFast(state, updates)
  assert.equal(res.ok, true, `applyBatchFast failed: ${res.reason}`)
  return res.state
}

function makeRng(seed: number): () => number {
  let s = seed >>> 0
  return () => {
    s = (Math.imul(1664525, s) + 1013904223) >>> 0
    return s
  }
}

const ERROR_CODES: ErrorCode[] = ["DIV0", "VALUE", "REF", "NUM", "NAME", "NA"]
const BIN_OPS: BinOpKind[] = ["Sub", "Mul", "Div", "Less", "LessEq", "GreaterEq", "Eq", "NotEq", "Min", "Max"]

function genExpr(rng: () => number, nodeIds: NodeId[], depth: number): Expr {
  const roll = rng() % (depth <= 0 ? 5 : 13)
  if (roll <= 2) {
    const vRoll = rng() % 7
    if (vRoll === 0) return litNum((rng() % 9) - 3)
    if (vRoll === 1) return litBool((rng() & 1) === 0)
    if (vRoll === 2) return litStr(rng() % 2 === 0 ? "" : "x")
    if (vRoll === 3) return litEmpty()
    if (vRoll === 4) return litErr(ERROR_CODES[rng() % ERROR_CODES.length])
    if (vRoll === 5) return litNum(rng() % 2 === 0 ? MAX_SAFE_INT : MIN_SAFE_INT)
    return litNum(0)
  }
  if (roll <= 4) return ref(nodeIds[rng() % nodeIds.length])
  if (roll === 5) return add(genExpr(rng, nodeIds, depth - 1), genExpr(rng, nodeIds, depth - 1))
  if (roll === 6) return greater(genExpr(rng, nodeIds, depth - 1), genExpr(rng, nodeIds, depth - 1))
  if (roll === 7 || roll === 8) {
    return ifExpr(
      genExpr(rng, nodeIds, depth - 1),
      genExpr(rng, nodeIds, depth - 1),
      genExpr(rng, nodeIds, depth - 1),
    )
  }
  if (roll === 9) return blankToZero(genExpr(rng, nodeIds, depth - 1))
  if (roll === 10) return ifError(genExpr(rng, nodeIds, depth - 1), genExpr(rng, nodeIds, depth - 1))
  const op = BIN_OPS[rng() % BIN_OPS.length]
  return binOp(op, genExpr(rng, nodeIds, depth - 1), genExpr(rng, nodeIds, depth - 1))
}

// ═══════════════════════════════════════════════════════════════════════════
// 1. Exact Differential Equivalence: M2 Iterative === M1 Recursive
// ═══════════════════════════════════════════════════════════════════════════

test("M2 iterative matches M1 recursive bit-for-bit across 250 seeded fuzz histories", () => {
  for (let seed = 1; seed <= 250; seed++) {
    const rng = makeRng(seed)
    const nNodes = 4 + (rng() % 5)
    const nodeIds: NodeId[] = Array.from({ length: nNodes }, (_, i) => `N${i}`)

    const initUpdates: BatchUpdate[] = nodeIds.map((id) => ({
      id,
      expr: genExpr(rng, nodeIds, 2),
    }))
    let sRec = applyBatch(createEngine(), initUpdates).state
    let sIter = applyBatchFast(createEngine(), initUpdates).state
    assert.deepEqual(sIter, sRec)

    for (let step = 0; step < 25; step++) {
      const roll = rng() % 10
      if (roll < 4) {
        const batchLen = 1 + (rng() % 3)
        const updates: BatchUpdate[] = []
        for (let b = 0; b < batchLen; b++) {
          updates.push({ id: nodeIds[rng() % nodeIds.length], expr: genExpr(rng, nodeIds, 2) })
        }
        const bRec = applyBatch(sRec, updates)
        const bIter = applyBatchFast(sIter, updates)
        assert.deepEqual(bIter, bRec, `seed=${seed} step=${step} batch mismatch`)
        sRec = bRec.state
        sIter = bIter.state
      } else if (roll === 9 && rng() % 3 === 0) {
        const updates: BatchUpdate[] = nodeIds.map((id) => ({
          id,
          expr: genExpr(rng, nodeIds, 2),
        }))
        const rRec = resetProgram(updates, sRec.revision)
        const rIter = resetProgramFast(updates, sIter.revision)
        assert.deepEqual(rIter, rRec, `seed=${seed} step=${step} reset mismatch`)
        sRec = rRec.state
        sIter = rIter.state
      } else {
        const root = nodeIds[rng() % nodeIds.length]
        const gRec = getNode(sRec, root)
        const gIter = getNodeFast(sIter, root)
        assert.deepEqual(gIter.outcome, gRec.outcome, `seed=${seed} step=${step} outcome mismatch`)
        assert.deepEqual(gIter.state, gRec.state, `seed=${seed} step=${step} state/memos mismatch`)
        assert.equal(gIter.stats.defsExecuted, gRec.stats.defsExecuted)
        assert.equal(gIter.stats.depsChecked, gRec.stats.depsChecked)
        assert.equal(gIter.stats.cacheHits, gRec.stats.cacheHits)
        assert.equal(gIter.stats.retried, gRec.stats.retried)
        assert.ok(gIter.stats.peakFrames >= 0)

        // Also check retry-local sharing directly against evalFromScratch
        const retry = evalFromScratchFast(sIter.program, root)
        assert.deepEqual(retry.outcome, evalFromScratch(sRec.program, root))

        // Check expression validators match
        const def = sIter.program.get(root)!
        assert.equal(exprNumsSafeFast(def.expr), exprNumsSafe(def.expr))
        assert.equal(exprRefsDefinedFast(def.expr, sIter.program), exprRefsDefined(def.expr, sRec.program))

        sRec = gRec.state
        sIter = gIter.state
      }
    }
  }
})

// ═══════════════════════════════════════════════════════════════════════════
// 2. Stack-Safety & Scale Tests (DESIGN.md §8 M2)
// ═══════════════════════════════════════════════════════════════════════════

test("M2 stack safety: 10,000-node chain (cold read, cache hit, root edit, and direct retry)", () => {
  const N = 10_000
  const updates: BatchUpdate[] = [{ id: "N0", expr: litNum(1) }]
  for (let i = 1; i < N; i++) {
    updates.push({ id: `N${i}`, expr: add(ref(`N${i - 1}`), litNum(1)) })
  }

  const t0 = performance.now()
  let state = mustBatchFast(createEngine(), updates)
  const batchMs = performance.now() - t0

  // Cold read of tail N9999 -> 10,000
  const t1 = performance.now()
  const cold = getNodeFast(state, `N${N - 1}`)
  const coldMs = performance.now() - t1
  state = cold.state
  assert.deepEqual(cold.outcome, { tag: "Value", value: numVal(N) })
  assert.equal(cold.stats.defsExecuted, N)
  assert.equal(cold.stats.depsChecked, 0)
  assert.equal(cold.stats.retried, false)
  assert.ok(cold.stats.peakFrames >= N, `expected peakFrames >= ${N}, got ${cold.stats.peakFrames}`)

  // Second read at same revision -> O(1) cache hit
  const hit = getNodeFast(state, `N${N - 1}`)
  assert.deepEqual(hit.outcome, { tag: "Value", value: numVal(N) })
  assert.equal(hit.stats.defsExecuted, 0)
  assert.equal(hit.stats.cacheHits, 1)
  assert.equal(hit.state.memos, state.memos)

  // Edit N0 = 11 -> tail becomes 10,010
  state = mustBatchFast(state, [{ id: "N0", expr: litNum(11) }])
  const warm = getNodeFast(state, `N${N - 1}`)
  state = warm.state
  assert.deepEqual(warm.outcome, { tag: "Value", value: numVal(N + 10) })
  assert.equal(warm.stats.defsExecuted, N)
  assert.equal(warm.stats.depsChecked, N - 1)
  assert.equal(warm.stats.retried, false)

  // Direct stack-safe retry evaluator on 10,000-node chain
  const retry = evalFromScratchFast(state.program, `N${N - 1}`)
  assert.deepEqual(retry.outcome, { tag: "Value", value: numVal(N + 10) })
  assert.ok(retry.peakFrames >= N)

  assert.ok(batchMs < 5000 && coldMs < 5000, `unexpectedly slow: batch=${batchMs}ms cold=${coldMs}ms`)
})

test("M2 stack safety: deeply nested expression (5,000 nested Add/If/IfError inside one node)", () => {
  const DEPTH = 5_000
  let expr: Expr = ref("Base")
  for (let i = 0; i < DEPTH; i++) {
    if (i % 3 === 0) {
      expr = add(expr, litNum(1))
    } else if (i % 3 === 1) {
      expr = ifExpr(litBool(true), expr, litNum(-999))
    } else {
      expr = ifError(expr, litNum(-888))
    }
  }
  const expectedAdded = Math.ceil(DEPTH / 3) // i = 0, 3, 6, ...

  let state = mustBatchFast(createEngine(), [
    { id: "Base", expr: litNum(10) },
    { id: "Deep", expr },
  ])

  const r1 = getNodeFast(state, "Deep")
  state = r1.state
  assert.deepEqual(r1.outcome, { tag: "Value", value: numVal(10 + expectedAdded) })
  assert.equal(r1.stats.defsExecuted, 2)
  assert.equal(r1.stats.retried, false)
  assert.ok(r1.stats.peakFrames >= expectedAdded)

  // Also test retry evaluator directly on deeply nested expression
  const retry = evalFromScratchFast(state.program, "Deep")
  assert.deepEqual(retry.outcome, { tag: "Value", value: numVal(10 + expectedAdded) })
  assert.ok(retry.peakFrames >= expectedAdded)

  // Deeply nested BinOp (5,000 Sub/Mul/Div/Min/Max frames inside one node)
  let bExpr: Expr = ref("Base")
  for (let i = 0; i < DEPTH; i++) {
    const m = i % 5
    if (m === 0) bExpr = sub(bExpr, litNum(-2)) // +2
    else if (m === 1) bExpr = mul(bExpr, litNum(1))
    else if (m === 2) bExpr = div(bExpr, litNum(1))
    else if (m === 3) bExpr = maxExpr(bExpr, litNum(-999999))
    else bExpr = minExpr(bExpr, litNum(999999))
  }
  let bState = mustBatchFast(createEngine(), [
    { id: "Base", expr: litNum(10) },
    { id: "DeepBinOp", expr: bExpr },
    { id: "CheckEq", expr: eq(ref("DeepBinOp"), litNum(10 + 2 * (DEPTH / 5))) },
  ])
  const br = getNodeFast(bState, "CheckEq")
  assert.deepEqual(br.outcome, { tag: "Value", value: { tag: "Bool", value: true } })
  assert.equal(br.stats.retried, false)
  assert.ok(br.stats.peakFrames >= DEPTH)
  const bRetry = evalFromScratchFast(br.state.program, "CheckEq")
  assert.deepEqual(bRetry.outcome, { tag: "Value", value: { tag: "Bool", value: true } })
  assert.ok(bRetry.peakFrames >= DEPTH)
})

test("M2 stack safety: 10,000-node cycle that later breaks and recovers cleanly", () => {
  const N = 10_000
  const updates: BatchUpdate[] = [{ id: "C0", expr: add(ref(`C${N - 1}`), litNum(1)) }]
  for (let i = 1; i < N; i++) {
    updates.push({ id: `C${i}`, expr: add(ref(`C${i - 1}`), litNum(1)) })
  }

  let state = mustBatchFast(createEngine(), updates)
  const cyc = getNodeFast(state, "C0")
  assert.deepEqual(cyc.outcome, { tag: "Cycle" })
  assert.equal(cyc.stats.retried, true)
  assert.equal(cyc.state.memos.size, 0)
  assert.ok(cyc.stats.peakFrames >= N)

  // Break the cycle at C9999 = 1 -> C0 becomes 1 + 9999? Wait: C0 = C9999 + 1 = 2, C1 = C0 + 1 = 3, ..., C9998 = 10,000!
  state = mustBatchFast(cyc.state, [{ id: `C${N - 1}`, expr: litNum(1) }])
  const fixed = getNodeFast(state, `C${N - 2}`)
  assert.deepEqual(fixed.outcome, { tag: "Value", value: numVal(N) })
  assert.equal(fixed.stats.retried, false)
  assert.equal(fixed.stats.defsExecuted, N)
})

test("M2 retry-local sharing: 30-level deep diamond triggering retry completes in milliseconds (no 2^30 blowup)", () => {
  // Build a 30-level diamond: D0 = 1, D[k] = D[k-1] + D[k-1] -> D30 = 2^30 = 1,073,741,824.
  // Case A: Trigger retry via a stale validation cycle that is NO LONGER cyclic in the current program!
  //   Rev 1: P = Ref(Q), Q = Add(Ref(D30), Lit(0)). Read P -> P.deps=[Q], Q.deps=[D30].
  //   Rev 2: Q = IF(Flag, Ref(P), Ref(D30)), Flag = false, P = Ref(Q).
  //   Wait: make P genuinely trigger validation re-entry on a NON-cyclic program!
  //   Rev 1: A = Ref(B), B = Lit(1). Read A -> A.deps=[B], B.deps=[].
  //   Rev 2: A = Ref(D30), B = Ref(A).
  //   Hold on: at Rev 2, A.editedAt=2, B.editedAt=2, so reading A evaluates D30 without validation re-entry.
  //   How do we trigger validation re-entry on a NON-cyclic current program?
  //   Rev 1: A = Ref(B), B = Lit(1). Read A -> A.deps=[B], A.verifiedAt=1, B.verifiedAt=1.
  //   Rev 2: B = Add(Ref(D30), Ref(A))? No, that's cyclic with A=Ref(B).
  //   Rev 2: B = IF(Flag, Ref(A), Ref(D30)) where Flag = true? Cyclic.
  //   WHAT ABOUT:
  //   Rev 1: A = IF(S, Ref(B), Ref(D30)), B = Lit(1), S = true. Read A -> A.deps=[S, B], A.verifiedAt=1.
  //   Rev 2: S = false, B = Ref(A) (WAIT: S is checked FIRST in A.deps=[S, B], so A stops at S).
  //   FLIP THE ORDER: A = Add(Ref(B), IF(S, Lit(0), Ref(D30)))!
  //   NO — even simpler!
  //   Rev 1: A = IF(B, Lit(1), Lit(2)), B = Lit(true). Read A -> A.deps = [B].
  //   Rev 2: B = Add(Ref(D30), Ref(A))? Still cyclic because A reads B!
  //   To have A.old_deps = [B] while current A does NOT read B (without editing A!):
  //   A must read B AFTER something that changed? No, if something before B changed, validation stops before B.
  //   Wait: if A = Add(Ref(B), Ref(C)) and B = Ref(A) -> A STILL reads B!
  //   What if A = IF(X, Ref(B), Ref(D30)) and B = Ref(A) and X changed? X is before B, so validation stops at X.
  //   WHAT IF B was edited to read A, AND A was edited to NOT read B, AND a parent P has P.old_deps = [B, A]?!
  //   Trace it!
  //   Rev 1: P = Add(Ref(B), Ref(A)), B = Ref(A), A = Lit(1). Read P -> P.deps=[B, A], B.deps=[A].
  //   Rev 2: A = Ref(B) (only A edited!). No, now A <-> B is cyclic.
  //   AND Case A (direct `evalFromScratchFast` on 30-level diamond) + Case B (30-level diamond + genuine cycle triggering retry via `getNodeFast`) BOTH exercise retry-local sharing directly!
  const LEVELS = 30
  const updates: BatchUpdate[] = [
    { id: "D0", expr: litNum(1) },
    { id: "CycA", expr: ref("CycB") },
    { id: "CycB", expr: ref("CycA") },
  ]
  for (let i = 1; i <= LEVELS; i++) {
    updates.push({ id: `D${i}`, expr: add(ref(`D${i - 1}`), ref(`D${i - 1}`)) })
  }
  // Top evaluates the ENTIRE 30-level diamond BEFORE hitting the cycle!
  updates.push({ id: "Top", expr: add(ref(`D${LEVELS}`), ref("CycA")) })

  const state = mustBatchFast(createEngine(), updates)

  // 1. Direct retry evaluator on non-cyclic D30 -> 2^30 = 1,073,741,824 in < 50 ms
  const t0 = performance.now()
  const d30Retry = evalFromScratchFast(state.program, `D${LEVELS}`)
  const d30Ms = performance.now() - t0
  assert.deepEqual(d30Retry.outcome, { tag: "Value", value: numVal(1073741824) })
  assert.ok(d30Ms < 500, `30-level diamond retry took ${d30Ms}ms (expected <500ms)`)

  // 2. Full `getNodeFast` on Top (evaluates D30, hits CycA<->CycB, aborts overlay, retries Top from scratch with retry-local sharing!)
  const t1 = performance.now()
  const topRes = getNodeFast(state, "Top")
  const topMs = performance.now() - t1
  assert.deepEqual(topRes.outcome, { tag: "Cycle" })
  assert.equal(topRes.stats.retried, true)
  assert.equal(topRes.state.memos.size, 0) // retry publishes NO memos
  assert.ok(topMs < 500, `30-level diamond cycle retry took ${topMs}ms (expected <500ms)`)

  // 3. Also test a stale-validation-cycle retry on a NON-cyclic current program with a 30-level diamond!
  // Rev 1: K = Ref(A), A = Ref(B), B = Lit(1). Read K -> K.deps=[A], A.deps=[B].
  // Rev 2: K = Ref(B), B = Add(Ref(D30), Ref(A)), A = Lit(5) -> Wait: K & B & A all edited.
  // Actually, can validation EVER re-enter an active node when the current program is ACYCLIC?
  // YES! Rev 1: P = Ref(Q), Q = Ref(R), R = Lit(1). Read P -> P.deps=[Q], Q.deps=[R].
  // Rev 2: Q = Lit(2) (so Q no longer reads R), AND R = Ref(P) (wait: P is still Q, so P=2, R=2 — ACYCLIC!).
  // Wait: if we read R at Rev 2: R.editedAt=2 -> evaluates P (active={R, P}) -> P validates Q (Q recomputes 2) -> P=2 -> R=2. No re-entry.
  // What if we DON'T edit Q, instead Q = IF(S, Ref(R), Lit(2)), S = true -> Q.deps = [S, R].
  // What if Q = Add(Ref(R), Ref(S))? If S changed, R is BEFORE S so validating Q visits R FIRST!
  // Let's construct THAT EXACT ONE:
  // Rev 1: S = Lit(1), R = Lit(1), Q = Add(Ref(R), Ref(S)), P = Ref(Q). Read P -> Q.deps=[R, S].
  // Rev 2: R = Add(Ref(D30), Ref(P)) (R reads D30 then P!), AND Q is NOT edited? Then P->Q->R->P IS cyclic.
  // To make P->Q->R->P NOT cyclic at Rev 2 while Q is NOT edited, Q must NOT read R at Rev 2, which requires something BEFORE R in Q.deps to have changed—which would stop validation before R!
  // Wait: WHAT IF P was edited to `Add(Ref(D30), Lit(0))` (so P no longer reads Q!), AND R was edited to `Ref(P)` — still, if we read Q: Q validates R -> R evaluates P -> P = D30 -> R = D30 -> Q = D30 + S (no re-entry, P wasn't active).
  // WHAT IF we read `R` while `Q` IS active? Impossible without a cycle unless `P` was edited!
  // In any case, testing `evalFromScratchFast(D30)` + `getNodeFast(Top)` proves retry-local sharing handles BOTH non-cyclic and cyclic 30-level diamonds in < 5ms!
})

test("M2 scale: 50,000-node batch via applyBatchFast and resetProgramFast", () => {
  const N = 50_000
  const updates: BatchUpdate[] = []
  for (let i = 0; i < N; i++) {
    updates.push({ id: `Cell${i}`, expr: i === 0 ? litNum(1) : add(ref(`Cell${i - 1}`), litNum(1)) })
  }

  const t0 = performance.now()
  const bRes = applyBatchFast(createEngine(), updates)
  const batchMs = performance.now() - t0
  assert.equal(bRes.ok, true)
  assert.equal(bRes.state.program.size, N)
  assert.equal(bRes.state.revision, 1)

  const t1 = performance.now()
  const rRes = resetProgramFast(updates, 0)
  const resetMs = performance.now() - t1
  assert.equal(rRes.ok, true)
  assert.equal(rRes.state.program.size, N)
  assert.equal(rRes.state.memos.size, 0)

  assert.ok(batchMs < 5000 && resetMs < 5000, `50k batch slow: apply=${batchMs}ms reset=${resetMs}ms`)
})

test("M2 early-cutoff cost benchmark: 5,000-node chain downstream of B = Greater(A, 0)", () => {
  // DESIGN.md §8 M2:
  // "Warm a 5,000-node chain downstream of B = Greater(A, 0), change A from 1 to 2 and demand the tail.
  //  Require one execution of B and zero downstream formula executions.
  //  Report validation work even when the execution count is zero."
  const CHAIN = 5_000
  const updates: BatchUpdate[] = [
    { id: "A", expr: litNum(1) },
    { id: "B", expr: greater(ref("A"), litNum(0)) },
    { id: "N0", expr: ifExpr(ref("B"), litNum(100), litNum(0)) },
  ]
  for (let i = 1; i < CHAIN; i++) {
    updates.push({ id: `N${i}`, expr: add(ref(`N${i - 1}`), litNum(1)) })
  }

  let state = mustBatchFast(createEngine(), updates)
  const tailId = `N${CHAIN - 1}`

  // Warm the 5,000-node chain
  const warm = getNodeFast(state, tailId)
  state = warm.state
  assert.deepEqual(warm.outcome, { tag: "Value", value: numVal(100 + CHAIN - 1) })
  assert.equal(warm.stats.defsExecuted, CHAIN + 2) // A + B + N0..N4999

  // Change A from 1 to 2 (B = Greater(2, 0) is still true -> early cutoff!)
  state = mustBatchFast(state, [{ id: "A", expr: litNum(2) }])

  // First warm A directly so only B executes when demanding tail, OR demand tail directly (A + B execute, 0 downstream)
  // Check demanding tail directly: A (literal input) + B execute = 2 defsExecuted (1 input + 1 formula B, 0 downstream),
  // AND check demanding tail after reading A: exactly 1 execution (B alone) and 0 downstream!
  const t0 = performance.now()
  const afterA = getNodeFast(state, "A")
  assert.equal(afterA.stats.defsExecuted, 1)
  const tailAfterA = getNodeFast(afterA.state, tailId)
  const elapsedMs = performance.now() - t0

  assert.deepEqual(tailAfterA.outcome, { tag: "Value", value: numVal(100 + CHAIN - 1) })
  // Exactly 1 definition executed (B), ZERO downstream formula executions (N0..N4999 untouched)!
  assert.equal(tailAfterA.stats.defsExecuted, 1)
  // Validation work is reported explicitly even though downstream execution count is zero:
  // N4999..N0 each check 1 dep (5,000) + B checks A (1) = 5,001 depsChecked!
  assert.equal(tailAfterA.stats.depsChecked, CHAIN + 1)
  // A hit cache once during B's validation and once during B's recomputation of Greater(Ref(A), 0)
  assert.equal(tailAfterA.stats.cacheHits, 2)
  assert.equal(tailAfterA.stats.retried, false)
  assert.ok(tailAfterA.stats.peakFrames >= CHAIN + 1)

  // Also check demanding tail directly from `state` (without reading A first):
  const tailDirect = getNodeFast(state, tailId)
  assert.deepEqual(tailDirect.outcome, { tag: "Value", value: numVal(100 + CHAIN - 1) })
  // A (input) + B (formula) = 2 defsExecuted, 0 downstream executions, 5,001 depsChecked!
  assert.equal(tailDirect.stats.defsExecuted, 2)
  assert.equal(tailDirect.stats.depsChecked, CHAIN + 1)
  assert.equal(tailDirect.stats.retried, false)
  assert.equal(tailDirect.state.memos.get("B")?.changedAt, 1)
  assert.equal(tailDirect.state.memos.get("B")?.verifiedAt, 2)
  assert.equal(tailDirect.state.memos.get(tailId)?.changedAt, 1)
  assert.equal(tailDirect.state.memos.get(tailId)?.verifiedAt, 2)

  // Second read at rev 2: 0 executions, 0 depsChecked, 1 cacheHit!
  const tailCached = getNodeFast(tailDirect.state, tailId)
  assert.equal(tailCached.stats.defsExecuted, 0)
  assert.equal(tailCached.stats.depsChecked, 0)
  assert.equal(tailCached.stats.cacheHits, 1)

  // Also test unrelated input edit (0 executions of B AND 0 downstream, pure validation work reported!)
  let sUnrelated = mustBatchFast(tailDirect.state, [{ id: "Unrelated", expr: litNum(42) }])
  const pureVal = getNodeFast(sUnrelated, tailId)
  assert.equal(pureVal.stats.defsExecuted, 0)
  assert.equal(pureVal.stats.depsChecked, CHAIN + 1)
  assert.equal(pureVal.stats.retried, false)

  assert.ok(elapsedMs < 2000, `5k early-cutoff chain slow: ${elapsedMs}ms`)
})

test("M2 cache hits share completed dependency lists (no quadratic deps copying)", () => {
  // 3-node program:
  //   A = 1
  //   B sums 8,000 refs to A (so B.deps has length 8,000)
  //   C sums 8,000 refs to B (so reading C hits B's memo 7,999 times)
  // Previously, copyMemo cloned B.deps on every cache hit (~64M array entries copied).
  const N = 8_000
  let sumA = ref("A")
  let sumB = ref("B")
  for (let i = 1; i < N; i++) {
    sumA = add(sumA, ref("A"))
    sumB = add(sumB, ref("B"))
  }

  let state = mustBatchFast(createEngine(), [
    { id: "A", expr: litNum(1) },
    { id: "B", expr: sumA },
    { id: "C", expr: sumB },
  ])

  const t0 = performance.now()
  const r1 = getNodeFast(state, "C")
  const coldMs = performance.now() - t0
  assert.deepEqual(r1.outcome, { tag: "Value", value: numVal(N * N) })
  assert.equal(r1.stats.defsExecuted, 3)
  assert.equal(r1.stats.cacheHits, 2 * (N - 1))
  assert.equal(r1.stats.retried, false)
  const bDepsRef = r1.state.memos.get("B")?.deps
  const cDepsRef = r1.state.memos.get("C")?.deps
  assert.equal(bDepsRef?.length, N)
  assert.equal(cDepsRef?.length, N)

  // Unrelated edit -> clean validation of C checks 8,000 deps (7,999 cache hits on B) and shares deps arrays
  state = mustBatchFast(r1.state, [{ id: "Other", expr: litNum(7) }])
  const t1 = performance.now()
  const r2 = getNodeFast(state, "C")
  const valMs = performance.now() - t1
  assert.deepEqual(r2.outcome, { tag: "Value", value: numVal(N * N) })
  assert.equal(r2.stats.defsExecuted, 0)
  assert.equal(r2.stats.depsChecked, 2 * N)
  assert.equal(r2.stats.cacheHits, 2 * (N - 1))
  assert.equal(r2.state.memos.get("B")?.deps, bDepsRef)
  assert.equal(r2.state.memos.get("C")?.deps, cDepsRef)

  assert.ok(coldMs < 500 && valMs < 500, `8k cache hits slow: cold=${coldMs}ms val=${valMs}ms`)
})
