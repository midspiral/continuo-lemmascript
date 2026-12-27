import test from "node:test"
import assert from "node:assert/strict"
import {
  MAX_REVISION,
  MAX_SAFE_INT,
  MIN_SAFE_INT,
  add,
  applyBatch,
  binOp,
  blankToZero,
  boolVal,
  clearCache,
  createEngine,
  div,
  emptyVal,
  eq,
  errVal,
  evalFromScratch,
  evalFromScratchDetail,
  getNode,
  greater,
  greaterEq,
  ifError,
  ifExpr,
  less,
  lessEq,
  lit,
  litBool,
  litEmpty,
  litErr,
  litNum,
  litStr,
  maxExpr,
  minExpr,
  mul,
  notEq,
  numVal,
  ref,
  resetProgram,
  strVal,
  sub,
  valueEq,
  type BatchUpdate,
  type BinOpKind,
  type Definition,
  type EngineState,
  type ErrorCode,
  type Expr,
  type NodeId,
  type Outcome,
  type Value,
} from "../src/index.js"

// ═══════════════════════════════════════════════════════════════════════════
// Independent Reference Oracle (written separately from `src/continuo.ts`)
// ═══════════════════════════════════════════════════════════════════════════

interface OracleResult {
  outcome: Outcome
  reads: NodeId[]
}

function oracleEvalExpr(
  expr: Expr,
  program: ReadonlyMap<NodeId, Definition>,
  active: ReadonlySet<NodeId>,
): OracleResult {
  switch (expr.tag) {
    case "Lit":
      return { outcome: { tag: "Value", value: expr.value }, reads: [] }
    case "Ref": {
      if (active.has(expr.id)) {
        return { outcome: { tag: "Cycle" }, reads: [expr.id] }
      }
      const def = program.get(expr.id)
      if (!def) {
        return { outcome: { tag: "Value", value: { tag: "Err", code: "REF" } }, reads: [expr.id] }
      }
      const nextActive = new Set(active)
      nextActive.add(expr.id)
      const inner = oracleEvalExpr(def.expr, program, nextActive)
      return { outcome: inner.outcome, reads: [expr.id] }
    }
    case "Add": {
      const l = oracleEvalExpr(expr.left, program, active)
      if (l.outcome.tag === "Cycle") return l
      if (l.outcome.value.tag === "Err") return l
      if (l.outcome.value.tag !== "Num") {
        return { outcome: { tag: "Value", value: { tag: "Err", code: "VALUE" } }, reads: l.reads }
      }
      const r = oracleEvalExpr(expr.right, program, active)
      const reads = [...l.reads, ...r.reads]
      if (r.outcome.tag === "Cycle") return { outcome: { tag: "Cycle" }, reads }
      if (r.outcome.value.tag === "Err") return { outcome: r.outcome, reads }
      if (r.outcome.value.tag !== "Num") {
        return { outcome: { tag: "Value", value: { tag: "Err", code: "VALUE" } }, reads }
      }
      const sum = BigInt(l.outcome.value.value) + BigInt(r.outcome.value.value)
      if (sum > BigInt(MAX_SAFE_INT) || sum < BigInt(MIN_SAFE_INT)) {
        return { outcome: { tag: "Value", value: { tag: "Err", code: "NUM" } }, reads }
      }
      return { outcome: { tag: "Value", value: { tag: "Num", value: Number(sum) } }, reads }
    }
    case "Greater": {
      const l = oracleEvalExpr(expr.left, program, active)
      if (l.outcome.tag === "Cycle") return l
      if (l.outcome.value.tag === "Err") return l
      if (l.outcome.value.tag !== "Num") {
        return { outcome: { tag: "Value", value: { tag: "Err", code: "VALUE" } }, reads: l.reads }
      }
      const r = oracleEvalExpr(expr.right, program, active)
      const reads = [...l.reads, ...r.reads]
      if (r.outcome.tag === "Cycle") return { outcome: { tag: "Cycle" }, reads }
      if (r.outcome.value.tag === "Err") return { outcome: r.outcome, reads }
      if (r.outcome.value.tag !== "Num") {
        return { outcome: { tag: "Value", value: { tag: "Err", code: "VALUE" } }, reads }
      }
      return {
        outcome: {
          tag: "Value",
          value: { tag: "Bool", value: l.outcome.value.value > r.outcome.value.value },
        },
        reads,
      }
    }
    case "If": {
      const t = oracleEvalExpr(expr.test, program, active)
      if (t.outcome.tag === "Cycle") return t
      if (t.outcome.value.tag === "Err") return t
      if (t.outcome.value.tag !== "Bool") {
        return { outcome: { tag: "Value", value: { tag: "Err", code: "VALUE" } }, reads: t.reads }
      }
      const branch = oracleEvalExpr(t.outcome.value.value ? expr.yes : expr.no, program, active)
      return { outcome: branch.outcome, reads: [...t.reads, ...branch.reads] }
    }
    case "IfError": {
      const first = oracleEvalExpr(expr.tryExpr, program, active)
      if (first.outcome.tag === "Cycle") return first
      if (first.outcome.value.tag === "Err") {
        const fb = oracleEvalExpr(expr.fallback, program, active)
        return { outcome: fb.outcome, reads: [...first.reads, ...fb.reads] }
      }
      return first
    }
    case "BlankToZero": {
      const inner = oracleEvalExpr(expr.inner, program, active)
      if (inner.outcome.tag === "Cycle") return inner
      if (inner.outcome.value.tag === "Empty") {
        return { outcome: { tag: "Value", value: { tag: "Num", value: 0 } }, reads: inner.reads }
      }
      return inner
    }
    case "BinOp": {
      const l = oracleEvalExpr(expr.left, program, active)
      if (l.outcome.tag === "Cycle") return l
      if (l.outcome.value.tag === "Err") return l
      const numericOnly = expr.op !== "Eq" && expr.op !== "NotEq"
      if (numericOnly && l.outcome.value.tag !== "Num") {
        return { outcome: { tag: "Value", value: { tag: "Err", code: "VALUE" } }, reads: l.reads }
      }
      const r = oracleEvalExpr(expr.right, program, active)
      const reads = [...l.reads, ...r.reads]
      if (r.outcome.tag === "Cycle") return { outcome: { tag: "Cycle" }, reads }
      if (r.outcome.value.tag === "Err") return { outcome: r.outcome, reads }
      const lv = l.outcome.value
      const rv = r.outcome.value
      if (expr.op === "Eq") {
        return { outcome: { tag: "Value", value: { tag: "Bool", value: valueEq(lv, rv) } }, reads }
      }
      if (expr.op === "NotEq") {
        return { outcome: { tag: "Value", value: { tag: "Bool", value: !valueEq(lv, rv) } }, reads }
      }
      if (lv.tag !== "Num" || rv.tag !== "Num") {
        return { outcome: { tag: "Value", value: { tag: "Err", code: "VALUE" } }, reads }
      }
      const a = BigInt(lv.value)
      const b = BigInt(rv.value)
      const lo = BigInt(MIN_SAFE_INT)
      const hi = BigInt(MAX_SAFE_INT)
      switch (expr.op) {
        case "Less":
          return { outcome: { tag: "Value", value: { tag: "Bool", value: a < b } }, reads }
        case "LessEq":
          return { outcome: { tag: "Value", value: { tag: "Bool", value: a <= b } }, reads }
        case "GreaterEq":
          return { outcome: { tag: "Value", value: { tag: "Bool", value: a >= b } }, reads }
        case "Min":
          return { outcome: { tag: "Value", value: { tag: "Num", value: Number(a <= b ? a : b) } }, reads }
        case "Max":
          return { outcome: { tag: "Value", value: { tag: "Num", value: Number(a >= b ? a : b) } }, reads }
        case "Sub": {
          const d = a - b
          if (d < lo || d > hi) return { outcome: { tag: "Value", value: { tag: "Err", code: "NUM" } }, reads }
          return { outcome: { tag: "Value", value: { tag: "Num", value: Number(d) } }, reads }
        }
        case "Mul": {
          const p = a * b
          if (p < lo || p > hi) return { outcome: { tag: "Value", value: { tag: "Err", code: "NUM" } }, reads }
          return { outcome: { tag: "Value", value: { tag: "Num", value: Number(p) } }, reads }
        }
        case "Div": {
          if (b === 0n) return { outcome: { tag: "Value", value: { tag: "Err", code: "DIV0" } }, reads }
          const q = a / b
          if (q < lo || q > hi) return { outcome: { tag: "Value", value: { tag: "Err", code: "NUM" } }, reads }
          return { outcome: { tag: "Value", value: { tag: "Num", value: Number(q) } }, reads }
        }
      }
    }
  }
}

function oracleEvalRoot(program: ReadonlyMap<NodeId, Definition>, root: NodeId): OracleResult {
  const def = program.get(root)
  if (!def) {
    return { outcome: { tag: "Value", value: { tag: "Err", code: "REF" } }, reads: [] }
  }
  return oracleEvalExpr(def.expr, program, new Set([root]))
}

function assertCacheInvariants(state: EngineState, label: string): void {
  for (const [id, memo] of state.memos) {
    assert.ok(state.program.has(id), `${label}: memo ${id} missing from program`)
    assert.ok(
      0 <= memo.changedAt && memo.changedAt <= memo.verifiedAt && memo.verifiedAt <= state.revision,
      `${label}: bad timestamps on ${id}: changedAt=${memo.changedAt}, verifiedAt=${memo.verifiedAt}, rev=${state.revision}`,
    )
    for (const dep of memo.deps) {
      assert.ok(state.program.has(dep), `${label}: dep ${dep} of ${id} not in program`)
      assert.ok(state.memos.has(dep), `${label}: dependency closure broken: dep ${dep} of ${id} missing from memos`)
    }
    if (memo.verifiedAt === state.revision) {
      const oracle = oracleEvalRoot(state.program, id)
      assert.deepEqual(
        { tag: "Value", value: memo.value },
        oracle.outcome,
        `${label}: verified memo ${id} disagrees with oracle`,
      )
      for (const dep of memo.deps) {
        assert.equal(
          state.memos.get(dep)!.verifiedAt,
          state.revision,
          `${label}: verified memo ${id} has unverified dep ${dep}`,
        )
      }
    }
  }
}

function mustBatch(state: EngineState, updates: BatchUpdate[]): EngineState {
  const res = applyBatch(state, updates)
  assert.equal(res.ok, true, `expected batch ok, got ${res.reason}`)
  return res.state
}

function permutations<T>(items: readonly T[]): T[][] {
  if (items.length <= 1) return [[...items]]
  const out: T[][] = []
  for (let i = 0; i < items.length; i++) {
    const head = items[i]
    const rest = [...items.slice(0, i), ...items.slice(i + 1)]
    for (const p of permutations(rest)) {
      out.push([head, ...p])
    }
  }
  return out
}

// ═══════════════════════════════════════════════════════════════════════════
// 1. Opening 5-Node Acceptance Example (DESIGN.md §1)
// ═══════════════════════════════════════════════════════════════════════════

const OPENING_EDITS: BatchUpdate[][] = [
  // Rev 1: Initial definitions
  [
    { id: "S", expr: litBool(true) },
    { id: "L", expr: litNum(7) },
    { id: "R", expr: litNum(7) },
    { id: "C", expr: ifExpr(ref("S"), ref("L"), ref("R")) },
    { id: "D", expr: ifError(ref("C"), litNum(99)) },
  ],
  // Rev 2: Set S to false
  [{ id: "S", expr: litBool(false) }],
  // Rev 3: Replace R with =D
  [{ id: "R", expr: ref("D") }],
  // Rev 4: Set S to true
  [{ id: "S", expr: litBool(true) }],
  // Rev 5: Set L to ordinary error DIV0
  [{ id: "L", expr: litErr("DIV0") }],
]

const EXPECTED_C_READS: NodeId[][] = [
  ["S", "L"],
  ["S", "R"],
  ["S", "R"],
  ["S", "L"],
  ["S", "L"],
]

const EXPECTED_D_OUTCOMES: Outcome[] = [
  { tag: "Value", value: numVal(7) },
  { tag: "Value", value: numVal(7) },
  { tag: "Cycle" },
  { tag: "Value", value: numVal(7) },
  { tag: "Value", value: numVal(99) },
]

test("opening 5-node example (D demanded only): outcomes, direct reads, early cutoff, and separate work counts", () => {
  let state = createEngine()

  // Rev 1: Initial definitions -> D = 7, C reads [S, L]
  state = mustBatch(state, OPENING_EDITS[0])
  assert.equal(state.revision, 1)
  const r1 = getNode(state, "D")
  state = r1.state
  assert.deepEqual(r1.outcome, EXPECTED_D_OUTCOMES[0])
  assert.deepEqual(state.memos.get("C")?.deps, EXPECTED_C_READS[0])
  assert.equal(state.memos.get("C")?.changedAt, 1)
  assert.equal(state.memos.get("D")?.changedAt, 1)
  assert.equal(r1.stats.retried, false)
  assertCacheInvariants(state, "opening-rev1")

  // Rev 2: S = false -> D = 7, C recomputed with deps [S, R] & changedAt = 1, D body NOT executed!
  state = mustBatch(state, OPENING_EDITS[1])
  assert.equal(state.revision, 2)
  const r2 = getNode(state, "D")
  state = r2.state
  assert.deepEqual(r2.outcome, EXPECTED_D_OUTCOMES[1])
  assert.deepEqual(state.memos.get("C"), {
    value: numVal(7),
    changedAt: 1,
    verifiedAt: 2,
    deps: ["S", "R"],
  })
  assert.deepEqual(state.memos.get("D"), {
    value: numVal(7),
    changedAt: 1,
    verifiedAt: 2,
    deps: ["C"],
  })
  // S (1) + R (1, unmemoized) + C (1) executed; D body was NOT executed!
  assert.equal(r2.stats.defsExecuted, 3)
  // D checked C (1), C checked S (1) -> depsChecked === 2 (distinct from defsExecuted)
  assert.equal(r2.stats.depsChecked, 2)
  assert.equal(r2.stats.retried, false)
  assertCacheInvariants(state, "opening-rev2")

  // Rev 3: R = D -> D = Cycle, retried, memos untouched (overlay discarded)
  state = mustBatch(state, OPENING_EDITS[2])
  assert.equal(state.revision, 3)
  const memosBeforeRev3Read = state.memos
  const r3 = getNode(state, "D")
  state = r3.state
  assert.deepEqual(r3.outcome, EXPECTED_D_OUTCOMES[2])
  assert.equal(r3.stats.retried, true)
  assert.equal(state.memos, memosBeforeRev3Read)
  assert.deepEqual(evalFromScratchDetail(state.program, "C").reads, EXPECTED_C_READS[2])
  assertCacheInvariants(state, "opening-rev3")

  // Rev 4: S = true -> D = 7 (cycle still exists in R, but not followed), C reads [S, L]
  state = mustBatch(state, OPENING_EDITS[3])
  assert.equal(state.revision, 4)
  const r4 = getNode(state, "D")
  state = r4.state
  assert.deepEqual(r4.outcome, EXPECTED_D_OUTCOMES[3])
  assert.deepEqual(state.memos.get("C")?.deps, EXPECTED_C_READS[3])
  assert.equal(state.memos.get("C")?.changedAt, 1)
  assert.equal(state.memos.get("D")?.changedAt, 1)
  assert.equal(r4.stats.retried, false)
  assertCacheInvariants(state, "opening-rev4")

  // Rev 5: L = Err(DIV0) -> D = 99 (ordinary error caught by IFERROR), C reads [S, L]
  state = mustBatch(state, OPENING_EDITS[4])
  assert.equal(state.revision, 5)
  const r5 = getNode(state, "D")
  state = r5.state
  assert.deepEqual(r5.outcome, EXPECTED_D_OUTCOMES[4])
  assert.deepEqual(state.memos.get("C")?.deps, EXPECTED_C_READS[4])
  assert.deepEqual(state.memos.get("C")?.value, errVal("DIV0"))
  assert.equal(state.memos.get("C")?.changedAt, 5)
  assert.equal(state.memos.get("D")?.changedAt, 5)
  assert.equal(r5.stats.retried, false)
  assertCacheInvariants(state, "opening-rev5")
})

test("opening 5-node example: all 120 permutations of [S, L, R, C, D] at every revision", () => {
  const roots: NodeId[] = ["S", "L", "R", "C", "D"]
  const perms: NodeId[][] = permutations(roots)
  assert.equal(perms.length, 120)

  // Mode A: run each of the 120 permutations across all 5 revisions
  for (let pIdx = 0; pIdx < perms.length; pIdx++) {
    const order = perms[pIdx]
    let state = createEngine()
    for (let revIdx = 0; revIdx < OPENING_EDITS.length; revIdx++) {
      state = mustBatch(state, OPENING_EDITS[revIdx])
      for (const root of order) {
        const res = getNode(state, root)
        state = res.state
        const expected = oracleEvalRoot(state.program, root)
        assert.deepEqual(
          res.outcome,
          expected.outcome,
          `perm #${pIdx} (${order.join(",")}) rev ${revIdx + 1} root ${root}`,
        )
        assert.deepEqual(res.outcome, evalFromScratch(state.program, root))
        if (root === "D") {
          assert.deepEqual(res.outcome, EXPECTED_D_OUTCOMES[revIdx])
        }
        if (root === "C" && res.outcome.tag === "Value") {
          assert.deepEqual(state.memos.get("C")?.deps, EXPECTED_C_READS[revIdx])
        }
        assertCacheInvariants(state, `perm-${pIdx}-rev-${revIdx + 1}-${root}`)
      }
    }
  }

  // Mode B: vary the permutation differently at every revision (120 rotating schedules)
  for (let start = 0; start < perms.length; start++) {
    let state = createEngine()
    for (let revIdx = 0; revIdx < OPENING_EDITS.length; revIdx++) {
      state = mustBatch(state, OPENING_EDITS[revIdx])
      const order: NodeId[] = perms[(start + revIdx * 17) % perms.length]
      for (const root of order) {
        const res = getNode(state, root)
        state = res.state
        assert.deepEqual(res.outcome, oracleEvalRoot(state.program, root).outcome)
        assertCacheInvariants(state, `rot-${start}-rev-${revIdx + 1}-${root}`)
      }
    }
  }
})

// ═══════════════════════════════════════════════════════════════════════════
// 2. Reference Semantics, Cycles, Cutoff & Structural Edge Cases (DESIGN.md §3, §8)
// ═══════════════════════════════════════════════════════════════════════════

test("reference semantics & cycle policy edge cases from DESIGN.md §3", () => {
  let state = createEngine()
  state = mustBatch(state, [
    // A = IF(FALSE, A, 1) -> 1 (self-reference in untaken branch)
    { id: "A", expr: ifExpr(litBool(false), ref("A"), litNum(1)) },
    // B = IFERROR(B, 99) -> Cycle (IFERROR does not catch Cycle)
    { id: "B", expr: ifError(ref("B"), litNum(99)) },
    // C = IFERROR(Err(DIV0), 99) -> 99
    { id: "C", expr: ifError(litErr("DIV0"), litNum(99)) },
    // D = Add(TRUE, Ref(D)) -> Err(VALUE) before reaching self-reference
    { id: "D", expr: add(litBool(true), ref("D")) },
    // E = Greater("hi", Ref(E)) -> Err(VALUE) before reaching self-reference
    { id: "E", expr: greater(litStr("hi"), ref("E")) },
    // F = Add(MAX_SAFE_INT, 1) -> Err(NUM) overflow
    { id: "F", expr: add(litNum(MAX_SAFE_INT), litNum(1)) },
    // G = Add(MIN_SAFE_INT, -1) -> Err(NUM) underflow
    { id: "G", expr: add(litNum(MIN_SAFE_INT), litNum(-1)) },
    // H = Add(MAX_SAFE_INT, 0) -> MAX_SAFE_INT
    { id: "H", expr: add(litNum(MAX_SAFE_INT), litNum(0)) },
  ])

  const cases: [NodeId, Outcome, NodeId[]][] = [
    ["A", { tag: "Value", value: numVal(1) }, []],
    ["B", { tag: "Cycle" }, ["B"]],
    ["C", { tag: "Value", value: numVal(99) }, []],
    ["D", { tag: "Value", value: errVal("VALUE") }, []],
    ["E", { tag: "Value", value: errVal("VALUE") }, []],
    ["F", { tag: "Value", value: errVal("NUM") }, []],
    ["G", { tag: "Value", value: errVal("NUM") }, []],
    ["H", { tag: "Value", value: numVal(MAX_SAFE_INT) }, []],
  ]

  for (const [id, expectedOutcome, expectedReads] of cases) {
    const res = getNode(state, id)
    state = res.state
    assert.deepEqual(res.outcome, expectedOutcome, `node ${id}`)
    assert.deepEqual(res.outcome, oracleEvalRoot(state.program, id).outcome)
    assert.deepEqual(evalFromScratchDetail(state.program, id).reads, expectedReads)
    assertCacheInvariants(state, `edge-${id}`)
  }
})

test("same-valued formula replacement preserves changedAt and enables downstream cutoff", () => {
  let state = createEngine()
  state = mustBatch(state, [
    { id: "A", expr: litNum(7) },
    { id: "B", expr: add(ref("A"), litNum(10)) },
  ])
  let r = getNode(state, "B")
  state = r.state
  assert.deepEqual(r.outcome, { tag: "Value", value: numVal(17) })
  assert.equal(state.memos.get("A")?.changedAt, 1)
  assert.equal(state.memos.get("B")?.changedAt, 1)

  // Replace A's formula with Add(3, 4) — still evaluates to 7!
  state = mustBatch(state, [{ id: "A", expr: add(litNum(3), litNum(4)) }])
  r = getNode(state, "B")
  state = r.state
  assert.deepEqual(r.outcome, { tag: "Value", value: numVal(17) })
  assert.equal(state.memos.get("A")?.changedAt, 1)
  assert.equal(state.memos.get("A")?.verifiedAt, 2)
  assert.equal(state.memos.get("B")?.changedAt, 1)
  assert.equal(state.memos.get("B")?.verifiedAt, 2)
  // A was executed once, B body was NOT executed!
  assert.equal(r.stats.defsExecuted, 1)
  assert.equal(r.stats.depsChecked, 1)
  assertCacheInvariants(state, "same-valued-formula-replacement")
})

test("diamond with shared input & repeated direct reads", () => {
  let state = createEngine()
  state = mustBatch(state, [
    { id: "X", expr: litNum(5) },
    { id: "L", expr: add(ref("X"), litNum(1)) },
    { id: "R", expr: add(ref("X"), litNum(2)) },
    { id: "Top", expr: add(ref("L"), ref("R")) },
    { id: "Double", expr: add(ref("X"), ref("X")) },
  ])
  let r = getNode(state, "Top")
  state = r.state
  assert.deepEqual(r.outcome, { tag: "Value", value: numVal(13) })
  // X was evaluated once, second read from R hit cache!
  assert.equal(r.stats.defsExecuted, 4)
  assert.equal(r.stats.cacheHits, 1)

  r = getNode(state, "Double")
  state = r.state
  assert.deepEqual(r.outcome, { tag: "Value", value: numVal(10) })
  // Repeated direct reads are preserved in execution order
  assert.deepEqual(state.memos.get("Double")?.deps, ["X", "X"])

  // Update X -> 10
  state = mustBatch(state, [{ id: "X", expr: litNum(10) }])
  r = getNode(state, "Top")
  state = r.state
  assert.deepEqual(r.outcome, { tag: "Value", value: numVal(23) })
  assert.deepEqual(r.outcome, oracleEvalRoot(state.program, "Top").outcome)
  assertCacheInvariants(state, "diamond")
})

test("cycle that disappears after an edit and stale-validation-cycle retry recovery", () => {
  // Construct a stale validation cycle that is NO LONGER cyclic in the current program:
  // Rev 1: A = Ref(B), B = Lit(1) -> A.deps = [B], B.deps = []
  // Rev 2: B = Ref(A), A = Lit(2) -> both edited, no cycle (A=2, B=2)
  // Even stronger stale-validation cycle:
  // Rev 1: A = Ref(B), B = Lit(1). Read A -> A:{v:1, ver:1, deps:[B]}, B:{v:1, ver:1, deps:[]}.
  // Rev 2: B = Ref(A). Do NOT edit A! Now B.editedAt=2, A.editedAt=1.
  //   If we edit A=Lit(9) at rev 3 WITHOUT reading at rev 2, or read B at rev 2 (Cycle), then edit A=Lit(9) at rev 3:
  let state = createEngine()
  state = mustBatch(state, [
    { id: "A", expr: ref("B") },
    { id: "B", expr: litNum(1) },
  ])
  state = getNode(state, "A").state
  assert.deepEqual(state.memos.get("A")?.deps, ["B"])

  // Rev 2: B = Ref(A) -> cycle A <-> B
  state = mustBatch(state, [{ id: "B", expr: ref("A") }])
  let r = getNode(state, "B")
  state = r.state
  assert.deepEqual(r.outcome, { tag: "Cycle" })
  assert.equal(r.stats.retried, true)
  // A and B memos from Rev 1 remain untouched
  assert.equal(state.memos.get("A")?.verifiedAt, 1)

  // Rev 3: Break cycle by setting A = 42 -> B must recover cleanly to 42!
  state = mustBatch(state, [{ id: "A", expr: litNum(42) }])
  r = getNode(state, "B")
  state = r.state
  assert.deepEqual(r.outcome, { tag: "Value", value: numVal(42) })
  assert.equal(r.stats.retried, false)
  assertCacheInvariants(state, "cycle-disappears")

  // Also test stale validation re-entry on a NON-cyclic current program!
  // Rev 1: X = Ref(Y), Y = Lit(1). Read X -> X.deps=[Y].
  // Rev 2: Y = IF(Z, Ref(X), Lit(7)), Z = false, X = Ref(Y) -> NOT cyclic!
  // Wait: if X was NOT edited at Rev 2, X validates Y, Y recomputes IF(false, Ref(X), 7) -> 7, no re-entry.
  // What if Y = IF(Z, Ref(X), Lit(7)) with Z=true was NEVER read, vs Y had old dep X?
  // Rev 1: P = Ref(Q), Q = Lit(1). Read P -> P.deps=[Q].
  // Rev 2: P = Lit(5), Q = Ref(P). Read Q -> Q=5, Q.deps=[P].
  // Rev 3: P = Ref(Q) (without editing Q! So Q still has old dep [P], and P now has expr Ref(Q)) -> genuine cycle.
  // Rev 4: Q = Lit(8) -> recovers to 8!
  let s2 = createEngine()
  s2 = mustBatch(s2, [
    { id: "P", expr: ref("Q") },
    { id: "Q", expr: litNum(1) },
  ])
  s2 = getNode(s2, "P").state
  s2 = mustBatch(s2, [
    { id: "P", expr: litNum(5) },
    { id: "Q", expr: ref("P") },
  ])
  s2 = getNode(s2, "Q").state
  assert.deepEqual(s2.memos.get("Q")?.deps, ["P"])
  // Rev 3: P = IF(F, Ref(Q), Lit(11)), F = false -> Q validates P, P recomputes 11 (not cyclic)
  s2 = mustBatch(s2, [
    { id: "F", expr: litBool(false) },
    { id: "P", expr: ifExpr(ref("F"), ref("Q"), litNum(11)) },
  ])
  const r2 = getNode(s2, "Q")
  s2 = r2.state
  assert.deepEqual(r2.outcome, { tag: "Value", value: numVal(11) })
  assertCacheInvariants(s2, "stale-swap-recovery")
})

test("unread stretch: 7 -> 8 -> 7 between reads preserves early cutoff without observing intermediate 8", () => {
  let state = createEngine()
  state = mustBatch(state, [
    { id: "A", expr: litNum(7) },
    { id: "B", expr: add(ref("A"), litNum(1)) },
    { id: "C", expr: add(ref("B"), litNum(10)) },
  ])
  state = getNode(state, "C").state
  assert.equal(state.memos.get("A")?.changedAt, 1)
  assert.equal(state.memos.get("C")?.changedAt, 1)

  // Long stretch of unread edits: 7 -> 8 -> 9 -> 10 -> 7
  for (const n of [8, 9, 10, 11, 12, 7]) {
    state = mustBatch(state, [{ id: "A", expr: litNum(n) }])
  }
  assert.equal(state.revision, 7)

  // Reading C recomputes A (backdates changedAt=1), leaves B and C bodies unexecuted!
  const r = getNode(state, "C")
  state = r.state
  assert.deepEqual(r.outcome, { tag: "Value", value: numVal(18) })
  assert.equal(state.memos.get("A")?.changedAt, 1)
  assert.equal(state.memos.get("A")?.verifiedAt, 7)
  assert.equal(state.memos.get("B")?.changedAt, 1)
  assert.equal(state.memos.get("B")?.verifiedAt, 7)
  assert.equal(state.memos.get("C")?.changedAt, 1)
  assert.equal(state.memos.get("C")?.verifiedAt, 7)
  assert.equal(r.stats.defsExecuted, 1)
  assert.equal(r.stats.depsChecked, 2)
  assertCacheInvariants(state, "unread-stretch-7-8-7")
})

test("value distinctness, adapter safe-int checks, batch rejections, and cache reset", () => {
  // Empty, 0, false, "" are all distinct
  const vals: Value[] = [emptyVal(), numVal(0), boolVal(false), strVal(""), errVal("VALUE"), errVal("DIV0")]
  for (let i = 0; i < vals.length; i++) {
    for (let j = 0; j < vals.length; j++) {
      assert.equal(valueEq(vals[i], vals[j]), i === j)
    }
  }

  // Adapter rejects non-safe numbers and normalizes -0 to 0
  assert.throws(() => numVal(NaN), RangeError)
  assert.throws(() => numVal(Infinity), RangeError)
  assert.throws(() => numVal(1.5), RangeError)
  assert.throws(() => numVal(MAX_SAFE_INT + 1), RangeError)
  const negZero = numVal(-0)
  assert.equal(negZero.tag, "Num")
  assert.equal(Object.is(negZero.value, 0), true)

  // Batch rejects undefined Ref without changing state or revision
  const s0 = createEngine()
  const badRef = applyBatch(s0, [{ id: "A", expr: ref("MISSING") }])
  assert.equal(badRef.ok, false)
  assert.equal(badRef.reason, "UNDEFINED_REF")
  assert.equal(badRef.state.revision, 0)

  // Batch rejects unsafe number
  const badNum = applyBatch(s0, [{ id: "A", expr: { tag: "Lit", value: { tag: "Num", value: MAX_SAFE_INT + 2 } } }])
  assert.equal(badNum.ok, false)
  assert.equal(badNum.reason, "UNSAFE_NUMBER")

  // Batch accepts mutually recursive definitions in one batch
  const mutual = applyBatch(s0, [
    { id: "A", expr: ref("B") },
    { id: "B", expr: ref("A") },
  ])
  assert.equal(mutual.ok, true)
  assert.deepEqual(getNode(mutual.state, "A").outcome, { tag: "Cycle" })

  // Revision overflow rejected before publishing
  const maxed = resetProgram([{ id: "A", expr: litNum(1) }], MAX_REVISION)
  assert.equal(maxed.ok, true)
  const overflow = applyBatch(maxed.state, [{ id: "A", expr: litNum(2) }])
  assert.equal(overflow.ok, false)
  assert.equal(overflow.reason, "REVISION_OVERFLOW")
  assert.equal(overflow.state.revision, MAX_REVISION)

  // clearCache clears memos wholesale while keeping program & revision
  let s1 = mustBatch(s0, [
    { id: "A", expr: litNum(1) },
    { id: "B", expr: ref("A") },
  ])
  s1 = getNode(s1, "B").state
  assert.equal(s1.memos.size, 2)
  const cleared = clearCache(s1)
  assert.equal(cleared.memos.size, 0)
  assert.equal(cleared.revision, s1.revision)
  assert.deepEqual(getNode(cleared, "B").outcome, { tag: "Value", value: numVal(1) })
})

test("verified BinOp operators: Sub, Mul, Div, comparisons, Min/Max, polymorphic Eq/NotEq, overflow, -0, short-circuit, and cutoff", () => {
  let state = createEngine()
  state = mustBatch(state, [
    { id: "Self", expr: ref("Self") },
    { id: "SubOk", expr: sub(litNum(10), litNum(25)) },
    { id: "SubUnder", expr: sub(litNum(MIN_SAFE_INT), litNum(1)) },
    { id: "SubOver", expr: sub(litNum(MAX_SAFE_INT), litNum(-1)) },
    { id: "SubZero", expr: sub(litNum(MIN_SAFE_INT), litNum(MIN_SAFE_INT)) },
    { id: "MulOk", expr: mul(litNum(-7), litNum(6)) },
    { id: "MulBoundaryOk", expr: mul(litNum(94906265), litNum(94906266)) },
    { id: "MulBoundaryOver", expr: mul(litNum(94906266), litNum(94906266)) },
    { id: "MulNegZero", expr: mul(litNum(-5), litNum(0)) },
    { id: "MulMaxNeg1", expr: mul(litNum(MAX_SAFE_INT), litNum(-1)) },
    { id: "DivPos", expr: div(litNum(7), litNum(2)) },
    { id: "DivNegL", expr: div(litNum(-7), litNum(2)) },
    { id: "DivNegR", expr: div(litNum(7), litNum(-2)) },
    { id: "DivNegBoth", expr: div(litNum(-7), litNum(-2)) },
    { id: "DivNegZero", expr: div(litNum(-1), litNum(2)) },
    { id: "DivZeroNum", expr: div(litNum(0), litNum(-5)) },
    { id: "DivByZero", expr: div(litNum(10), litNum(0)) },
    { id: "DivZeroByZero", expr: div(litNum(0), litNum(0)) },
    { id: "DivMinNeg1", expr: div(litNum(MIN_SAFE_INT), litNum(-1)) },
    { id: "LtTrue", expr: less(litNum(-2), litNum(3)) },
    { id: "LtEq", expr: less(litNum(3), litNum(3)) },
    { id: "LeEq", expr: lessEq(litNum(3), litNum(3)) },
    { id: "GeEq", expr: greaterEq(litNum(3), litNum(3)) },
    { id: "GeFalse", expr: greaterEq(litNum(2), litNum(3)) },
    { id: "MinVal", expr: minExpr(litNum(12), litNum(-4)) },
    { id: "MaxVal", expr: maxExpr(litNum(12), litNum(-4)) },
    { id: "EqNumBool", expr: eq(litNum(0), litBool(false)) },
    { id: "EqNumEmpty", expr: eq(litNum(0), litEmpty()) },
    { id: "EqStrSame", expr: eq(litStr("ok"), litStr("ok")) },
    { id: "EqEmptySame", expr: eq(litEmpty(), litEmpty()) },
    { id: "NotEqDiff", expr: notEq(litStr("a"), litStr("b")) },
    { id: "EqErrLeftShort", expr: eq(litErr("DIV0"), ref("Self")) },
    { id: "EqErrRight", expr: eq(litStr("ok"), litErr("NA")) },
    { id: "EqPolyCycle", expr: eq(litStr("ok"), ref("Self")) },
    { id: "NumBinOpShort", expr: sub(litBool(true), ref("Self")) },
    { id: "DivBinOpShort", expr: div(litStr("hi"), ref("Self")) },
    { id: "CapIn", expr: litNum(150) },
    { id: "CapClamped", expr: minExpr(ref("CapIn"), litNum(100)) },
    { id: "CapDownstream", expr: mul(ref("CapClamped"), litNum(2)) },
  ])

  const checks: [NodeId, Outcome, NodeId[]?][] = [
    ["SubOk", { tag: "Value", value: numVal(-15) }],
    ["SubUnder", { tag: "Value", value: errVal("NUM") }],
    ["SubOver", { tag: "Value", value: errVal("NUM") }],
    ["SubZero", { tag: "Value", value: numVal(0) }],
    ["MulOk", { tag: "Value", value: numVal(-42) }],
    ["MulBoundaryOk", { tag: "Value", value: numVal(9007199231156490) }],
    ["MulBoundaryOver", { tag: "Value", value: errVal("NUM") }],
    ["MulNegZero", { tag: "Value", value: numVal(0) }],
    ["MulMaxNeg1", { tag: "Value", value: numVal(MIN_SAFE_INT) }],
    ["DivPos", { tag: "Value", value: numVal(3) }],
    ["DivNegL", { tag: "Value", value: numVal(-3) }],
    ["DivNegR", { tag: "Value", value: numVal(-3) }],
    ["DivNegBoth", { tag: "Value", value: numVal(3) }],
    ["DivNegZero", { tag: "Value", value: numVal(0) }],
    ["DivZeroNum", { tag: "Value", value: numVal(0) }],
    ["DivByZero", { tag: "Value", value: errVal("DIV0") }],
    ["DivZeroByZero", { tag: "Value", value: errVal("DIV0") }],
    ["DivMinNeg1", { tag: "Value", value: numVal(MAX_SAFE_INT) }],
    ["LtTrue", { tag: "Value", value: boolVal(true) }],
    ["LtEq", { tag: "Value", value: boolVal(false) }],
    ["LeEq", { tag: "Value", value: boolVal(true) }],
    ["GeEq", { tag: "Value", value: boolVal(true) }],
    ["GeFalse", { tag: "Value", value: boolVal(false) }],
    ["MinVal", { tag: "Value", value: numVal(-4) }],
    ["MaxVal", { tag: "Value", value: numVal(12) }],
    ["EqNumBool", { tag: "Value", value: boolVal(false) }],
    ["EqNumEmpty", { tag: "Value", value: boolVal(false) }],
    ["EqStrSame", { tag: "Value", value: boolVal(true) }],
    ["EqEmptySame", { tag: "Value", value: boolVal(true) }],
    ["NotEqDiff", { tag: "Value", value: boolVal(true) }],
    ["EqErrLeftShort", { tag: "Value", value: errVal("DIV0") }, []],
    ["EqErrRight", { tag: "Value", value: errVal("NA") }],
    ["EqPolyCycle", { tag: "Cycle" }, ["Self"]],
    ["NumBinOpShort", { tag: "Value", value: errVal("VALUE") }, []],
    ["DivBinOpShort", { tag: "Value", value: errVal("VALUE") }, []],
  ]

  for (const [id, expected, expectedReads] of checks) {
    const res = getNode(state, id)
    state = res.state
    assert.deepEqual(res.outcome, expected, `BinOp node ${id}`)
    assert.deepEqual(res.outcome, oracleEvalRoot(state.program, id).outcome, `BinOp oracle ${id}`)
    if (res.outcome.tag === "Value" && res.outcome.value.tag === "Num" && res.outcome.value.value === 0) {
      assert.equal(Object.is(res.outcome.value.value, 0), true, `BinOp node ${id} must not produce -0`)
    }
    if (expectedReads !== undefined) {
      assert.deepEqual(evalFromScratchDetail(state.program, id).reads, expectedReads, `BinOp reads ${id}`)
    }
    assertCacheInvariants(state, `binop-${id}`)
  }

  // Early cutoff through Min: CapIn 150 -> 200 keeps CapClamped = 100, CapDownstream body not re-executed!
  state = getNode(state, "CapDownstream").state
  assert.equal(state.memos.get("CapDownstream")?.changedAt, 1)
  state = mustBatch(state, [{ id: "CapIn", expr: litNum(200) }])
  const cutoff = getNode(state, "CapDownstream")
  state = cutoff.state
  assert.deepEqual(cutoff.outcome, { tag: "Value", value: numVal(200) })
  assert.equal(state.memos.get("CapClamped")?.changedAt, 1)
  assert.equal(state.memos.get("CapDownstream")?.changedAt, 1)
  // CapIn + CapClamped executed (2), CapDownstream NOT executed!
  assert.equal(cutoff.stats.defsExecuted, 2)
  assert.equal(cutoff.stats.depsChecked, 2)
  assertCacheInvariants(state, "binop-early-cutoff")
})

// ═══════════════════════════════════════════════════════════════════════════
// 3. Seeded Differential Fuzzer Against Independent TypeScript Oracle (M1)
// ═══════════════════════════════════════════════════════════════════════════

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
    // Literal value
    const vRoll = rng() % 7
    if (vRoll === 0) return litNum((rng() % 9) - 3)
    if (vRoll === 1) return litBool((rng() & 1) === 0)
    if (vRoll === 2) return litStr(rng() % 2 === 0 ? "" : "x")
    if (vRoll === 3) return litEmpty()
    if (vRoll === 4) return litErr(ERROR_CODES[rng() % ERROR_CODES.length])
    if (vRoll === 5) return litNum(rng() % 2 === 0 ? MAX_SAFE_INT : MIN_SAFE_INT)
    return litNum(0)
  }
  if (roll <= 4) {
    return ref(nodeIds[rng() % nodeIds.length])
  }
  if (roll === 5) {
    return add(genExpr(rng, nodeIds, depth - 1), genExpr(rng, nodeIds, depth - 1))
  }
  if (roll === 6) {
    return greater(genExpr(rng, nodeIds, depth - 1), genExpr(rng, nodeIds, depth - 1))
  }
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

function runFuzzHistory(seed: number, steps: number): { edits: number; reads: number; cycles: number } {
  const rng = makeRng(seed)
  const nNodes = 4 + (rng() % 5) // 4..8 nodes
  const nodeIds: NodeId[] = Array.from({ length: nNodes }, (_, i) => `N${i}`)

  let state = createEngine()
  const initUpdates: BatchUpdate[] = nodeIds.map((id) => ({
    id,
    expr: genExpr(rng, nodeIds, 2),
  }))
  state = mustBatch(state, initUpdates)

  let edits = 1
  let reads = 0
  let cycles = 0

  for (let step = 0; step < steps; step++) {
    const actionRoll = rng() % 10
    if (actionRoll < 4) {
      // Batch edit of 1..3 nodes (including stretches of unread edits!)
      const batchLen = 1 + (rng() % 3)
      const updates: BatchUpdate[] = []
      for (let b = 0; b < batchLen; b++) {
        const target = nodeIds[rng() % nodeIds.length]
        // Occasionally replace with a same-valued equivalent expression
        if (rng() % 6 === 0) {
          const cur = oracleEvalRoot(state.program, target).outcome
          if (cur.tag === "Value") {
            updates.push({ id: target, expr: lit(cur.value) })
            continue
          }
        }
        updates.push({ id: target, expr: genExpr(rng, nodeIds, 2) })
      }
      state = mustBatch(state, updates)
      edits++
      assertCacheInvariants(state, `seed=${seed} step=${step} edit`)
    } else if (actionRoll === 9 && rng() % 4 === 0) {
      // Wholesale cache clear
      state = clearCache(state)
      assertCacheInvariants(state, `seed=${seed} step=${step} clear`)
    } else {
      // Read 1..3 random roots
      const nReads = 1 + (rng() % 3)
      for (let r = 0; r < nReads; r++) {
        const root = nodeIds[rng() % nodeIds.length]
        const beforeMemos = state.memos
        const res = getNode(state, root)
        state = res.state
        reads++

        const oracle = oracleEvalRoot(state.program, root)
        assert.deepEqual(
          res.outcome,
          oracle.outcome,
          `seed=${seed} step=${step} root=${root}: outcome mismatch`,
        )
        assert.deepEqual(
          res.outcome,
          evalFromScratch(state.program, root),
          `seed=${seed} step=${step} root=${root}: evalFromScratch mismatch`,
        )

        if (oracle.outcome.tag === "Cycle") {
          cycles++
          assert.equal(res.stats.retried, true, `seed=${seed} step=${step} root=${root}: cycle must retry`)
          assert.equal(state.memos, beforeMemos, `seed=${seed} step=${step} root=${root}: cycle must not publish memos`)
        } else {
          // If this root was recomputed (memo installed/updated at this rev with defsExecuted > 0
          // and was not previously verified at this rev), check its direct reads match oracle!
          const memo = state.memos.get(root)
          if (memo !== undefined && memo.verifiedAt === state.revision) {
            assert.deepEqual(
              memo.deps,
              oracle.reads,
              `seed=${seed} step=${step} root=${root}: memo.deps mismatch with oracle direct reads`,
            )
          }
        }
        assertCacheInvariants(state, `seed=${seed} step=${step} read=${root}`)
      }
    }
  }

  // Final sweep: verify every single root in two opposite query orders!
  let sFwd = state
  let sRev = state
  for (const id of nodeIds) {
    const r = getNode(sFwd, id)
    sFwd = r.state
    assert.deepEqual(r.outcome, oracleEvalRoot(state.program, id).outcome)
  }
  for (let i = nodeIds.length - 1; i >= 0; i--) {
    const id = nodeIds[i]
    const r = getNode(sRev, id)
    sRev = r.state
    assert.deepEqual(r.outcome, oracleEvalRoot(state.program, id).outcome)
  }

  return { edits, reads, cycles }
}

test("differential oracle fuzzer: 250 seeded histories (5,000+ edits/reads, unread stretches, cycles, direct reads)", () => {
  let totalEdits = 0
  let totalReads = 0
  let totalCycles = 0

  for (let seed = 1; seed <= 250; seed++) {
    const { edits, reads, cycles } = runFuzzHistory(seed, 30)
    totalEdits += edits
    totalReads += reads
    totalCycles += cycles
  }

  assert.ok(totalEdits > 2000, `expected >2000 edits, got ${totalEdits}`)
  assert.ok(totalReads > 4000, `expected >4000 reads, got ${totalReads}`)
  assert.ok(totalCycles > 200, `expected >200 cycles exercised, got ${totalCycles}`)
})
