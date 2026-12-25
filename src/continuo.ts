//@ backend dafny

/**
 * Verified Incremental Computation Core (`continuo-lemmascript` M1).
 *
 * Implements the reference semantics (`evalFromScratch`) and Salsa-style
 * revision-stamped pull evaluator (`getNode`) with:
 *   - Early-cutoff backdating (`changedAt` preserved on equal values)
 *   - Ordered dynamic dependency recording (`deps`)
 *   - Private staged overlay discarded on active re-entry
 *   - Conservative single retry from scratch on re-entry (`Cycle` uncatchable)
 *   - Stable node identities, dependency-closed cache, wholesale cache clear
 *
 * Mechanized proofs in `proofs/continuo_laws.dfy` establish:
 *   getNode(state, k).outcome == evalFromScratch(state.program, k)
 * for all reachable states, valid roots, and query orders (zero axioms).
 */

export type NodeId = string
export type Revision = number

export const MAX_SAFE_INT = 9007199254740991
export const MIN_SAFE_INT = -9007199254740991
export const MAX_REVISION = 9007199254740991

export type ErrorCode = "DIV0" | "VALUE" | "REF" | "NUM" | "NAME" | "NA"

export type Value =
  | { tag: "Num"; value: number }
  | { tag: "Bool"; value: boolean }
  | { tag: "Str"; value: string }
  | { tag: "Empty" }
  | { tag: "Err"; code: ErrorCode }

export type Outcome =
  | { tag: "Value"; value: Value }
  | { tag: "Cycle" }

export type Expr =
  | { tag: "Lit"; value: Value }
  | { tag: "Ref"; id: NodeId }
  | { tag: "Add"; left: Expr; right: Expr }
  | { tag: "Greater"; left: Expr; right: Expr }
  | { tag: "If"; test: Expr; yes: Expr; no: Expr }
  | { tag: "IfError"; tryExpr: Expr; fallback: Expr }

export interface Definition {
  readonly expr: Expr
  readonly editedAt: Revision
}

export interface Memo {
  readonly value: Value
  readonly changedAt: Revision
  readonly verifiedAt: Revision
  readonly deps: NodeId[]
}

export type Program = ReadonlyMap<NodeId, Definition>
export type MemoMap = ReadonlyMap<NodeId, Memo>

export interface EngineState {
  readonly program: ReadonlyMap<NodeId, Definition>
  readonly memos: ReadonlyMap<NodeId, Memo>
  readonly revision: Revision
}

export interface BatchUpdate {
  readonly id: NodeId
  readonly expr: Expr
}

export type BatchRejectReason =
  | "NONE"
  | "REVISION_OVERFLOW"
  | "UNDEFINED_REF"
  | "UNSAFE_NUMBER"

export interface BatchResult {
  readonly ok: boolean
  readonly reason: BatchRejectReason
  readonly state: EngineState
}

export interface ReadStats {
  readonly defsExecuted: number
  readonly depsChecked: number
  readonly cacheHits: number
  readonly retried: boolean
}

export interface GetResult {
  readonly outcome: Outcome
  readonly state: EngineState
  readonly stats: ReadStats
}

export interface RefEvalResult {
  readonly outcome: Outcome
  readonly reads: NodeId[]
}

type NodeIncResult =
  | { tag: "Ok"; memo: Memo; staged: ReadonlyMap<NodeId, Memo>; stats: ReadStats }
  | { tag: "Abort" }

type ValidateIncResult =
  | { tag: "Clean"; staged: ReadonlyMap<NodeId, Memo>; stats: ReadStats }
  | { tag: "Dirty"; staged: ReadonlyMap<NodeId, Memo>; stats: ReadStats }
  | { tag: "Abort" }

type ExprIncResult =
  | { tag: "Ok"; value: Value; reads: NodeId[]; staged: ReadonlyMap<NodeId, Memo>; stats: ReadStats }
  | { tag: "Abort" }

// ═══════════════════════════════════════════════════════════════
// Part 1: Values, Safe Integer Arithmetic & Well-Formedness
// ═══════════════════════════════════════════════════════════════

//@ pure
export function isSafeInt(n: number): boolean {
  //@ verify
  return MIN_SAFE_INT <= n && n <= MAX_SAFE_INT
}

//@ pure
export function valueEq(a: Value, b: Value): boolean {
  //@ verify
  //@ ensures \result <==> a === b
  if (a.tag === "Num" && b.tag === "Num") return a.value === b.value
  if (a.tag === "Bool" && b.tag === "Bool") return a.value === b.value
  if (a.tag === "Str" && b.tag === "Str") return a.value === b.value
  if (a.tag === "Empty" && b.tag === "Empty") return true
  if (a.tag === "Err" && b.tag === "Err") return a.code === b.code
  return false
}

//@ pure
export function checkedAdd(a: number, b: number): Value {
  //@ verify
  //@ requires isSafeInt(a) && isSafeInt(b)
  if (b > 0 && a > MAX_SAFE_INT - b) {
    return { tag: "Err", code: "NUM" }
  }
  if (b < 0 && a < MIN_SAFE_INT - b) {
    return { tag: "Err", code: "NUM" }
  }
  return { tag: "Num", value: a + b }
}

//@ pure
export function exprNumsSafe(expr: Expr): boolean {
  //@ verify
  if (expr.tag === "Lit") {
    if (expr.value.tag === "Num") {
      return isSafeInt(expr.value.value)
    }
    return true
  }
  if (expr.tag === "Ref") return true
  if (expr.tag === "Add") return exprNumsSafe(expr.left) && exprNumsSafe(expr.right)
  if (expr.tag === "Greater") return exprNumsSafe(expr.left) && exprNumsSafe(expr.right)
  if (expr.tag === "If") {
    return exprNumsSafe(expr.test) && exprNumsSafe(expr.yes) && exprNumsSafe(expr.no)
  }
  return exprNumsSafe(expr.tryExpr) && exprNumsSafe(expr.fallback)
}

//@ pure
export function exprRefsDefined(expr: Expr, program: ReadonlyMap<NodeId, Definition>): boolean {
  //@ verify
  if (expr.tag === "Lit") return true
  if (expr.tag === "Ref") return program.has(expr.id)
  if (expr.tag === "Add") {
    return exprRefsDefined(expr.left, program) && exprRefsDefined(expr.right, program)
  }
  if (expr.tag === "Greater") {
    return exprRefsDefined(expr.left, program) && exprRefsDefined(expr.right, program)
  }
  if (expr.tag === "If") {
    return (
      exprRefsDefined(expr.test, program) &&
      exprRefsDefined(expr.yes, program) &&
      exprRefsDefined(expr.no, program)
    )
  }
  return exprRefsDefined(expr.tryExpr, program) && exprRefsDefined(expr.fallback, program)
}

//@ pure
export function defRefsDefinedAt(
  program: ReadonlyMap<NodeId, Definition>,
  k: NodeId,
): boolean {
  //@ verify
  const d = program.get(k)
  if (d === undefined) return true
  return exprRefsDefined(d.expr, program)
}

//@ pure
//@ inline-ensures
export function depsAllInProgram(
  deps: NodeId[],
  idx: number,
  program: ReadonlyMap<NodeId, Definition>,
): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= deps.length
  //@ ensures \result <==> forall(j: number, idx <= j && j < deps.length ==> program.has(deps[j]))
  //@ decreases deps.length - idx
  if (idx === deps.length) return true
  return program.has(deps[idx]) && depsAllInProgram(deps, idx + 1, program)
}

//@ pure
export function memoDepsInProgramAt(
  staged: ReadonlyMap<NodeId, Memo>,
  k: NodeId,
  program: ReadonlyMap<NodeId, Definition>,
): boolean {
  //@ verify
  const m = staged.get(k)
  if (m === undefined) return true
  return depsAllInProgram(m.deps, 0, program)
}

//@ pure
export function zeroStats(): ReadStats {
  //@ verify
  return { defsExecuted: 0, depsChecked: 0, cacheHits: 0, retried: false }
}

//@ pure
export function addStats(a: ReadStats, b: ReadStats): ReadStats {
  //@ verify
  return {
    defsExecuted: a.defsExecuted + b.defsExecuted,
    depsChecked: a.depsChecked + b.depsChecked,
    cacheHits: a.cacheHits + b.cacheHits,
    retried: a.retried || b.retried,
  }
}

// ═══════════════════════════════════════════════════════════════
// Part 2: Reference Semantics (`evalFromScratch`)
// ═══════════════════════════════════════════════════════════════

//@ pure
export function evalExprRef(
  remaining: number,
  expr: Expr,
  program: ReadonlyMap<NodeId, Definition>,
  active: ReadonlySet<NodeId>,
): RefEvalResult {
  //@ verify
  //@ requires remaining >= 0
  if (expr.tag === "Lit") {
    return { outcome: { tag: "Value", value: expr.value }, reads: [] }
  }
  if (expr.tag === "Ref") {
    if (active.has(expr.id) || remaining === 0) {
      return { outcome: { tag: "Cycle" }, reads: [expr.id] }
    }
    const def = program.get(expr.id)
    if (def === undefined) {
      return { outcome: { tag: "Value", value: { tag: "Err", code: "REF" } }, reads: [expr.id] }
    }
    const nextActive = new Set(active).add(expr.id)
    const inner = evalExprRef(remaining - 1, def.expr, program, nextActive)
    return { outcome: inner.outcome, reads: [expr.id] }
  }
  if (expr.tag === "Add") {
    const l = evalExprRef(remaining, expr.left, program, active)
    if (l.outcome.tag === "Cycle") return l
    if (l.outcome.value.tag === "Err") return l
    if (l.outcome.value.tag !== "Num") {
      return { outcome: { tag: "Value", value: { tag: "Err", code: "VALUE" } }, reads: l.reads }
    }
    const na = l.outcome.value.value
    const r = evalExprRef(remaining, expr.right, program, active)
    const combinedReads = [...l.reads, ...r.reads]
    if (r.outcome.tag === "Cycle") {
      return { outcome: { tag: "Cycle" }, reads: combinedReads }
    }
    if (r.outcome.value.tag === "Err") {
      return { outcome: r.outcome, reads: combinedReads }
    }
    if (r.outcome.value.tag !== "Num") {
      return {
        outcome: { tag: "Value", value: { tag: "Err", code: "VALUE" } },
        reads: combinedReads,
      }
    }
    const nb = r.outcome.value.value
    if (!isSafeInt(na) || !isSafeInt(nb)) {
      return {
        outcome: { tag: "Value", value: { tag: "Err", code: "NUM" } },
        reads: combinedReads,
      }
    }
    return { outcome: { tag: "Value", value: checkedAdd(na, nb) }, reads: combinedReads }
  }
  if (expr.tag === "Greater") {
    const l = evalExprRef(remaining, expr.left, program, active)
    if (l.outcome.tag === "Cycle") return l
    if (l.outcome.value.tag === "Err") return l
    if (l.outcome.value.tag !== "Num") {
      return { outcome: { tag: "Value", value: { tag: "Err", code: "VALUE" } }, reads: l.reads }
    }
    const na = l.outcome.value.value
    const r = evalExprRef(remaining, expr.right, program, active)
    const combinedReads = [...l.reads, ...r.reads]
    if (r.outcome.tag === "Cycle") {
      return { outcome: { tag: "Cycle" }, reads: combinedReads }
    }
    if (r.outcome.value.tag === "Err") {
      return { outcome: r.outcome, reads: combinedReads }
    }
    if (r.outcome.value.tag !== "Num") {
      return {
        outcome: { tag: "Value", value: { tag: "Err", code: "VALUE" } },
        reads: combinedReads,
      }
    }
    return {
      outcome: { tag: "Value", value: { tag: "Bool", value: na > r.outcome.value.value } },
      reads: combinedReads,
    }
  }
  if (expr.tag === "If") {
    const t = evalExprRef(remaining, expr.test, program, active)
    if (t.outcome.tag === "Cycle") return t
    if (t.outcome.value.tag === "Err") return t
    if (t.outcome.value.tag !== "Bool") {
      return { outcome: { tag: "Value", value: { tag: "Err", code: "VALUE" } }, reads: t.reads }
    }
    const branch = t.outcome.value.value
      ? evalExprRef(remaining, expr.yes, program, active)
      : evalExprRef(remaining, expr.no, program, active)
    return { outcome: branch.outcome, reads: [...t.reads, ...branch.reads] }
  }
  // IfError: catches ordinary Err only; strictly propagates Cycle
  const first = evalExprRef(remaining, expr.tryExpr, program, active)
  if (first.outcome.tag === "Cycle") return first
  if (first.outcome.value.tag === "Err") {
    const fb = evalExprRef(remaining, expr.fallback, program, active)
    return { outcome: fb.outcome, reads: [...first.reads, ...fb.reads] }
  }
  return first
}

//@ pure
export function evalFromScratchDetail(
  program: ReadonlyMap<NodeId, Definition>,
  root: NodeId,
): RefEvalResult {
  //@ verify
  const def = program.get(root)
  if (def === undefined || program.size === 0) {
    return { outcome: { tag: "Value", value: { tag: "Err", code: "REF" } }, reads: [] }
  }
  const active = new Set<NodeId>().add(root)
  return evalExprRef(program.size - 1, def.expr, program, active)
}

//@ pure
export function evalFromScratch(
  program: ReadonlyMap<NodeId, Definition>,
  root: NodeId,
): Outcome {
  //@ verify
  return evalFromScratchDetail(program, root).outcome
}

// ═══════════════════════════════════════════════════════════════
// Part 3: Program Updates & Cache Epoch Management
// ═══════════════════════════════════════════════════════════════

//@ pure
export function createEngine(): EngineState {
  //@ verify
  return {
    program: new Map<NodeId, Definition>(),
    memos: new Map<NodeId, Memo>(),
    revision: 0,
  }
}

//@ pure
export function clearCache(state: EngineState): EngineState {
  //@ verify
  return {
    program: state.program,
    memos: new Map<NodeId, Memo>(),
    revision: state.revision,
  }
}

//@ pure
function updatesNumsSafe(updates: BatchUpdate[], idx: number): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= updates.length
  //@ decreases updates.length - idx
  if (idx === updates.length) return true
  return exprNumsSafe(updates[idx].expr) && updatesNumsSafe(updates, idx + 1)
}

//@ pure
function installUpdates(
  program: ReadonlyMap<NodeId, Definition>,
  updates: BatchUpdate[],
  idx: number,
  rev: Revision,
): ReadonlyMap<NodeId, Definition> {
  //@ verify
  //@ requires 0 <= idx && idx <= updates.length
  //@ decreases updates.length - idx
  if (idx === updates.length) return program
  const u = updates[idx]
  const next = new Map(program).set(u.id, { expr: u.expr, editedAt: rev })
  return installUpdates(next, updates, idx + 1, rev)
}

//@ pure
function updatesRefsDefined(
  updates: BatchUpdate[],
  idx: number,
  program: ReadonlyMap<NodeId, Definition>,
): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= updates.length
  //@ decreases updates.length - idx
  if (idx === updates.length) return true
  return (
    exprRefsDefined(updates[idx].expr, program) && updatesRefsDefined(updates, idx + 1, program)
  )
}

//@ pure
export function applyBatch(state: EngineState, updates: BatchUpdate[]): BatchResult {
  //@ verify
  if (state.revision >= MAX_REVISION) {
    return { ok: false, reason: "REVISION_OVERFLOW", state }
  }
  if (!updatesNumsSafe(updates, 0)) {
    return { ok: false, reason: "UNSAFE_NUMBER", state }
  }
  const nextRev = state.revision + 1
  const nextProgram = installUpdates(state.program, updates, 0, nextRev)
  if (!updatesRefsDefined(updates, 0, nextProgram)) {
    return { ok: false, reason: "UNDEFINED_REF", state }
  }
  return {
    ok: true,
    reason: "NONE",
    state: {
      program: nextProgram,
      memos: state.memos,
      revision: nextRev,
    },
  }
}

//@ pure
export function resetProgram(updates: BatchUpdate[], rev: Revision): BatchResult {
  //@ verify
  //@ requires 0 <= rev && rev <= MAX_REVISION
  const empty: EngineState = {
    program: new Map<NodeId, Definition>(),
    memos: new Map<NodeId, Memo>(),
    revision: rev,
  }
  if (!updatesNumsSafe(updates, 0)) {
    return { ok: false, reason: "UNSAFE_NUMBER", state: empty }
  }
  const nextProgram = installUpdates(empty.program, updates, 0, rev)
  if (!updatesRefsDefined(updates, 0, nextProgram)) {
    return { ok: false, reason: "UNDEFINED_REF", state: empty }
  }
  return {
    ok: true,
    reason: "NONE",
    state: {
      program: nextProgram,
      memos: new Map<NodeId, Memo>(),
      revision: rev,
    },
  }
}

// ═══════════════════════════════════════════════════════════════
// Part 4: Salsa Revision-Stamped Pull with Staged Overlay & Retry
// ═══════════════════════════════════════════════════════════════

//@ pure
function readNodeInc(
  rank: number,
  id: NodeId,
  program: ReadonlyMap<NodeId, Definition>,
  rev: Revision,
  staged: ReadonlyMap<NodeId, Memo>,
  active: ReadonlySet<NodeId>,
): NodeIncResult {
  //@ verify
  //@ requires rank >= 0
  if (active.has(id)) {
    return { tag: "Abort" }
  }
  const existing = staged.get(id)
  if (existing !== undefined && existing.verifiedAt === rev) {
    return {
      tag: "Ok",
      memo: existing,
      staged,
      stats: { defsExecuted: 0, depsChecked: 0, cacheHits: 1, retried: false },
    }
  }
  if (rank < 2) {
    return { tag: "Abort" }
  }
  const def = program.get(id)
  if (def === undefined) {
    return { tag: "Abort" }
  }
  const nextActive = new Set(active).add(id)
  const childRank = rank - 1
  if (existing !== undefined) {
    if (def.editedAt <= existing.verifiedAt) {
      const vres = validateDepsInc(
        childRank,
        existing.deps.length,
        existing.deps,
        0,
        existing.verifiedAt,
        program,
        rev,
        staged,
        nextActive,
      )
      if (vres.tag === "Abort") {
        return { tag: "Abort" }
      }
      if (vres.tag === "Clean") {
        const updatedMemo: Memo = {
          value: existing.value,
          changedAt: existing.changedAt,
          verifiedAt: rev,
          deps: existing.deps,
        }
        const nextStaged = new Map(vres.staged).set(id, updatedMemo)
        return { tag: "Ok", memo: updatedMemo, staged: nextStaged, stats: vres.stats }
      }
      const eres = evalExprInc(childRank, def.expr, program, rev, vres.staged, nextActive)
      if (eres.tag === "Abort") {
        return { tag: "Abort" }
      }
      const sameVal = valueEq(eres.value, existing.value)
      const newMemo: Memo = {
        value: eres.value,
        changedAt: sameVal ? existing.changedAt : rev,
        verifiedAt: rev,
        deps: eres.reads,
      }
      const nextStaged = new Map(eres.staged).set(id, newMemo)
      const execStat: ReadStats = { defsExecuted: 1, depsChecked: 0, cacheHits: 0, retried: false }
      return {
        tag: "Ok",
        memo: newMemo,
        staged: nextStaged,
        stats: addStats(addStats(vres.stats, eres.stats), execStat),
      }
    }
    const eres = evalExprInc(childRank, def.expr, program, rev, staged, nextActive)
    if (eres.tag === "Abort") {
      return { tag: "Abort" }
    }
    const sameVal = valueEq(eres.value, existing.value)
    const newMemo: Memo = {
      value: eres.value,
      changedAt: sameVal ? existing.changedAt : rev,
      verifiedAt: rev,
      deps: eres.reads,
    }
    const nextStaged = new Map(eres.staged).set(id, newMemo)
    const execStat: ReadStats = { defsExecuted: 1, depsChecked: 0, cacheHits: 0, retried: false }
    return {
      tag: "Ok",
      memo: newMemo,
      staged: nextStaged,
      stats: addStats(eres.stats, execStat),
    }
  }
  const eres = evalExprInc(childRank, def.expr, program, rev, staged, nextActive)
  if (eres.tag === "Abort") {
    return { tag: "Abort" }
  }
  const newMemo: Memo = {
    value: eres.value,
    changedAt: rev,
    verifiedAt: rev,
    deps: eres.reads,
  }
  const nextStaged = new Map(eres.staged).set(id, newMemo)
  const execStat: ReadStats = { defsExecuted: 1, depsChecked: 0, cacheHits: 0, retried: false }
  return {
    tag: "Ok",
    memo: newMemo,
    staged: nextStaged,
    stats: addStats(eres.stats, execStat),
  }
}

//@ pure
function validateDepsInc(
  rank: number,
  remainingDeps: number,
  deps: NodeId[],
  idx: number,
  parentVerifiedAt: Revision,
  program: ReadonlyMap<NodeId, Definition>,
  rev: Revision,
  staged: ReadonlyMap<NodeId, Memo>,
  active: ReadonlySet<NodeId>,
): ValidateIncResult {
  //@ verify
  //@ requires rank >= 1
  //@ requires 0 <= idx && idx <= deps.length
  //@ requires remainingDeps === deps.length - idx
  if (idx === deps.length) {
    return { tag: "Clean", staged, stats: zeroStats() }
  }
  const childId = deps[idx]
  const childRes = readNodeInc(rank - 1, childId, program, rev, staged, active)
  if (childRes.tag === "Abort") {
    return { tag: "Abort" }
  }
  const checkStat: ReadStats = { defsExecuted: 0, depsChecked: 1, cacheHits: 0, retried: false }
  const stepStats = addStats(childRes.stats, checkStat)
  if (childRes.memo.changedAt > parentVerifiedAt) {
    return { tag: "Dirty", staged: childRes.staged, stats: stepStats }
  }
  const rest = validateDepsInc(
    rank,
    remainingDeps - 1,
    deps,
    idx + 1,
    parentVerifiedAt,
    program,
    rev,
    childRes.staged,
    active,
  )
  if (rest.tag === "Abort") {
    return { tag: "Abort" }
  }
  if (rest.tag === "Clean") {
    return { tag: "Clean", staged: rest.staged, stats: addStats(stepStats, rest.stats) }
  }
  return { tag: "Dirty", staged: rest.staged, stats: addStats(stepStats, rest.stats) }
}

//@ pure
function evalExprInc(
  rank: number,
  expr: Expr,
  program: ReadonlyMap<NodeId, Definition>,
  rev: Revision,
  staged: ReadonlyMap<NodeId, Memo>,
  active: ReadonlySet<NodeId>,
): ExprIncResult {
  //@ verify
  //@ requires rank >= 1
  if (expr.tag === "Lit") {
    return { tag: "Ok", value: expr.value, reads: [], staged, stats: zeroStats() }
  }
  if (expr.tag === "Ref") {
    const child = readNodeInc(rank - 1, expr.id, program, rev, staged, active)
    if (child.tag === "Abort") {
      return { tag: "Abort" }
    }
    return {
      tag: "Ok",
      value: child.memo.value,
      reads: [expr.id],
      staged: child.staged,
      stats: child.stats,
    }
  }
  if (expr.tag === "Add") {
    const l = evalExprInc(rank, expr.left, program, rev, staged, active)
    if (l.tag === "Abort") return { tag: "Abort" }
    if (l.value.tag === "Err") return l
    if (l.value.tag !== "Num") {
      return {
        tag: "Ok",
        value: { tag: "Err", code: "VALUE" },
        reads: l.reads,
        staged: l.staged,
        stats: l.stats,
      }
    }
    const na = l.value.value
    const r = evalExprInc(rank, expr.right, program, rev, l.staged, active)
    if (r.tag === "Abort") return { tag: "Abort" }
    const reads = [...l.reads, ...r.reads]
    const stats = addStats(l.stats, r.stats)
    if (r.value.tag === "Err") {
      return { tag: "Ok", value: r.value, reads, staged: r.staged, stats }
    }
    if (r.value.tag !== "Num") {
      return {
        tag: "Ok",
        value: { tag: "Err", code: "VALUE" },
        reads,
        staged: r.staged,
        stats,
      }
    }
    const nb = r.value.value
    if (!isSafeInt(na) || !isSafeInt(nb)) {
      return {
        tag: "Ok",
        value: { tag: "Err", code: "NUM" },
        reads,
        staged: r.staged,
        stats,
      }
    }
    return { tag: "Ok", value: checkedAdd(na, nb), reads, staged: r.staged, stats }
  }
  if (expr.tag === "Greater") {
    const l = evalExprInc(rank, expr.left, program, rev, staged, active)
    if (l.tag === "Abort") return { tag: "Abort" }
    if (l.value.tag === "Err") return l
    if (l.value.tag !== "Num") {
      return {
        tag: "Ok",
        value: { tag: "Err", code: "VALUE" },
        reads: l.reads,
        staged: l.staged,
        stats: l.stats,
      }
    }
    const na = l.value.value
    const r = evalExprInc(rank, expr.right, program, rev, l.staged, active)
    if (r.tag === "Abort") return { tag: "Abort" }
    const reads = [...l.reads, ...r.reads]
    const stats = addStats(l.stats, r.stats)
    if (r.value.tag === "Err") {
      return { tag: "Ok", value: r.value, reads, staged: r.staged, stats }
    }
    if (r.value.tag !== "Num") {
      return {
        tag: "Ok",
        value: { tag: "Err", code: "VALUE" },
        reads,
        staged: r.staged,
        stats,
      }
    }
    return {
      tag: "Ok",
      value: { tag: "Bool", value: na > r.value.value },
      reads,
      staged: r.staged,
      stats,
    }
  }
  if (expr.tag === "If") {
    const t = evalExprInc(rank, expr.test, program, rev, staged, active)
    if (t.tag === "Abort") return { tag: "Abort" }
    if (t.value.tag === "Err") return t
    if (t.value.tag !== "Bool") {
      return {
        tag: "Ok",
        value: { tag: "Err", code: "VALUE" },
        reads: t.reads,
        staged: t.staged,
        stats: t.stats,
      }
    }
    const branch = t.value.value
      ? evalExprInc(rank, expr.yes, program, rev, t.staged, active)
      : evalExprInc(rank, expr.no, program, rev, t.staged, active)
    if (branch.tag === "Abort") return { tag: "Abort" }
    return {
      tag: "Ok",
      value: branch.value,
      reads: [...t.reads, ...branch.reads],
      staged: branch.staged,
      stats: addStats(t.stats, branch.stats),
    }
  }
  // IfError: catches ordinary Err only; Abort propagates
  const first = evalExprInc(rank, expr.tryExpr, program, rev, staged, active)
  if (first.tag === "Abort") return { tag: "Abort" }
  if (first.value.tag === "Err") {
    const fb = evalExprInc(rank, expr.fallback, program, rev, first.staged, active)
    if (fb.tag === "Abort") return { tag: "Abort" }
    return {
      tag: "Ok",
      value: fb.value,
      reads: [...first.reads, ...fb.reads],
      staged: fb.staged,
      stats: addStats(first.stats, fb.stats),
    }
  }
  return first
}

//@ pure
export function getNode(state: EngineState, root: NodeId): GetResult {
  //@ verify
  const attempt = readNodeInc(
    2 * state.program.size,
    root,
    state.program,
    state.revision,
    state.memos,
    new Set<NodeId>(),
  )
  if (attempt.tag === "Ok") {
    return {
      outcome: { tag: "Value", value: attempt.memo.value },
      state: {
        program: state.program,
        memos: attempt.staged,
        revision: state.revision,
      },
      stats: attempt.stats,
    }
  }
  // Conservative single retry: discard speculative staged overlay, publish no memos
  const retryOutcome = evalFromScratch(state.program, root)
  return {
    outcome: retryOutcome,
    state,
    stats: { defsExecuted: 0, depsChecked: 0, cacheHits: 0, retried: true },
  }
}
