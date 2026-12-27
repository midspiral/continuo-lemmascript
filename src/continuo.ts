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

export type BinOpKind =
  | "Sub"
  | "Mul"
  | "Div"
  | "Less"
  | "LessEq"
  | "GreaterEq"
  | "Eq"
  | "NotEq"
  | "Min"
  | "Max"

export type Expr =
  | { tag: "Lit"; value: Value }
  | { tag: "Ref"; id: NodeId }
  | { tag: "Add"; left: Expr; right: Expr }
  | { tag: "Greater"; left: Expr; right: Expr }
  | { tag: "If"; test: Expr; yes: Expr; no: Expr }
  | { tag: "IfError"; tryExpr: Expr; fallback: Expr }
  | { tag: "BlankToZero"; inner: Expr }
  | { tag: "BinOp"; op: BinOpKind; left: Expr; right: Expr }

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
  readonly peakFrames: number
}

export interface RetryEvalResult {
  readonly outcome: Outcome
  readonly peakFrames: number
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

type RetryFrame =
  | { tag: "NodeDone"; id: NodeId }
  | { tag: "AddRight"; right: Expr }
  | { tag: "AddFinish"; leftVal: number }
  | { tag: "GreaterRight"; right: Expr }
  | { tag: "GreaterFinish"; leftVal: number }
  | { tag: "IfBranch"; yes: Expr; no: Expr }
  | { tag: "IfErrorFallback"; fallback: Expr }
  | { tag: "RetryBlankToZero" }
  | { tag: "BinOpRight"; op: BinOpKind; right: Expr }
  | { tag: "BinOpFinish"; op: BinOpKind; leftValue: Value }

type IncFrame =
  | { tag: "ValidateDep"; parentId: NodeId; existing: Memo; idx: number }
  | {
      tag: "FinishEval"
      id: NodeId
      hasExisting: boolean
      existingValue: Value
      existingChangedAt: Revision
    }
  | { tag: "IncRefDone"; id: NodeId; savedReads: NodeId[] }
  | { tag: "IncAddRight"; right: Expr }
  | { tag: "IncAddFinish"; leftVal: number }
  | { tag: "IncGreaterRight"; right: Expr }
  | { tag: "IncGreaterFinish"; leftVal: number }
  | { tag: "IncIfBranch"; yes: Expr; no: Expr }
  | { tag: "IncIfErrorFallback"; fallback: Expr }
  | { tag: "IncBlankToZero" }
  | { tag: "IncBinOpRight"; op: BinOpKind; right: Expr }
  | { tag: "IncBinOpFinish"; op: BinOpKind; leftValue: Value }

type IncRunResult =
  | { tag: "Ok"; memo: Memo; memos: ReadonlyMap<NodeId, Memo>; stats: ReadStats }
  | { tag: "Abort"; peakFrames: number }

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
//@ inline-ensures
function copyValue(v: Value): Value {
  //@ verify
  //@ ensures \result === v
  if (v.tag === "Num") return { tag: "Num", value: v.value }
  if (v.tag === "Bool") return { tag: "Bool", value: v.value }
  if (v.tag === "Str") return { tag: "Str", value: v.value }
  if (v.tag === "Empty") return { tag: "Empty" }
  return { tag: "Err", code: v.code }
}

//@ pure
//@ inline-ensures
function copyNodeIds(xs: NodeId[]): NodeId[] {
  //@ verify
  //@ ensures \result === xs
  return xs.slice(0)
}

//@ pure
//@ inline-ensures
function copyMemo(m: Memo): Memo {
  //@ verify
  //@ ensures \result === m
  return {
    value: copyValue(m.value),
    changedAt: m.changedAt,
    verifiedAt: m.verifiedAt,
    deps: m.deps,
  }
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
export function checkedSub(a: number, b: number): Value {
  //@ verify
  //@ requires isSafeInt(a) && isSafeInt(b)
  if (b < 0 && a > MAX_SAFE_INT + b) {
    return { tag: "Err", code: "NUM" }
  }
  if (b > 0 && a < MIN_SAFE_INT + b) {
    return { tag: "Err", code: "NUM" }
  }
  return { tag: "Num", value: a - b }
}

//@ pure
export function checkedMul(a: number, b: number): Value {
  //@ verify
  //@ requires isSafeInt(a) && isSafeInt(b)
  if (a === 0 || b === 0) {
    return { tag: "Num", value: 0 }
  }
  const prod = a * b
  if (!isSafeInt(prod)) {
    return { tag: "Err", code: "NUM" }
  }
  return { tag: "Num", value: prod }
}

//@ pure
export function checkedDiv(a: number, b: number): Value {
  //@ verify
  //@ requires isSafeInt(a) && isSafeInt(b)
  if (b === 0) {
    return { tag: "Err", code: "DIV0" }
  }
  if (a === 0) {
    return { tag: "Num", value: 0 }
  }
  const q = Math.trunc(a / b)
  if (q === 0) {
    return { tag: "Num", value: 0 }
  }
  if (!isSafeInt(q)) {
    return { tag: "Err", code: "NUM" }
  }
  return { tag: "Num", value: q }
}

//@ pure
export function binOpRequiresNum(op: BinOpKind): boolean {
  //@ verify
  return op !== "Eq" && op !== "NotEq"
}

//@ pure
export function applyBinOp(op: BinOpKind, left: Value, right: Value): Value {
  //@ verify
  if (left.tag === "Err") return left
  if (right.tag === "Err") return right
  if (op === "Eq") {
    return { tag: "Bool", value: valueEq(left, right) }
  }
  if (op === "NotEq") {
    return { tag: "Bool", value: !valueEq(left, right) }
  }
  if (left.tag !== "Num") {
    return { tag: "Err", code: "VALUE" }
  }
  if (right.tag !== "Num") {
    return { tag: "Err", code: "VALUE" }
  }
  const na = left.value
  const nb = right.value
  if (op === "Less") {
    return { tag: "Bool", value: na < nb }
  }
  if (op === "LessEq") {
    return { tag: "Bool", value: na <= nb }
  }
  if (op === "GreaterEq") {
    return { tag: "Bool", value: na >= nb }
  }
  if (op === "Min") {
    return { tag: "Num", value: na <= nb ? na : nb }
  }
  if (op === "Max") {
    return { tag: "Num", value: na >= nb ? na : nb }
  }
  if (!isSafeInt(na) || !isSafeInt(nb)) {
    return { tag: "Err", code: "NUM" }
  }
  if (op === "Sub") {
    return checkedSub(na, nb)
  }
  if (op === "Mul") {
    return checkedMul(na, nb)
  }
  return checkedDiv(na, nb)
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
  if (expr.tag === "IfError") {
    return exprNumsSafe(expr.tryExpr) && exprNumsSafe(expr.fallback)
  }
  if (expr.tag === "BlankToZero") {
    return exprNumsSafe(expr.inner)
  }
  return exprNumsSafe(expr.left) && exprNumsSafe(expr.right)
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
  if (expr.tag === "IfError") {
    return exprRefsDefined(expr.tryExpr, program) && exprRefsDefined(expr.fallback, program)
  }
  if (expr.tag === "BlankToZero") {
    return exprRefsDefined(expr.inner, program)
  }
  return exprRefsDefined(expr.left, program) && exprRefsDefined(expr.right, program)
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
  return { defsExecuted: 0, depsChecked: 0, cacheHits: 0, retried: false, peakFrames: 0 }
}

//@ pure
export function addStats(a: ReadStats, b: ReadStats): ReadStats {
  //@ verify
  return {
    defsExecuted: a.defsExecuted + b.defsExecuted,
    depsChecked: a.depsChecked + b.depsChecked,
    cacheHits: a.cacheHits + b.cacheHits,
    retried: a.retried || b.retried,
    peakFrames: a.peakFrames >= b.peakFrames ? a.peakFrames : b.peakFrames,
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
    if (active.has(expr.id)) {
      return { outcome: { tag: "Cycle" }, reads: [expr.id] }
    }
    const def = program.get(expr.id)
    if (def === undefined) {
      return { outcome: { tag: "Value", value: { tag: "Err", code: "REF" } }, reads: [expr.id] }
    }
    if (remaining === 0) {
      return { outcome: { tag: "Cycle" }, reads: [expr.id] }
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
  if (expr.tag === "IfError") {
    // IfError: catches ordinary Err only; strictly propagates Cycle
    const first = evalExprRef(remaining, expr.tryExpr, program, active)
    if (first.outcome.tag === "Cycle") return first
    if (first.outcome.value.tag === "Err") {
      const fb = evalExprRef(remaining, expr.fallback, program, active)
      return { outcome: fb.outcome, reads: [...first.reads, ...fb.reads] }
    }
    return first
  }
  if (expr.tag === "BlankToZero") {
    // BlankToZero: coerces Empty -> Num(0); propagates Cycle, Err, and non-numeric values unchanged
    const inner = evalExprRef(remaining, expr.inner, program, active)
    if (inner.outcome.tag === "Cycle") return inner
    if (inner.outcome.value.tag === "Empty") {
      return { outcome: { tag: "Value", value: { tag: "Num", value: 0 } }, reads: inner.reads }
    }
    return inner
  }
  // BinOp: evaluates left then right (short-circuiting on left Err or non-Num when required)
  const bl = evalExprRef(remaining, expr.left, program, active)
  if (bl.outcome.tag === "Cycle") return bl
  if (bl.outcome.value.tag === "Err") return bl
  if (binOpRequiresNum(expr.op) && bl.outcome.value.tag !== "Num") {
    return { outcome: { tag: "Value", value: { tag: "Err", code: "VALUE" } }, reads: bl.reads }
  }
  const br = evalExprRef(remaining, expr.right, program, active)
  const bReads = [...bl.reads, ...br.reads]
  if (br.outcome.tag === "Cycle") {
    return { outcome: { tag: "Cycle" }, reads: bReads }
  }
  return {
    outcome: { tag: "Value", value: applyBinOp(expr.op, bl.outcome.value, br.outcome.value) },
    reads: bReads,
  }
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
      stats: { defsExecuted: 0, depsChecked: 0, cacheHits: 1, retried: false, peakFrames: 0 },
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
      const execStat: ReadStats = {
      defsExecuted: 1,
      depsChecked: 0,
      cacheHits: 0,
      retried: false,
      peakFrames: 0,
    }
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
    const execStat: ReadStats = {
      defsExecuted: 1,
      depsChecked: 0,
      cacheHits: 0,
      retried: false,
      peakFrames: 0,
    }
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
  const execStat: ReadStats = {
      defsExecuted: 1,
      depsChecked: 0,
      cacheHits: 0,
      retried: false,
      peakFrames: 0,
    }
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
  const checkStat: ReadStats = {
    defsExecuted: 0,
    depsChecked: 1,
    cacheHits: 0,
    retried: false,
    peakFrames: 0,
  }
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
  if (expr.tag === "IfError") {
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
  if (expr.tag === "BlankToZero") {
    // BlankToZero: coerces Empty -> Num(0); propagates Abort, Err, and other values unchanged
    const inner = evalExprInc(rank, expr.inner, program, rev, staged, active)
    if (inner.tag === "Abort") return { tag: "Abort" }
    if (inner.value.tag === "Empty") {
      return {
        tag: "Ok",
        value: { tag: "Num", value: 0 },
        reads: inner.reads,
        staged: inner.staged,
        stats: inner.stats,
      }
    }
    return inner
  }
  // BinOp: evaluates left then right (short-circuiting on left Err or non-Num when required)
  const bl = evalExprInc(rank, expr.left, program, rev, staged, active)
  if (bl.tag === "Abort") return { tag: "Abort" }
  if (bl.value.tag === "Err") return bl
  if (binOpRequiresNum(expr.op) && bl.value.tag !== "Num") {
    return {
      tag: "Ok",
      value: { tag: "Err", code: "VALUE" },
      reads: bl.reads,
      staged: bl.staged,
      stats: bl.stats,
    }
  }
  const br = evalExprInc(rank, expr.right, program, rev, bl.staged, active)
  if (br.tag === "Abort") return { tag: "Abort" }
  return {
    tag: "Ok",
    value: applyBinOp(expr.op, bl.value, br.value),
    reads: [...bl.reads, ...br.reads],
    staged: br.staged,
    stats: addStats(bl.stats, br.stats),
  }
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
    stats: { defsExecuted: 0, depsChecked: 0, cacheHits: 0, retried: true, peakFrames: 0 },
  }
}

// ═══════════════════════════════════════════════════════════════
// Part 5: M2 Stack-Safe Iterative Engine & Retry-Local Sharing
// ═══════════════════════════════════════════════════════════════

/** Stack-safe iterative safe-integer check proved equal to `exprNumsSafe`. */
export function exprNumsSafeFast(expr: Expr): boolean {
  //@ verify
  //@ ensures \result === exprNumsSafe(expr)
  const stack: Expr[] = [expr]
  while (stack.length > 0) {
    const cur = stack.pop()
    if (cur === undefined) {
      return true
    }
    if (cur.tag === "Lit") {
      if (cur.value.tag === "Num" && !isSafeInt(cur.value.value)) {
        return false
      }
    } else if (cur.tag === "Ref") {
      // always safe
    } else if (cur.tag === "Add") {
      stack.push(cur.right)
      stack.push(cur.left)
    } else if (cur.tag === "Greater") {
      stack.push(cur.right)
      stack.push(cur.left)
    } else if (cur.tag === "If") {
      stack.push(cur.no)
      stack.push(cur.yes)
      stack.push(cur.test)
    } else if (cur.tag === "IfError") {
      stack.push(cur.fallback)
      stack.push(cur.tryExpr)
    } else if (cur.tag === "BlankToZero") {
      stack.push(cur.inner)
    } else {
      stack.push(cur.right)
      stack.push(cur.left)
    }
  }
  return true
}

/** Stack-safe iterative reference check proved equal to `exprRefsDefined`. */
export function exprRefsDefinedFast(
  expr: Expr,
  program: ReadonlyMap<NodeId, Definition>,
): boolean {
  //@ verify
  //@ ensures \result === exprRefsDefined(expr, program)
  const stack: Expr[] = [expr]
  while (stack.length > 0) {
    const cur = stack.pop()
    if (cur === undefined) {
      return true
    }
    if (cur.tag === "Lit") {
      // always defined
    } else if (cur.tag === "Ref") {
      if (!program.has(cur.id)) {
        return false
      }
    } else if (cur.tag === "Add") {
      stack.push(cur.right)
      stack.push(cur.left)
    } else if (cur.tag === "Greater") {
      stack.push(cur.right)
      stack.push(cur.left)
    } else if (cur.tag === "If") {
      stack.push(cur.no)
      stack.push(cur.yes)
      stack.push(cur.test)
    } else if (cur.tag === "IfError") {
      stack.push(cur.fallback)
      stack.push(cur.tryExpr)
    } else if (cur.tag === "BlankToZero") {
      stack.push(cur.inner)
    } else {
      stack.push(cur.right)
      stack.push(cur.left)
    }
  }
  return true
}

/** Stack-safe O(N + |updates|) batch installation proved equal to `applyBatch`. */
export function applyBatchFast(state: EngineState, updates: BatchUpdate[]): BatchResult {
  //@ verify
  //@ ensures \result === applyBatch(state, updates)
  if (state.revision >= MAX_REVISION) {
    return { ok: false, reason: "REVISION_OVERFLOW", state }
  }
  let i = 0
  while (i < updates.length) {
    //@ invariant 0 <= i && i <= updates.length
    //@ decreases updates.length - i
    if (!exprNumsSafeFast(updates[i].expr)) {
      return { ok: false, reason: "UNSAFE_NUMBER", state }
    }
    i = i + 1
  }
  const nextRev = state.revision + 1
  const nextProgram = new Map<NodeId, Definition>(state.program)
  let j = 0
  while (j < updates.length) {
    //@ invariant 0 <= j && j <= updates.length
    //@ decreases updates.length - j
    const u = updates[j]
    nextProgram.set(u.id, { expr: u.expr, editedAt: nextRev })
    j = j + 1
  }
  let k = 0
  while (k < updates.length) {
    //@ invariant 0 <= k && k <= updates.length
    //@ decreases updates.length - k
    if (!exprRefsDefinedFast(updates[k].expr, nextProgram)) {
      return { ok: false, reason: "UNDEFINED_REF", state }
    }
    k = k + 1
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

/** Stack-safe O(|updates|) program reset proved equal to `resetProgram`. */
export function resetProgramFast(updates: BatchUpdate[], rev: Revision): BatchResult {
  //@ verify
  //@ requires 0 <= rev && rev <= MAX_REVISION
  //@ ensures \result === resetProgram(updates, rev)
  const empty: EngineState = {
    program: new Map<NodeId, Definition>(),
    memos: new Map<NodeId, Memo>(),
    revision: rev,
  }
  let i = 0
  while (i < updates.length) {
    //@ invariant 0 <= i && i <= updates.length
    //@ decreases updates.length - i
    if (!exprNumsSafeFast(updates[i].expr)) {
      return { ok: false, reason: "UNSAFE_NUMBER", state: empty }
    }
    i = i + 1
  }
  const nextProgram = new Map<NodeId, Definition>()
  let j = 0
  while (j < updates.length) {
    //@ invariant 0 <= j && j <= updates.length
    //@ decreases updates.length - j
    const u = updates[j]
    nextProgram.set(u.id, { expr: u.expr, editedAt: rev })
    j = j + 1
  }
  let k = 0
  while (k < updates.length) {
    //@ invariant 0 <= k && k <= updates.length
    //@ decreases updates.length - k
    if (!exprRefsDefinedFast(updates[k].expr, nextProgram)) {
      return { ok: false, reason: "UNDEFINED_REF", state: empty }
    }
    k = k + 1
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

/**
 * Stack-safe iterative retry evaluator with transient retry-local sharing
 * (discarded on return, never published to memos), proved equal to `evalFromScratch`.
 */
export function evalFromScratchFast(
  program: ReadonlyMap<NodeId, Definition>,
  root: NodeId,
): RetryEvalResult {
  //@ verify
  //@ ensures \result.outcome === evalFromScratch(program, root)
  const rootDef = program.get(root)
  if (rootDef === undefined || program.size === 0) {
    return { outcome: { tag: "Value", value: { tag: "Err", code: "REF" } }, peakFrames: 0 }
  }
  const active = new Set<NodeId>()
  active.add(root)
  const shared = new Map<NodeId, Value>()
  const rootFrame: RetryFrame = { tag: "NodeDone", id: root }
  const frames: RetryFrame[] = [rootFrame]
  let peakFrames = 1
  let modeEval = true
  let curExpr: Expr = rootDef.expr
  let curVal: Value = { tag: "Empty" }

  while (true) {
    if (frames.length > peakFrames) {
      peakFrames = frames.length
    }
    if (modeEval) {
      if (curExpr.tag === "Lit") {
        curVal = curExpr.value
        modeEval = false
      } else if (curExpr.tag === "Ref") {
        const refId = curExpr.id
        if (active.has(refId)) {
          return { outcome: { tag: "Cycle" }, peakFrames }
        }
        const cached = shared.get(refId)
        if (cached !== undefined) {
          curVal = copyValue(cached)
          modeEval = false
        } else {
          const def = program.get(refId)
          if (def === undefined) {
            curVal = { tag: "Err", code: "REF" }
            modeEval = false
          } else {
            active.add(refId)
            const nf: RetryFrame = { tag: "NodeDone", id: refId }
            frames.push(nf)
            curExpr = def.expr
          }
        }
      } else if (curExpr.tag === "Add") {
        const nf: RetryFrame = { tag: "AddRight", right: curExpr.right }
        frames.push(nf)
        curExpr = curExpr.left
      } else if (curExpr.tag === "Greater") {
        const nf: RetryFrame = { tag: "GreaterRight", right: curExpr.right }
        frames.push(nf)
        curExpr = curExpr.left
      } else if (curExpr.tag === "If") {
        const nf: RetryFrame = { tag: "IfBranch", yes: curExpr.yes, no: curExpr.no }
        frames.push(nf)
        curExpr = curExpr.test
      } else if (curExpr.tag === "IfError") {
        const nf: RetryFrame = { tag: "IfErrorFallback", fallback: curExpr.fallback }
        frames.push(nf)
        curExpr = curExpr.tryExpr
      } else if (curExpr.tag === "BlankToZero") {
        const nf: RetryFrame = { tag: "RetryBlankToZero" }
        frames.push(nf)
        curExpr = curExpr.inner
      } else {
        const nf: RetryFrame = { tag: "BinOpRight", op: curExpr.op, right: curExpr.right }
        frames.push(nf)
        curExpr = curExpr.left
      }
    } else {
      const f = frames.pop()
      if (f === undefined) {
        return { outcome: { tag: "Value", value: curVal }, peakFrames }
      }
      if (f.tag === "NodeDone") {
        active.delete(f.id)
        shared.set(f.id, copyValue(curVal))
      } else if (f.tag === "AddRight") {
        if (curVal.tag === "Err") {
          // propagate error
        } else if (curVal.tag !== "Num") {
          curVal = { tag: "Err", code: "VALUE" }
        } else {
          const nf: RetryFrame = { tag: "AddFinish", leftVal: curVal.value }
          frames.push(nf)
          curExpr = f.right
          modeEval = true
        }
      } else if (f.tag === "AddFinish") {
        if (curVal.tag === "Err") {
          // propagate error
        } else if (curVal.tag !== "Num") {
          curVal = { tag: "Err", code: "VALUE" }
        } else if (!isSafeInt(f.leftVal) || !isSafeInt(curVal.value)) {
          curVal = { tag: "Err", code: "NUM" }
        } else {
          curVal = checkedAdd(f.leftVal, curVal.value)
        }
      } else if (f.tag === "GreaterRight") {
        if (curVal.tag === "Err") {
          // propagate error
        } else if (curVal.tag !== "Num") {
          curVal = { tag: "Err", code: "VALUE" }
        } else {
          const nf: RetryFrame = { tag: "GreaterFinish", leftVal: curVal.value }
          frames.push(nf)
          curExpr = f.right
          modeEval = true
        }
      } else if (f.tag === "GreaterFinish") {
        if (curVal.tag === "Err") {
          // propagate error
        } else if (curVal.tag !== "Num") {
          curVal = { tag: "Err", code: "VALUE" }
        } else {
          curVal = { tag: "Bool", value: f.leftVal > curVal.value }
        }
      } else if (f.tag === "IfBranch") {
        if (curVal.tag === "Err") {
          // propagate error
        } else if (curVal.tag !== "Bool") {
          curVal = { tag: "Err", code: "VALUE" }
        } else {
          curExpr = curVal.value ? f.yes : f.no
          modeEval = true
        }
      } else if (f.tag === "IfErrorFallback") {
        // IfErrorFallback: catches ordinary Err only
        if (curVal.tag === "Err") {
          curExpr = f.fallback
          modeEval = true
        }
      } else if (f.tag === "RetryBlankToZero") {
        // RetryBlankToZero: Empty -> Num(0)
        if (curVal.tag === "Empty") {
          curVal = { tag: "Num", value: 0 }
        }
      } else if (f.tag === "BinOpRight") {
        if (curVal.tag === "Err") {
          // propagate error
        } else if (binOpRequiresNum(f.op) && curVal.tag !== "Num") {
          curVal = { tag: "Err", code: "VALUE" }
        } else {
          const nf: RetryFrame = { tag: "BinOpFinish", op: f.op, leftValue: copyValue(curVal) }
          frames.push(nf)
          curExpr = f.right
          modeEval = true
        }
      } else {
        // BinOpFinish
        curVal = applyBinOp(f.op, f.leftValue, curVal)
      }
    }
  }
}

/** Merge staged private overlay into base memos without mutating `base`. */
function mergeMemoOverlay(
  base: ReadonlyMap<NodeId, Memo>,
  overlay: ReadonlyMap<NodeId, Memo>,
): ReadonlyMap<NodeId, Memo> {
  //@ verify
  if (overlay.size === 0) {
    return base
  }
  const merged = new Map<NodeId, Memo>(base)
  for (const [k, v] of overlay) {
    merged.set(k, v)
  }
  return merged
}

/**
 * Stack-safe explicit-frame incremental pull with private overlay.
 * Proved bit-for-bit equal to recursive `readNodeInc(2 * program.size, root, ...)`.
 */
function readNodeIncFast(
  program: ReadonlyMap<NodeId, Definition>,
  rev: Revision,
  baseMemos: ReadonlyMap<NodeId, Memo>,
  root: NodeId,
): IncRunResult {
  //@ verify
  const active = new Set<NodeId>()
  const overlay = new Map<NodeId, Memo>()
  const frames: IncFrame[] = []
  let peakFrames = 0
  let defsExecuted = 0
  let depsChecked = 0
  let cacheHits = 0

  // 0 = EnterNode, 1 = ReturnMemo, 2 = EvalExpr, 3 = ReturnVal
  let mode = 0
  let curNodeId: NodeId = root
  let curMemo: Memo = { value: { tag: "Empty" }, changedAt: 0, verifiedAt: 0, deps: [] }
  let curExpr: Expr = { tag: "Lit", value: { tag: "Empty" } }
  let curVal: Value = { tag: "Empty" }
  let curReads: NodeId[] = []

  while (true) {
    if (frames.length > peakFrames) {
      peakFrames = frames.length
    }
    if (mode === 0) {
      // EnterNode(curNodeId)
      if (active.has(curNodeId)) {
        return { tag: "Abort", peakFrames }
      }
      const overlayHit = overlay.get(curNodeId)
      const baseHit = overlayHit === undefined ? baseMemos.get(curNodeId) : undefined
      const existing =
        overlayHit !== undefined
          ? copyMemo(overlayHit)
          : baseHit !== undefined
            ? copyMemo(baseHit)
            : undefined
      if (existing !== undefined && existing.verifiedAt === rev) {
        cacheHits = cacheHits + 1
        curMemo = existing
        mode = 1
      } else {
        const def = program.get(curNodeId)
        if (def === undefined) {
          return { tag: "Abort", peakFrames }
        }
        active.add(curNodeId)
        if (existing !== undefined && def.editedAt <= existing.verifiedAt) {
          if (existing.deps.length === 0) {
            active.delete(curNodeId)
            const updatedMemo: Memo = {
              value: copyValue(existing.value),
              changedAt: existing.changedAt,
              verifiedAt: rev,
              deps: existing.deps,
            }
            overlay.set(curNodeId, copyMemo(updatedMemo))
            curMemo = updatedMemo
            mode = 1
          } else {
            const nf: IncFrame = {
              tag: "ValidateDep",
              parentId: curNodeId,
              existing,
              idx: 0,
            }
            frames.push(nf)
            curNodeId = existing.deps[0]
          }
        } else {
          if (existing !== undefined) {
            const nf: IncFrame = {
              tag: "FinishEval",
              id: curNodeId,
              hasExisting: true,
              existingValue: existing.value,
              existingChangedAt: existing.changedAt,
            }
            frames.push(nf)
          } else {
            const emptyV: Value = { tag: "Empty" }
            const nf: IncFrame = {
              tag: "FinishEval",
              id: curNodeId,
              hasExisting: false,
              existingValue: emptyV,
              existingChangedAt: 0,
            }
            frames.push(nf)
          }
          curReads = []
          curExpr = def.expr
          mode = 2
        }
      }
    } else if (mode === 1) {
      // ReturnMemo(curMemo)
      const f = frames.pop()
      if (f === undefined) {
        const merged = mergeMemoOverlay(baseMemos, overlay)
        return {
          tag: "Ok",
          memo: curMemo,
          memos: merged,
          stats: { defsExecuted, depsChecked, cacheHits, retried: false, peakFrames },
        }
      }
      if (f.tag === "ValidateDep") {
        depsChecked = depsChecked + 1
        if (curMemo.changedAt > f.existing.verifiedAt) {
          const pDef = program.get(f.parentId)
          if (pDef === undefined) {
            return { tag: "Abort", peakFrames }
          }
          const nf: IncFrame = {
            tag: "FinishEval",
            id: f.parentId,
            hasExisting: true,
            existingValue: f.existing.value,
            existingChangedAt: f.existing.changedAt,
          }
          frames.push(nf)
          curReads = []
          curExpr = pDef.expr
          mode = 2
        } else if (f.idx + 1 < f.existing.deps.length) {
          const nf: IncFrame = {
            tag: "ValidateDep",
            parentId: f.parentId,
            existing: f.existing,
            idx: f.idx + 1,
          }
          frames.push(nf)
          curNodeId = f.existing.deps[f.idx + 1]
          mode = 0
        } else {
          active.delete(f.parentId)
          const updatedMemo: Memo = {
            value: copyValue(f.existing.value),
            changedAt: f.existing.changedAt,
            verifiedAt: rev,
            deps: f.existing.deps,
          }
          overlay.set(f.parentId, copyMemo(updatedMemo))
          curMemo = updatedMemo
          mode = 1
        }
      } else if (f.tag === "IncRefDone") {
        const restored = f.savedReads
        restored.push(f.id)
        curReads = restored
        curVal = copyValue(curMemo.value)
        mode = 3
      } else {
        return { tag: "Abort", peakFrames }
      }
    } else if (mode === 2) {
      // EvalExpr(curExpr)
      if (curExpr.tag === "Lit") {
        curVal = copyValue(curExpr.value)
        mode = 3
      } else if (curExpr.tag === "Ref") {
        const nf: IncFrame = { tag: "IncRefDone", id: curExpr.id, savedReads: curReads }
        frames.push(nf)
        curNodeId = curExpr.id
        mode = 0
      } else if (curExpr.tag === "Add") {
        const nf: IncFrame = { tag: "IncAddRight", right: curExpr.right }
        frames.push(nf)
        curExpr = curExpr.left
      } else if (curExpr.tag === "Greater") {
        const nf: IncFrame = { tag: "IncGreaterRight", right: curExpr.right }
        frames.push(nf)
        curExpr = curExpr.left
      } else if (curExpr.tag === "If") {
        const nf: IncFrame = { tag: "IncIfBranch", yes: curExpr.yes, no: curExpr.no }
        frames.push(nf)
        curExpr = curExpr.test
      } else if (curExpr.tag === "IfError") {
        const nf: IncFrame = { tag: "IncIfErrorFallback", fallback: curExpr.fallback }
        frames.push(nf)
        curExpr = curExpr.tryExpr
      } else if (curExpr.tag === "BlankToZero") {
        const nf: IncFrame = { tag: "IncBlankToZero" }
        frames.push(nf)
        curExpr = curExpr.inner
      } else {
        const nf: IncFrame = { tag: "IncBinOpRight", op: curExpr.op, right: curExpr.right }
        frames.push(nf)
        curExpr = curExpr.left
      }
    } else {
      // ReturnVal(curVal)
      const f = frames.pop()
      if (f === undefined) {
        return { tag: "Abort", peakFrames }
      }
      if (f.tag === "FinishEval") {
        active.delete(f.id)
        const sameVal = f.hasExisting && valueEq(curVal, f.existingValue)
        const newMemo: Memo = {
          value: copyValue(curVal),
          changedAt: sameVal ? f.existingChangedAt : rev,
          verifiedAt: rev,
          deps: copyNodeIds(curReads),
        }
        overlay.set(f.id, copyMemo(newMemo))
        defsExecuted = defsExecuted + 1
        curMemo = newMemo
        mode = 1
      } else if (f.tag === "IncAddRight") {
        if (curVal.tag === "Err") {
          // propagate error
        } else if (curVal.tag !== "Num") {
          curVal = { tag: "Err", code: "VALUE" }
        } else {
          const nf: IncFrame = { tag: "IncAddFinish", leftVal: curVal.value }
          frames.push(nf)
          curExpr = f.right
          mode = 2
        }
      } else if (f.tag === "IncAddFinish") {
        if (curVal.tag === "Err") {
          // propagate error
        } else if (curVal.tag !== "Num") {
          curVal = { tag: "Err", code: "VALUE" }
        } else if (!isSafeInt(f.leftVal) || !isSafeInt(curVal.value)) {
          curVal = { tag: "Err", code: "NUM" }
        } else {
          curVal = checkedAdd(f.leftVal, curVal.value)
        }
      } else if (f.tag === "IncGreaterRight") {
        if (curVal.tag === "Err") {
          // propagate error
        } else if (curVal.tag !== "Num") {
          curVal = { tag: "Err", code: "VALUE" }
        } else {
          const nf: IncFrame = { tag: "IncGreaterFinish", leftVal: curVal.value }
          frames.push(nf)
          curExpr = f.right
          mode = 2
        }
      } else if (f.tag === "IncGreaterFinish") {
        if (curVal.tag === "Err") {
          // propagate error
        } else if (curVal.tag !== "Num") {
          curVal = { tag: "Err", code: "VALUE" }
        } else {
          curVal = { tag: "Bool", value: f.leftVal > curVal.value }
        }
      } else if (f.tag === "IncIfBranch") {
        if (curVal.tag === "Err") {
          // propagate error
        } else if (curVal.tag !== "Bool") {
          curVal = { tag: "Err", code: "VALUE" }
        } else {
          curExpr = curVal.value ? f.yes : f.no
          mode = 2
        }
      } else if (f.tag === "IncIfErrorFallback") {
        if (curVal.tag === "Err") {
          curExpr = f.fallback
          mode = 2
        }
      } else if (f.tag === "IncBlankToZero") {
        if (curVal.tag === "Empty") {
          curVal = { tag: "Num", value: 0 }
        }
      } else if (f.tag === "IncBinOpRight") {
        if (curVal.tag === "Err") {
          // propagate error
        } else if (binOpRequiresNum(f.op) && curVal.tag !== "Num") {
          curVal = { tag: "Err", code: "VALUE" }
        } else {
          const nf: IncFrame = { tag: "IncBinOpFinish", op: f.op, leftValue: copyValue(curVal) }
          frames.push(nf)
          curExpr = f.right
          mode = 2
        }
      } else if (f.tag === "IncBinOpFinish") {
        curVal = applyBinOp(f.op, f.leftValue, curVal)
      } else {
        return { tag: "Abort", peakFrames }
      }
    }
  }
}

/**
 * Stack-safe iterative incremental read (`M2`), proved bit-for-bit equal to
 * recursive `getNode` (outcome, committed memos, and execution/validation counts),
 * with transient retry-local sharing on re-entry and `peakFrames` reporting.
 */
export function getNodeFast(state: EngineState, root: NodeId): GetResult {
  //@ verify
  //@ ensures \result.outcome === getNode(state, root).outcome
  //@ ensures \result.state === getNode(state, root).state
  //@ ensures \result.stats.defsExecuted === getNode(state, root).stats.defsExecuted
  //@ ensures \result.stats.depsChecked === getNode(state, root).stats.depsChecked
  //@ ensures \result.stats.cacheHits === getNode(state, root).stats.cacheHits
  //@ ensures \result.stats.retried === getNode(state, root).stats.retried
  const attempt = readNodeIncFast(state.program, state.revision, state.memos, root)
  if (attempt.tag === "Ok") {
    return {
      outcome: { tag: "Value", value: attempt.memo.value },
      state: {
        program: state.program,
        memos: attempt.memos,
        revision: state.revision,
      },
      stats: attempt.stats,
    }
  }
  const retry = evalFromScratchFast(state.program, root)
  const peakFrames = retry.peakFrames >= attempt.peakFrames ? retry.peakFrames : attempt.peakFrames
  return {
    outcome: retry.outcome,
    state,
    stats: { defsExecuted: 0, depsChecked: 0, cacheHits: 0, retried: true, peakFrames },
  }
}
