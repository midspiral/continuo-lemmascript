/**
 * Local Workbook Session & Persistence State Machine (`continuo-lemmascript/session`, M4).
 *
 * Pure action -> (state, effects) transition engine per DESIGN.md §7:
 *   - Owns committed workbook (`SheetState`), revision, undo/redo history, and at most one pending save
 *   - Browser/host owns editor draft, `draftVersion`, event listeners, and storage I/O
 *   - Serializes commits: no overlapping writes; stale/mismatched completions ignored by `reqId`
 *   - Preserves committed workbook, revision, and history untouched on failed saves
 *   - Restores undo/redo source ASTs through the same commit path under a fresh revision (> previous)
 *   - Preserves stored bytes on storage read failure or corrupt load (enters `"recovery"`)
 *   - Creates a new workbook ONLY on explicit `CreateNew` when storage key is unused
 *   - Computes revision-stamped observer snapshots with outcome comparison (independent of cache `changedAt`)
 */

import {
  MAX_REVISION,
  resetProgramFast,
  valueEq,
  type Outcome,
  type Revision,
} from "./continuo.js"

import {
  DEFAULT_GRID_BOUNDS,
  applySheetPlan,
  cellKey,
  compileFullSheet,
  createSheet,
  deserializeSheet,
  parseCellKey,
  planDeleteCols,
  planDeleteRows,
  planFill,
  planInsertCols,
  planInsertRows,
  planSetCell,
  planSetCells,
  readCell,
  reloadSheet,
  serializeSheet,
  type CellCoord,
  type CellEditInput,
  type CellKey,
  type GridBounds,
  type SerializedSheetV1,
  type SheetModel,
  type SheetPlanErrorCode,
  type SheetPlanResult,
  type SheetState,
} from "./sheet.js"

// ═══════════════════════════════════════════════════════════════
// Part 1: Types, Persisted Record Schema, and Effects
// ═══════════════════════════════════════════════════════════════

export interface PersistedWorkbookV1 {
  readonly version: 1
  readonly revision: Revision
  readonly sheet: SerializedSheetV1
}

export type SessionStatus = "uninitialized" | "ready" | "saving" | "recovery"

export interface SessionConfig {
  readonly bounds: GridBounds
  readonly maxHistory: number
}

export const DEFAULT_SESSION_CONFIG: SessionConfig = {
  bounds: DEFAULT_GRID_BOUNDS,
  maxHistory: 100,
}

export interface PendingCommit {
  readonly reqId: number
  readonly kind: "edit" | "undo" | "redo"
  readonly baseRevision: Revision
  readonly nextRevision: Revision
  readonly candidateState: SheetState
  readonly nextUndoStack: readonly SheetModel[]
  readonly nextRedoStack: readonly SheetModel[]
  readonly draftVersion: number | null
  readonly record: PersistedWorkbookV1
}

export interface SessionState {
  readonly config: SessionConfig
  readonly status: SessionStatus
  readonly storageHasRecord: boolean
  readonly committed: SheetState
  readonly undoStack: readonly SheetModel[]
  readonly redoStack: readonly SheetModel[]
  readonly pending: PendingCommit | null
  readonly nextReqId: number
  readonly lastError: string | null
  readonly recoveryReason: string | null
  /** Preserved raw bytes string when load failed due to invalid/corrupt content. */
  readonly preservedRaw: string | null
}

export interface ObserverSnapshot {
  readonly revision: Revision
  readonly status: SessionStatus
  readonly canUndo: boolean
  readonly canRedo: boolean
  readonly isSaving: boolean
  readonly lastError: string | null
  readonly recoveryReason: string | null
  readonly sheet: SheetModel
  readonly outcomes: ReadonlyMap<CellKey, Outcome>
}

export type SessionEffect =
  | { readonly tag: "WriteStorage"; readonly reqId: number; readonly serialized: string }
  | { readonly tag: "ClearDraftIfVersionMatches"; readonly draftVersion: number }
  | { readonly tag: "NotifyObservers"; readonly revision: Revision; readonly status: SessionStatus }

export type SessionAction =
  | { readonly tag: "LoadSucceeded"; readonly raw: string | null }
  | { readonly tag: "LoadFailed"; readonly error: string }
  | { readonly tag: "CreateNew"; readonly bounds?: GridBounds }
  | { readonly tag: "SubmitPlan"; readonly plan: SheetPlanResult; readonly draftVersion?: number }
  | { readonly tag: "SubmitSetCell"; readonly coord: CellCoord; readonly input: string; readonly draftVersion?: number }
  | { readonly tag: "SubmitSetCells"; readonly edits: readonly CellEditInput[]; readonly draftVersion?: number }
  | {
      readonly tag: "SubmitFill"
      readonly source: CellCoord
      readonly targetStart: CellCoord
      readonly targetEnd: CellCoord
    }
  | { readonly tag: "SubmitInsertRows"; readonly atRow: number; readonly count?: number }
  | { readonly tag: "SubmitDeleteRows"; readonly atRow: number; readonly count?: number }
  | { readonly tag: "SubmitInsertCols"; readonly atCol: number; readonly count?: number }
  | { readonly tag: "SubmitDeleteCols"; readonly atCol: number; readonly count?: number }
  | { readonly tag: "SubmitUndo" }
  | { readonly tag: "SubmitRedo" }
  | { readonly tag: "SaveSucceeded"; readonly reqId: number }
  | { readonly tag: "SaveFailed"; readonly reqId: number; readonly error: string }
  | { readonly tag: "ClearError" }

export interface SessionTransition {
  readonly state: SessionState
  readonly effects: readonly SessionEffect[]
  readonly rejectedReason: SheetPlanErrorCode | "BUSY" | "NOT_READY" | "EMPTY_HISTORY" | "KEY_IN_USE" | null
}

// ═══════════════════════════════════════════════════════════════
// Part 2: Workbook Record Serialization & Strict Validation
// ═══════════════════════════════════════════════════════════════

export function serializeWorkbookRecord(sheet: SheetModel, revision: Revision): PersistedWorkbookV1 {
  return {
    version: 1,
    revision,
    sheet: serializeSheet(sheet),
  }
}

export type ParseWorkbookResult =
  | { readonly ok: true; readonly revision: Revision; readonly state: SheetState }
  | { readonly ok: false; readonly message: string }

export function parseWorkbookRecordJson(raw: string): ParseWorkbookResult {
  let parsed: unknown
  try {
    parsed = JSON.parse(raw)
  } catch (err) {
    return { ok: false, message: `Invalid JSON: ${err instanceof Error ? err.message : String(err)}` }
  }
  if (typeof parsed !== "object" || parsed === null || Array.isArray(parsed)) {
    return { ok: false, message: "Stored workbook record must be a JSON object" }
  }
  const obj = parsed as Record<string, unknown>
  if (obj.version !== 1) {
    return { ok: false, message: `Unsupported workbook record version: ${String(obj.version)}` }
  }
  if (
    typeof obj.revision !== "number" ||
    !Number.isSafeInteger(obj.revision) ||
    obj.revision < 0 ||
    obj.revision > MAX_REVISION
  ) {
    return { ok: false, message: `Invalid workbook revision: ${String(obj.revision)}` }
  }
  const des = deserializeSheet(obj.sheet)
  if (!des.ok) {
    return { ok: false, message: `Invalid stored sheet: ${des.message}` }
  }
  const reloaded = reloadSheet(obj.sheet, obj.revision)
  if (!reloaded.ok) {
    return { ok: false, message: reloaded.message }
  }
  return { ok: true, revision: obj.revision, state: reloaded.state }
}

// ═══════════════════════════════════════════════════════════════
// Part 3: Session Construction & Outcome Comparison
// ═══════════════════════════════════════════════════════════════

export function createSession(config: Partial<SessionConfig> = {}): SessionState {
  const bounds = config.bounds ?? DEFAULT_SESSION_CONFIG.bounds
  const maxHistory = config.maxHistory ?? DEFAULT_SESSION_CONFIG.maxHistory
  if (!Number.isInteger(maxHistory) || maxHistory < 1) {
    throw new RangeError(`maxHistory must be an integer >= 1: ${String(maxHistory)}`)
  }
  return {
    config: { bounds, maxHistory },
    status: "uninitialized",
    storageHasRecord: false,
    committed: createSheet(bounds),
    undoStack: [],
    redoStack: [],
    pending: null,
    nextReqId: 1,
    lastError: null,
    recoveryReason: null,
    preservedRaw: null,
  }
}

/** Exact structural comparison of two `Outcome` values (for observer render suppression). */
export function outcomeEq(a: Outcome, b: Outcome): boolean {
  if (a.tag === "Cycle" && b.tag === "Cycle") return true
  if (a.tag === "Value" && b.tag === "Value") return valueEq(a.value, b.value)
  return false
}

/**
 * Evaluate a consistent snapshot of `coords` (or all populated cells if omitted)
 * at the current committed revision. Updates memo cache on `state.committed`
 * without altering the program, revision, or history.
 */
export function readSessionSnapshot(
  state: SessionState,
  coords?: readonly CellCoord[],
): { readonly state: SessionState; readonly snapshot: ObserverSnapshot } {
  let curSheetState = state.committed
  const outcomes = new Map<CellKey, Outcome>()

  const targets: CellCoord[] = []
  if (coords !== undefined) {
    for (const c of coords) targets.push(c)
  } else {
    for (const key of curSheetState.sheet.cells.keys()) {
      const parsed = parseCellKey(key)
      if (parsed) targets.push(parsed)
    }
  }

  for (const coord of targets) {
    const key = cellKey(coord.row, coord.col)
    if (outcomes.has(key)) continue
    const res = readCell(curSheetState, coord)
    curSheetState = res.state
    outcomes.set(key, res.outcome)
  }

  const nextState: SessionState =
    curSheetState === state.committed ? state : { ...state, committed: curSheetState }

  const snapshot: ObserverSnapshot = {
    revision: nextState.committed.engine.revision,
    status: nextState.status,
    canUndo: nextState.status === "ready" && nextState.undoStack.length > 0,
    canRedo: nextState.status === "ready" && nextState.redoStack.length > 0,
    isSaving: nextState.status === "saving",
    lastError: nextState.lastError,
    recoveryReason: nextState.recoveryReason,
    sheet: nextState.committed.sheet,
    outcomes,
  }

  return { state: nextState, snapshot }
}

// ═══════════════════════════════════════════════════════════════
// Part 4: Pure State Machine Reducer
// ═══════════════════════════════════════════════════════════════

function pushHistory(stack: readonly SheetModel[], entry: SheetModel, maxHistory: number): readonly SheetModel[] {
  const next = [...stack, entry]
  if (next.length > maxHistory) {
    return next.slice(next.length - maxHistory)
  }
  return next
}

function beginCommitFromPlan(
  state: SessionState,
  plan: SheetPlanResult,
  draftVersion?: number,
): SessionTransition {
  if (state.status === "saving") {
    return { state, effects: [], rejectedReason: "BUSY" }
  }
  if (state.status !== "ready") {
    return { state, effects: [], rejectedReason: "NOT_READY" }
  }
  if (!plan.ok) {
    const nextState: SessionState = { ...state, lastError: plan.message }
    return {
      state: nextState,
      effects: [{ tag: "NotifyObservers", revision: nextState.committed.engine.revision, status: nextState.status }],
      rejectedReason: plan.code,
    }
  }

  const applied = applySheetPlan(state.committed, plan)
  if (!applied.ok) {
    const nextState: SessionState = { ...state, lastError: applied.message }
    return {
      state: nextState,
      effects: [{ tag: "NotifyObservers", revision: nextState.committed.engine.revision, status: nextState.status }],
      rejectedReason: applied.code,
    }
  }

  const baseRevision = state.committed.engine.revision
  const nextRevision = applied.state.engine.revision
  const reqId = state.nextReqId
  const record = serializeWorkbookRecord(applied.state.sheet, nextRevision)
  const serialized = JSON.stringify(record)

  const pending: PendingCommit = {
    reqId,
    kind: "edit",
    baseRevision,
    nextRevision,
    candidateState: applied.state,
    nextUndoStack: pushHistory(state.undoStack, state.committed.sheet, state.config.maxHistory),
    nextRedoStack: [],
    draftVersion: draftVersion ?? null,
    record,
  }

  const nextState: SessionState = {
    ...state,
    status: "saving",
    pending,
    nextReqId: reqId + 1,
    lastError: null,
  }

  return {
    state: nextState,
    effects: [{ tag: "WriteStorage", reqId, serialized }],
    rejectedReason: null,
  }
}

function beginHistoryCommit(state: SessionState, kind: "undo" | "redo"): SessionTransition {
  if (state.status === "saving") {
    return { state, effects: [], rejectedReason: "BUSY" }
  }
  if (state.status !== "ready") {
    return { state, effects: [], rejectedReason: "NOT_READY" }
  }

  const sourceStack = kind === "undo" ? state.undoStack : state.redoStack
  if (sourceStack.length === 0) {
    return { state, effects: [], rejectedReason: "EMPTY_HISTORY" }
  }

  const baseRevision = state.committed.engine.revision
  if (baseRevision >= MAX_REVISION) {
    const nextState: SessionState = { ...state, lastError: "Revision overflow" }
    return {
      state: nextState,
      effects: [{ tag: "NotifyObservers", revision: baseRevision, status: nextState.status }],
      rejectedReason: "REVISION_OVERFLOW",
    }
  }

  const restoredSheet = sourceStack[sourceStack.length - 1]
  const poppedSource = sourceStack.slice(0, sourceStack.length - 1)
  const nextUndoStack =
    kind === "undo"
      ? poppedSource
      : pushHistory(state.undoStack, state.committed.sheet, state.config.maxHistory)
  const nextRedoStack =
    kind === "undo"
      ? pushHistory(state.redoStack, state.committed.sheet, state.config.maxHistory)
      : poppedSource

  const nextRevision = baseRevision + 1
  const compiled = compileFullSheet(restoredSheet)
  if (!compiled.ok) {
    const nextState: SessionState = { ...state, lastError: compiled.message }
    return {
      state: nextState,
      effects: [{ tag: "NotifyObservers", revision: baseRevision, status: nextState.status }],
      rejectedReason: compiled.code,
    }
  }

  // Wholesale cache clear under a FRESH revision (> baseRevision) per DESIGN.md §7
  const resetRes = resetProgramFast(compiled.updates, nextRevision)
  if (!resetRes.ok) {
    const nextState: SessionState = { ...state, lastError: `Engine rejected ${kind}: ${resetRes.reason}` }
    return {
      state: nextState,
      effects: [{ tag: "NotifyObservers", revision: baseRevision, status: nextState.status }],
      rejectedReason: "ENGINE_REJECTED",
    }
  }

  const candidateState: SheetState = {
    sheet: restoredSheet,
    engine: resetRes.state,
  }
  const reqId = state.nextReqId
  const record = serializeWorkbookRecord(restoredSheet, nextRevision)
  const serialized = JSON.stringify(record)

  const pending: PendingCommit = {
    reqId,
    kind,
    baseRevision,
    nextRevision,
    candidateState,
    nextUndoStack,
    nextRedoStack,
    draftVersion: null,
    record,
  }

  const nextState: SessionState = {
    ...state,
    status: "saving",
    pending,
    nextReqId: reqId + 1,
    lastError: null,
  }

  return {
    state: nextState,
    effects: [{ tag: "WriteStorage", reqId, serialized }],
    rejectedReason: null,
  }
}

/** Pure session state transition: `(state, action) -> { state, effects, rejectedReason }`. */
export function reduceSession(state: SessionState, action: SessionAction): SessionTransition {
  switch (action.tag) {
    case "LoadSucceeded": {
      if (action.raw === null) {
        // Key is unused: stay in uninitialized until explicit CreateNew (never auto-write!)
        const nextState: SessionState = {
          ...state,
          status: "uninitialized",
          storageHasRecord: false,
          committed: createSheet(state.config.bounds),
          undoStack: [],
          redoStack: [],
          pending: null,
          lastError: null,
          recoveryReason: null,
          preservedRaw: null,
        }
        return {
          state: nextState,
          effects: [{ tag: "NotifyObservers", revision: 0, status: "uninitialized" }],
          rejectedReason: null,
        }
      }

      const parsed = parseWorkbookRecordJson(action.raw)
      if (!parsed.ok) {
        // Corrupt stored record: preserve stored bytes and enter recovery (ZERO WriteStorage!)
        const nextState: SessionState = {
          ...state,
          status: "recovery",
          storageHasRecord: true,
          undoStack: [],
          redoStack: [],
          pending: null,
          lastError: parsed.message,
          recoveryReason: parsed.message,
          preservedRaw: action.raw,
        }
        return {
          state: nextState,
          effects: [{ tag: "NotifyObservers", revision: nextState.committed.engine.revision, status: "recovery" }],
          rejectedReason: null,
        }
      }

      // Valid record loaded: fresh engine with empty memos, fresh undo/redo history
      const nextState: SessionState = {
        ...state,
        config: { ...state.config, bounds: parsed.state.sheet.bounds },
        status: "ready",
        storageHasRecord: true,
        committed: parsed.state,
        undoStack: [],
        redoStack: [],
        pending: null,
        lastError: null,
        recoveryReason: null,
        preservedRaw: null,
      }
      return {
        state: nextState,
        effects: [{ tag: "NotifyObservers", revision: parsed.revision, status: "ready" }],
        rejectedReason: null,
      }
    }

    case "LoadFailed": {
      // Storage read failed: preserve whatever is stored and enter recovery (ZERO WriteStorage!)
      const nextState: SessionState = {
        ...state,
        status: "recovery",
        undoStack: [],
        redoStack: [],
        pending: null,
        lastError: action.error,
        recoveryReason: action.error,
      }
      return {
        state: nextState,
        effects: [{ tag: "NotifyObservers", revision: nextState.committed.engine.revision, status: "recovery" }],
        rejectedReason: null,
      }
    }

    case "CreateNew": {
      // Explicitly allowed ONLY for an unused key (never overwrites stored/corrupt records!)
      if (state.status !== "uninitialized" || state.storageHasRecord) {
        return { state, effects: [], rejectedReason: "KEY_IN_USE" }
      }
      const bounds = action.bounds ?? state.config.bounds
      const fresh = createSheet(bounds)
      const nextState: SessionState = {
        ...state,
        config: { ...state.config, bounds },
        status: "ready",
        storageHasRecord: false,
        committed: fresh,
        undoStack: [],
        redoStack: [],
        pending: null,
        lastError: null,
        recoveryReason: null,
        preservedRaw: null,
      }
      return {
        state: nextState,
        effects: [{ tag: "NotifyObservers", revision: 0, status: "ready" }],
        rejectedReason: null,
      }
    }

    case "SubmitPlan":
      return beginCommitFromPlan(state, action.plan, action.draftVersion)

    case "SubmitSetCell":
      return beginCommitFromPlan(
        state,
        planSetCell(state.committed.sheet, action.coord, action.input),
        action.draftVersion,
      )

    case "SubmitSetCells":
      return beginCommitFromPlan(
        state,
        planSetCells(state.committed.sheet, action.edits),
        action.draftVersion,
      )

    case "SubmitFill":
      return beginCommitFromPlan(
        state,
        planFill(state.committed.sheet, action.source, action.targetStart, action.targetEnd),
      )

    case "SubmitInsertRows":
      return beginCommitFromPlan(
        state,
        planInsertRows(state.committed.sheet, action.atRow, action.count ?? 1),
      )

    case "SubmitDeleteRows":
      return beginCommitFromPlan(
        state,
        planDeleteRows(state.committed.sheet, action.atRow, action.count ?? 1),
      )

    case "SubmitInsertCols":
      return beginCommitFromPlan(
        state,
        planInsertCols(state.committed.sheet, action.atCol, action.count ?? 1),
      )

    case "SubmitDeleteCols":
      return beginCommitFromPlan(
        state,
        planDeleteCols(state.committed.sheet, action.atCol, action.count ?? 1),
      )

    case "SubmitUndo":
      return beginHistoryCommit(state, "undo")

    case "SubmitRedo":
      return beginHistoryCommit(state, "redo")

    case "SaveSucceeded": {
      const pending = state.pending
      if (state.status !== "saving" || !pending || pending.reqId !== action.reqId) {
        return { state, effects: [], rejectedReason: null }
      }
      const nextState: SessionState = {
        ...state,
        status: "ready",
        storageHasRecord: true,
        committed: pending.candidateState,
        undoStack: pending.nextUndoStack,
        redoStack: pending.nextRedoStack,
        pending: null,
        lastError: null,
      }
      const effects: SessionEffect[] = []
      if (pending.draftVersion !== null) {
        effects.push({ tag: "ClearDraftIfVersionMatches", draftVersion: pending.draftVersion })
      }
      effects.push({
        tag: "NotifyObservers",
        revision: pending.nextRevision,
        status: "ready",
      })
      return { state: nextState, effects, rejectedReason: null }
    }

    case "SaveFailed": {
      const pending = state.pending
      if (state.status !== "saving" || !pending || pending.reqId !== action.reqId) {
        return { state, effects: [], rejectedReason: null }
      }
      // Leave committed workbook, revision, undoStack, and redoStack 100% unchanged!
      const nextState: SessionState = {
        ...state,
        status: "ready",
        pending: null,
        lastError: action.error,
      }
      return {
        state: nextState,
        effects: [{ tag: "NotifyObservers", revision: state.committed.engine.revision, status: "ready" }],
        rejectedReason: null,
      }
    }

    case "ClearError": {
      if (state.lastError === null) return { state, effects: [], rejectedReason: null }
      const nextState: SessionState = { ...state, lastError: null }
      return {
        state: nextState,
        effects: [{ tag: "NotifyObservers", revision: nextState.committed.engine.revision, status: nextState.status }],
        rejectedReason: null,
      }
    }
  }
}
