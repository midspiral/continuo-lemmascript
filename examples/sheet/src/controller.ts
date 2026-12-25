/**
 * Browser host controller wrapping `SheetSession` (`continuo-lemmascript/session`).
 *
 * Responsibilities (DESIGN.md §7):
 *   - Owns editor draft (`coord`, `text`, `version`, `dirty`), IME composition flag,
 *     retryable failed action, viewport window, and `localStorage` I/O.
 *   - Delegates all workbook/revision/history/save state transitions to the pure
 *     `reduceSession` state machine.
 *   - Executes `WriteStorage`, `ClearDraftIfVersionMatches`, and `NotifyObservers`
 *     effects outside React render so `<React.StrictMode>` remounts never duplicate
 *     writes or drop drafts.
 *   - Evaluates only visible viewport cells (+ active cell) via `readSessionSnapshot`
 *     and tracks revision-stamped outcome changes using `outcomeEq`.
 */

import type { Outcome, Revision } from "continuo-lemmascript"
import {
  DEFAULT_GRID_BOUNDS,
  cellKey,
  formatCellInput,
  formatErrorCode,
  getCellContent,
  parseCellKey,
  type CellCoord,
  type CellEditInput,
  type CellKey,
} from "continuo-lemmascript/sheet"
import {
  createSession,
  outcomeEq,
  readSessionSnapshot,
  reduceSession,
  type ObserverSnapshot,
  type SessionAction,
  type SessionState,
} from "continuo-lemmascript/session"

export const VIEWPORT_ROWS = 30
export const VIEWPORT_COLS = 8

export interface EditorDraft {
  readonly coord: CellCoord
  readonly text: string
  readonly version: number
  readonly dirty: boolean
}

export interface CellRenderModel {
  readonly key: CellKey
  readonly display: string
  readonly formula: string
  readonly isError: boolean
  readonly outcome: Outcome
}

export interface ControllerView {
  readonly session: SessionState
  readonly snapshot: ObserverSnapshot
  readonly draft: EditorDraft
  readonly isComposing: boolean
  readonly rowOffset: number
  readonly colOffset: number
  readonly cells: ReadonlyMap<CellKey, CellRenderModel>
  readonly canRetrySave: boolean
  readonly storageKey: string
  readonly renderPulse: number
}

export function formatOutcomeDisplay(outcome: Outcome): { text: string; isError: boolean } {
  if (outcome.tag === "Cycle") {
    return { text: "#CYCLE!", isError: true }
  }
  const v = outcome.value
  switch (v.tag) {
    case "Empty":
      return { text: "", isError: false }
    case "Num":
      return { text: String(v.value), isError: false }
    case "Bool":
      return { text: v.value ? "TRUE" : "FALSE", isError: false }
    case "Str":
      return { text: v.value, isError: false }
    case "Err":
      return { text: formatErrorCode(v.code), isError: true }
  }
}

export function parseRangeString(
  raw: string,
): { start: CellCoord; end: CellCoord } | null {
  const trimmed = raw.trim().toUpperCase()
  if (trimmed.length === 0) return null
  const parts = trimmed.split(":")
  if (parts.length === 1) {
    const c = parseCellKey(parts[0])
    return c ? { start: c, end: c } : null
  }
  if (parts.length === 2) {
    const start = parseCellKey(parts[0])
    const end = parseCellKey(parts[1])
    return start && end ? { start, end } : null
  }
  return null
}

export function parseTsvPaste(raw: string): string[][] {
  const normalized = raw.replace(/\r\n/g, "\n").replace(/\r/g, "\n")
  const lines = normalized.split("\n")
  // Drop a single trailing empty line added by spreadsheet copy buffers
  if (lines.length > 1 && lines[lines.length - 1] === "") {
    lines.pop()
  }
  return lines.map((line) => line.split("\t"))
}

export interface StorageLike {
  getItem(key: string): string | null
  setItem(key: string, value: string): void
}

export class BrowserSheetController {
  private readonly storageKey: string
  private readonly storage: StorageLike | undefined
  private saveDelayMs: number
  private session: SessionState
  private snapshot: ObserverSnapshot
  private draft: EditorDraft
  private rowOffset = 0
  private colOffset = 0
  private composing = false
  private loaded = false
  private lastFailedAction: SessionAction | null = null
  private lastSubmittedAction: SessionAction | null = null
  private pendingTimer: ReturnType<typeof setTimeout> | null = null
  private prevCellModels = new Map<CellKey, CellRenderModel>()
  private lastPublishedRevision: Revision = -1
  private lastViewportRowOffset = -1
  private lastViewportColOffset = -1
  private renderPulse = 0
  private view: ControllerView
  private readonly listeners = new Set<() => void>()

  constructor(options: {
    storageKey: string
    storage?: StorageLike
    saveDelayMs?: number
  }) {
    this.storageKey = options.storageKey
    // Resolve `window.localStorage` lazily inside try/catch so browsers that throw
    // SecurityError on the `window.localStorage` getter enter recovery instead of crashing!
    this.storage = options.storage
    this.saveDelayMs = Math.max(0, options.saveDelayMs ?? 0)
    this.session = createSession({ bounds: DEFAULT_GRID_BOUNDS, maxHistory: 100 })
    this.draft = {
      coord: { row: 0, col: 0 },
      text: "",
      version: 0,
      dirty: false,
    }
    this.snapshot = this.refreshSnapshotAndModels(true)
    this.view = this.buildView()
  }

  private resolveStorage(): StorageLike {
    if (this.storage !== undefined) return this.storage
    return window.localStorage
  }

  subscribe = (listener: () => void): (() => void) => {
    this.listeners.add(listener)
    return () => {
      this.listeners.delete(listener)
    }
  }

  getView = (): ControllerView => this.view

  setSaveDelayMs(ms: number): void {
    this.saveDelayMs = Math.max(0, ms)
  }

  /** Idempotent initial load safe under `<React.StrictMode>` double-effect mounts. */
  ensureLoaded(): void {
    if (this.loaded) return
    this.loaded = true
    this.loadFromStorage()
  }

  reloadFromStorage(): void {
    this.cancelPendingTimer()
    this.lastFailedAction = null
    this.lastSubmittedAction = null
    this.loaded = true
    this.loadFromStorage()
  }

  private loadFromStorage(): void {
    let raw: string | null = null
    try {
      raw = this.resolveStorage().getItem(this.storageKey)
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err)
      this.dispatchSessionAction({ tag: "LoadFailed", error: msg }, false)
      return
    }
    this.dispatchSessionAction({ tag: "LoadSucceeded", raw }, false)
  }

  createNewWorkbook(): void {
    this.lastFailedAction = null
    this.dispatchSessionAction({ tag: "CreateNew" }, false)
  }

  /** Create a new workbook and populate a compact interactive sample demonstrating formulas, `$` refs, `IF`, and `SUM`. */
  loadSampleWorkbook(): void {
    if (this.session.status === "uninitialized") {
      this.createNewWorkbook()
    }
    if (this.session.status !== "ready") return
    const sampleEdits: CellEditInput[] = [
      { coord: { row: 0, col: 0 }, input: "Item" },
      { coord: { row: 0, col: 1 }, input: "Q1" },
      { coord: { row: 0, col: 2 }, input: "Q2" },
      { coord: { row: 0, col: 3 }, input: "Total" },
      { coord: { row: 0, col: 4 }, input: "With Bonus" },
      { coord: { row: 0, col: 5 }, input: "Status" },
      { coord: { row: 0, col: 7 }, input: "Bonus" },
      { coord: { row: 1, col: 7 }, input: "10" },
      { coord: { row: 1, col: 0 }, input: "Alpha" },
      { coord: { row: 1, col: 1 }, input: "40" },
      { coord: { row: 1, col: 2 }, input: "55" },
      { coord: { row: 1, col: 3 }, input: "=B2 + C2" },
      { coord: { row: 1, col: 4 }, input: "=D2 + $H$2" },
      { coord: { row: 1, col: 5 }, input: '=IF(E2 > 100, "High", "OK")' },
      { coord: { row: 2, col: 0 }, input: "Beta" },
      { coord: { row: 2, col: 1 }, input: "25" },
      { coord: { row: 2, col: 2 }, input: "35" },
      { coord: { row: 2, col: 3 }, input: "=B3 + C3" },
      { coord: { row: 2, col: 4 }, input: "=D3 + $H$2" },
      { coord: { row: 2, col: 5 }, input: '=IF(E3 > 100, "High", "OK")' },
      { coord: { row: 3, col: 0 }, input: "Gamma" },
      { coord: { row: 3, col: 1 }, input: "60" },
      { coord: { row: 3, col: 2 }, input: "45" },
      { coord: { row: 3, col: 3 }, input: "=B4 + C4" },
      { coord: { row: 3, col: 4 }, input: "=D4 + $H$2" },
      { coord: { row: 3, col: 5 }, input: '=IF(E4 > 100, "High", "OK")' },
      { coord: { row: 4, col: 0 }, input: "Sum" },
      { coord: { row: 4, col: 1 }, input: "=SUM(B2:B4)" },
      { coord: { row: 4, col: 2 }, input: "=SUM(C2:C4)" },
      { coord: { row: 4, col: 3 }, input: "=SUM(D2:D4)" },
      { coord: { row: 4, col: 4 }, input: "=SUM(E2:E4)" },
    ]
    this.dispatchSessionAction(
      { tag: "SubmitSetCells", edits: sampleEdits, draftVersion: this.draft.version },
      true,
    )
    this.selectCell({ row: 1, col: 3 }, { commitDirty: false })
  }

  setComposing(active: boolean): void {
    if (this.composing === active) return
    this.composing = active
    this.emit()
  }

  isComposing(): boolean {
    return this.composing
  }

  private hasUncommittedDraft(): boolean {
    return this.draft.dirty || this.composing
  }

  /** External refresh hook (for verifying observer updates do not clobber IME or dirty drafts). */
  triggerObserverRefresh(): void {
    this.renderPulse += 1
    this.snapshot = this.refreshSnapshotAndModels(true)
    this.syncDraftFromCommittedIfClean()
    this.emit()
  }

  updateDraftText(text: string): void {
    this.lastFailedAction = null
    this.draft = {
      coord: this.draft.coord,
      text,
      version: this.draft.version + 1,
      dirty: true,
    }
    this.emit()
  }

  revertDraft(): void {
    const committedText = formatCellInput(getCellContent(this.session.committed.sheet, this.draft.coord))
    this.draft = {
      coord: this.draft.coord,
      text: committedText,
      version: this.draft.version + 1,
      dirty: false,
    }
    this.emit()
  }

  selectCell(coord: CellCoord, options: { commitDirty?: boolean } = {}): boolean {
    const bounds = this.session.committed.sheet.bounds
    const clamped: CellCoord = {
      row: Math.max(0, Math.min(bounds.maxRows - 1, coord.row)),
      col: Math.max(0, Math.min(bounds.maxCols - 1, coord.col)),
    }
    const sameCell = clamped.row === this.draft.coord.row && clamped.col === this.draft.coord.col
    if (sameCell) {
      const prevRowOffset = this.rowOffset
      const prevColOffset = this.colOffset
      this.ensureCoordVisible(clamped)
      if (this.rowOffset !== prevRowOffset || this.colOffset !== prevColOffset) {
        this.snapshot = this.refreshSnapshotAndModels(true)
        this.emit()
      }
      return true
    }

    if (options.commitDirty && this.draft.dirty) {
      if (this.composing || this.session.status === "saving") {
        return false
      }
      const ok = this.commitDraft()
      if (!ok) return false
    }

    this.ensureCoordVisible(clamped)
    const committedText = formatCellInput(getCellContent(this.session.committed.sheet, clamped))
    this.draft = {
      coord: clamped,
      text: committedText,
      version: this.draft.version + 1,
      dirty: false,
    }
    this.snapshot = this.refreshSnapshotAndModels(false)
    this.emit()
    return true
  }

  setViewportOffset(rowOffset: number, colOffset: number): void {
    const bounds = this.session.committed.sheet.bounds
    this.rowOffset = Math.max(0, Math.min(Math.max(0, bounds.maxRows - VIEWPORT_ROWS), rowOffset))
    this.colOffset = Math.max(0, Math.min(Math.max(0, bounds.maxCols - VIEWPORT_COLS), colOffset))
    this.snapshot = this.refreshSnapshotAndModels(true)
    this.emit()
  }

  /**
   * Commit the active editor draft.
   * Returns `true` ONLY if the edit committed cleanly and synchronously (safe to advance selection),
   * or `false` if saving asynchronously, busy, or failed (caller should keep draft & selection in place).
   */
  commitDraft(): boolean {
    if (this.session.status !== "ready") return false
    const action: SessionAction = {
      tag: "SubmitSetCell",
      coord: this.draft.coord,
      input: this.draft.text,
      draftVersion: this.draft.version,
    }
    this.dispatchSessionAction(action, true)
    return (
      this.session.status === "ready" &&
      this.session.lastError === null &&
      !this.draft.dirty
    )
  }

  /** Commit a multi-cell TSV paste anchored at the active cell in a single atomic revision. */
  commitTsvPaste(rawTsv: string): boolean {
    if (this.session.status !== "ready") return false
    const rows = parseTsvPaste(rawTsv)
    const bounds = this.session.committed.sheet.bounds
    const edits: CellEditInput[] = []
    outer: for (let r = 0; r < rows.length; r++) {
      const targetRow = this.draft.coord.row + r
      const cols = rows[r]
      for (let c = 0; c < cols.length; c++) {
        const targetCol = this.draft.coord.col + c
        edits.push({
          coord: { row: targetRow, col: targetCol },
          input: cols[c],
        })
        // Stop collecting once we include an out-of-bounds cell so `planSetCells`
        // rejects the entire paste atomically instead of silently truncating or over-allocating!
        if (targetRow >= bounds.maxRows || targetCol >= bounds.maxCols) {
          break outer
        }
      }
    }
    if (edits.length === 0) return false
    const action: SessionAction = {
      tag: "SubmitSetCells",
      edits,
      draftVersion: this.draft.version,
    }
    this.dispatchSessionAction(action, true)
    return this.session.status === "ready" && this.session.lastError === null
  }

  submitFill(source: CellCoord, targetStart: CellCoord, targetEnd: CellCoord): boolean {
    if (this.session.status !== "ready" || this.hasUncommittedDraft()) return false
    const action: SessionAction = {
      tag: "SubmitFill",
      source,
      targetStart,
      targetEnd,
    }
    this.dispatchSessionAction(action, true)
    return this.session.status === "ready" && this.session.lastError === null
  }

  submitInsertRows(atRow: number, count = 1): void {
    if (this.session.status !== "ready" || this.hasUncommittedDraft()) return
    this.dispatchSessionAction({ tag: "SubmitInsertRows", atRow, count }, true)
  }

  submitDeleteRows(atRow: number, count = 1): void {
    if (this.session.status !== "ready" || this.hasUncommittedDraft()) return
    this.dispatchSessionAction({ tag: "SubmitDeleteRows", atRow, count }, true)
  }

  submitInsertCols(atCol: number, count = 1): void {
    if (this.session.status !== "ready" || this.hasUncommittedDraft()) return
    this.dispatchSessionAction({ tag: "SubmitInsertCols", atCol, count }, true)
  }

  submitDeleteCols(atCol: number, count = 1): void {
    if (this.session.status !== "ready" || this.hasUncommittedDraft()) return
    this.dispatchSessionAction({ tag: "SubmitDeleteCols", atCol, count }, true)
  }

  submitUndo(): void {
    if (this.session.status !== "ready" || this.hasUncommittedDraft()) return
    this.dispatchSessionAction({ tag: "SubmitUndo" }, true)
  }

  submitRedo(): void {
    if (this.session.status !== "ready" || this.hasUncommittedDraft()) return
    this.dispatchSessionAction({ tag: "SubmitRedo" }, true)
  }

  retryLastSave(): void {
    if (this.session.status !== "ready") return
    if (this.lastFailedAction && this.lastFailedAction.tag !== "SubmitSetCell") {
      const action = this.lastFailedAction
      this.dispatchSessionAction(action, true)
      return
    }
    if (this.draft.dirty) {
      this.commitDraft()
      return
    }
    if (this.lastFailedAction) {
      const action = this.lastFailedAction
      this.dispatchSessionAction(action, true)
    }
  }

  clearError(): void {
    this.lastFailedAction = null
    this.dispatchSessionAction({ tag: "ClearError" }, false)
  }

  private cancelPendingTimer(): void {
    if (this.pendingTimer !== null) {
      clearTimeout(this.pendingTimer)
      this.pendingTimer = null
    }
  }

  private ensureCoordVisible(coord: CellCoord): void {
    let nextRowOffset = this.rowOffset
    let nextColOffset = this.colOffset
    if (coord.row < nextRowOffset) {
      nextRowOffset = coord.row
    } else if (coord.row >= nextRowOffset + VIEWPORT_ROWS) {
      nextRowOffset = coord.row - VIEWPORT_ROWS + 1
    }
    if (coord.col < nextColOffset) {
      nextColOffset = coord.col
    } else if (coord.col >= nextColOffset + VIEWPORT_COLS) {
      nextColOffset = coord.col - VIEWPORT_COLS + 1
    }
    this.rowOffset = Math.max(0, nextRowOffset)
    this.colOffset = Math.max(0, nextColOffset)
  }

  private dispatchSessionAction(action: SessionAction, rememberForRetry: boolean): void {
    if (rememberForRetry) {
      this.lastSubmittedAction = action
    }
    const tr = reduceSession(this.session, action)
    this.session = tr.state

    if (tr.rejectedReason !== null && rememberForRetry) {
      this.lastSubmittedAction = null
    }

    for (const eff of tr.effects) {
      switch (eff.tag) {
        case "WriteStorage": {
          this.executeWriteStorage(eff.reqId, eff.serialized)
          break
        }
        case "ClearDraftIfVersionMatches": {
          // Only clear draft if edit version matches AND user is NOT mid-IME composition!
          if (!this.composing && this.draft.version === eff.draftVersion) {
            const committedText = formatCellInput(
              getCellContent(this.session.committed.sheet, this.draft.coord),
            )
            this.draft = {
              coord: this.draft.coord,
              text: committedText,
              version: this.draft.version,
              dirty: false,
            }
          }
          break
        }
        case "NotifyObservers": {
          // Clamp viewport & selection if loaded workbook has smaller bounds
          const b = this.session.committed.sheet.bounds
          const clampedRow = Math.max(0, Math.min(b.maxRows - 1, this.draft.coord.row))
          const clampedCol = Math.max(0, Math.min(b.maxCols - 1, this.draft.coord.col))
          if (clampedRow !== this.draft.coord.row || clampedCol !== this.draft.coord.col) {
            this.draft = { ...this.draft, coord: { row: clampedRow, col: clampedCol } }
          }
          this.rowOffset = Math.max(0, Math.min(Math.max(0, b.maxRows - VIEWPORT_ROWS), this.rowOffset))
          this.colOffset = Math.max(0, Math.min(Math.max(0, b.maxCols - VIEWPORT_COLS), this.colOffset))
          this.snapshot = this.refreshSnapshotAndModels(false)
          this.syncDraftFromCommittedIfClean()
          break
        }
      }
    }

    // Even if WriteStorage transitioned status to "saving" without NotifyObservers, update view status
    this.snapshot = {
      ...this.snapshot,
      status: this.session.status,
      canUndo: this.session.status === "ready" && this.session.undoStack.length > 0,
      canRedo: this.session.status === "ready" && this.session.redoStack.length > 0,
      isSaving: this.session.status === "saving",
      lastError: this.session.lastError,
      recoveryReason: this.session.recoveryReason,
    }
    this.emit()
  }

  private executeWriteStorage(reqId: number, serialized: string): void {
    const finishWrite = () => {
      try {
        this.resolveStorage().setItem(this.storageKey, serialized)
      } catch (err) {
        const msg = err instanceof Error ? err.message : String(err)
        this.lastFailedAction = this.lastSubmittedAction
        this.dispatchSessionAction({ tag: "SaveFailed", reqId, error: msg }, false)
        return
      }
      this.lastFailedAction = null
      this.lastSubmittedAction = null
      this.dispatchSessionAction({ tag: "SaveSucceeded", reqId }, false)
    }

    if (this.saveDelayMs > 0) {
      this.cancelPendingTimer()
      this.pendingTimer = setTimeout(() => {
        this.pendingTimer = null
        finishWrite()
      }, this.saveDelayMs)
    } else {
      finishWrite()
    }
  }

  private syncDraftFromCommittedIfClean(): void {
    // NEVER overwrite a dirty draft or active IME composition buffer!
    if (this.draft.dirty || this.composing) return
    const committedText = formatCellInput(
      getCellContent(this.session.committed.sheet, this.draft.coord),
    )
    if (committedText !== this.draft.text) {
      this.draft = {
        coord: this.draft.coord,
        text: committedText,
        version: this.draft.version,
        dirty: false,
      }
    }
  }

  private visibleCoords(): CellCoord[] {
    const bounds = this.session.committed.sheet.bounds
    const coords: CellCoord[] = []
    const endRow = Math.min(bounds.maxRows, this.rowOffset + VIEWPORT_ROWS)
    const endCol = Math.min(bounds.maxCols, this.colOffset + VIEWPORT_COLS)
    for (let r = this.rowOffset; r < endRow; r++) {
      for (let c = this.colOffset; c < endCol; c++) {
        coords.push({ row: r, col: c })
      }
    }
    coords.push(this.draft.coord)
    return coords
  }

  private refreshSnapshotAndModels(forceRebuild: boolean): ObserverSnapshot {
    const coords = this.visibleCoords()
    const { state: nextSession, snapshot } = readSessionSnapshot(this.session, coords)
    this.session = nextSession

    const activeKey = cellKey(this.draft.coord.row, this.draft.coord.col)
    const viewportUnchanged =
      this.rowOffset === this.lastViewportRowOffset &&
      this.colOffset === this.lastViewportColOffset &&
      this.prevCellModels.has(activeKey)

    if (
      !forceRebuild &&
      viewportUnchanged &&
      snapshot.revision === this.lastPublishedRevision &&
      this.prevCellModels.size > 0
    ) {
      return snapshot
    }

    const nextModels = new Map<CellKey, CellRenderModel>()
    for (const [key, outcome] of snapshot.outcomes.entries()) {
      const parsed = parseCellKey(key)
      const formula = parsed
        ? formatCellInput(getCellContent(snapshot.sheet, parsed))
        : ""
      const prev = this.prevCellModels.get(key)
      // Reuse identical CellRenderModel object when outcome & formula match (outcomeEq render suppression!)
      if (prev && prev.formula === formula && outcomeEq(prev.outcome, outcome)) {
        nextModels.set(key, prev)
      } else {
        const formatted = formatOutcomeDisplay(outcome)
        nextModels.set(key, {
          key,
          display: formatted.text,
          formula,
          isError: formatted.isError,
          outcome,
        })
      }
    }
    this.prevCellModels = nextModels
    this.lastPublishedRevision = snapshot.revision
    this.lastViewportRowOffset = this.rowOffset
    this.lastViewportColOffset = this.colOffset
    return snapshot
  }

  private buildView(): ControllerView {
    return {
      session: this.session,
      snapshot: this.snapshot,
      draft: this.draft,
      isComposing: this.composing,
      rowOffset: this.rowOffset,
      colOffset: this.colOffset,
      cells: this.prevCellModels,
      canRetrySave:
        this.session.status === "ready" &&
        this.session.lastError !== null &&
        (this.draft.dirty || this.lastFailedAction !== null),
      storageKey: this.storageKey,
      renderPulse: this.renderPulse,
    }
  }

  private emit(): void {
    this.view = this.buildView()
    for (const listener of this.listeners) {
      listener()
    }
  }
}
