import {
  memo,
  useCallback,
  useEffect,
  useLayoutEffect,
  useMemo,
  useRef,
  useState,
  useSyncExternalStore,
  type ClipboardEvent,
  type KeyboardEvent,
  type MouseEvent,
} from "react"
import { cellKey, colToLetters, parseCellKey, type CellCoord } from "continuo-lemmascript/sheet"
import {
  BrowserSheetController,
  VIEWPORT_COLS,
  VIEWPORT_ROWS,
  parseRangeString,
  type CellRenderModel,
} from "./controller"

declare global {
  interface Window {
    __continuoController?: BrowserSheetController
  }
}

interface FormulaRefToken {
  readonly start: number
  readonly end: number
  readonly anchorKey: string
  readonly text: string
}

/** True when `text[0..caret]` is inside a formula at a position expecting a cell reference. */
function isFormulaRefInsertionPoint(text: string, caret: number): boolean {
  if (!text.trimStart().startsWith("=")) return false
  const before = text.slice(0, caret).trimEnd()
  if (before.length === 0) return false
  const last = before[before.length - 1]
  return last === "=" || last === "+" || last === ">" || last === "(" || last === "," || last === ":"
}

/** Extract referenced A1 cell keys from a formula draft for visual grid highlighting. */
function extractDraftRefKeys(text: string): ReadonlySet<string> {
  if (!text.trimStart().startsWith("=")) return new Set()
  const out = new Set<string>()
  const re = /\$?([A-Za-z]{1,3})\$?(\d+)/g
  let m: RegExpExecArray | null
  while ((m = re.exec(text)) !== null) {
    const k = `${m[1].toUpperCase()}${m[2]}`
    if (parseCellKey(k)) out.add(k)
  }
  return out
}

interface GridCellProps {
  readonly row: number
  readonly col: number
  readonly cellKeyStr: string
  readonly model: CellRenderModel | undefined
  readonly isSelected: boolean
  readonly isReferenced: boolean
  readonly onCellMouseDown: (e: MouseEvent<HTMLTableCellElement>) => void
  readonly onCellClick: (coord: CellCoord, shiftKey: boolean) => void
}

const GridCell = memo(function GridCell({
  row,
  col,
  cellKeyStr,
  model,
  isSelected,
  isReferenced,
  onCellMouseDown,
  onCellClick,
}: GridCellProps) {
  const display = model?.display ?? ""
  const formula = model?.formula ?? ""
  const isError = model?.isError ?? false
  return (
    <td
      className={
        "sheet-cell" +
        (isSelected ? " sheet-cell-selected" : "") +
        (isReferenced ? " sheet-cell-referenced" : "") +
        (isError ? " sheet-cell-error" : "")
      }
      data-testid={`cell-${cellKeyStr}`}
      data-formula={formula}
      title={formula ? `${cellKeyStr}: ${formula}` : cellKeyStr}
      onMouseDown={onCellMouseDown}
      onClick={(e) => onCellClick({ row, col }, e.shiftKey)}
    >
      <div className="sheet-cell-text">{display}</div>
    </td>
  )
})

function readInitialQueryParams(): { storageKey: string; saveDelayMs: number } {
  const params = new URLSearchParams(window.location.search)
  const storageKey = params.get("key") || "continuo-sheet-v1"
  const delayRaw = Number(params.get("saveDelayMs") || "0")
  const saveDelayMs = Number.isFinite(delayRaw) && delayRaw > 0 ? Math.floor(delayRaw) : 0
  return { storageKey, saveDelayMs }
}

export function App() {
  const [{ storageKey, saveDelayMs }] = useState(readInitialQueryParams)
  const controller = useMemo(
    () => new BrowserSheetController({ storageKey, saveDelayMs }),
    [storageKey, saveDelayMs],
  )

  const view = useSyncExternalStore(controller.subscribe, controller.getView)
  const formulaInputRef = useRef<HTMLInputElement | null>(null)
  const isComposingRef = useRef(false)
  const formulaRefTokenRef = useRef<FormulaRefToken | null>(null)
  const formulaRefCoordRef = useRef<CellCoord | null>(null)
  const editingInBarRef = useRef(false)
  const selectInputOnNextSyncRef = useRef(false)
  const [fillTargetText, setFillTargetText] = useState("B2")
  const [jumpCellText, setJumpCellText] = useState("")
  const [mountCount, setMountCount] = useState(0)

  // Sync draft text -> DOM input ONLY when NOT mid-IME composition!
  useLayoutEffect(() => {
    if (isComposingRef.current) return
    const el = formulaInputRef.current
    if (!el) return
    if (el.value !== view.draft.text) {
      el.value = view.draft.text
    }
    if (selectInputOnNextSyncRef.current) {
      selectInputOnNextSyncRef.current = false
      el.focus()
      el.select()
    }
  }, [view.draft.text, view.draft.coord.row, view.draft.coord.col, view.renderPulse, view.snapshot.status])

  useEffect(() => {
    window.__continuoController = controller
    controller.ensureLoaded()
    setMountCount((n) => n + 1)
    return () => {
      if (window.__continuoController === controller) {
        delete window.__continuoController
      }
    }
  }, [controller])

  const activeCoord = view.draft.coord
  const activeKey = cellKey(activeCoord.row, activeCoord.col)
  const bounds = view.snapshot.sheet.bounds
  const isReady = view.snapshot.status === "ready"
  const isSaving = view.snapshot.isSaving
  const hasPendingDraft = view.draft.dirty || view.isComposing
  const canRunSheetCmd = isReady && !hasPendingDraft
  const canFillDownOne = canRunSheetCmd && activeCoord.row + 1 < bounds.maxRows
  const canFillDownRightOne =
    canRunSheetCmd && activeCoord.row + 1 < bounds.maxRows && activeCoord.col + 1 < bounds.maxCols
  const isEditingFormula = view.draft.text.trimStart().startsWith("=")
  const referencedKeys = useMemo(() => extractDraftRefKeys(view.draft.text), [view.draft.text])

  const isInFormulaPickState = useCallback((): boolean => {
    if (isComposingRef.current) return false
    const el = formulaInputRef.current
    const val = el ? el.value : controller.getView().draft.text
    if (!val.trimStart().startsWith("=")) return false
    const selStart = el?.selectionStart ?? val.length
    const selEnd = el?.selectionEnd ?? val.length
    const tok = formulaRefTokenRef.current
    if (
      tok &&
      selStart === selEnd &&
      selStart === tok.end &&
      val.slice(tok.start, tok.end) === tok.text
    ) {
      return true
    }
    return isFormulaRefInsertionPoint(val, selStart)
  }, [controller])

  const handleCellMouseDown = useCallback(
    (e: MouseEvent<HTMLTableCellElement>) => {
      // Keep focus & caret intact in the formula bar when clicking cells to insert references!
      if (isInFormulaPickState()) {
        e.preventDefault()
      }
    },
    [isInFormulaPickState],
  )

  const focusGridInput = useCallback((selectAll: boolean) => {
    const el = formulaInputRef.current
    if (!el) return
    el.focus()
    if (selectAll) {
      el.select()
    }
  }, [])

  const applyFormulaCellRef = useCallback(
    (coord: CellCoord, shiftKey: boolean): boolean => {
      const el = formulaInputRef.current
      const val = el ? el.value : controller.getView().draft.text
      if (isComposingRef.current || !val.trimStart().startsWith("=")) return false

      const clickedKey = cellKey(coord.row, coord.col)
      const selStart = el?.selectionStart ?? val.length
      const selEnd = el?.selectionEnd ?? val.length
      const tok = formulaRefTokenRef.current

      // Replace or extend (Shift+click / Shift+arrow range) a reference just inserted
      if (
        tok &&
        selStart === selEnd &&
        selStart === tok.end &&
        val.slice(tok.start, tok.end) === tok.text
      ) {
        const nextRef = shiftKey ? `${tok.anchorKey}:${clickedKey}` : clickedKey
        const nextVal = val.slice(0, tok.start) + nextRef + val.slice(tok.end)
        const nextEnd = tok.start + nextRef.length
        formulaRefTokenRef.current = {
          start: tok.start,
          end: nextEnd,
          anchorKey: shiftKey ? tok.anchorKey : clickedKey,
          text: nextRef,
        }
        formulaRefCoordRef.current = coord
        if (el) {
          el.value = nextVal
          el.focus()
          el.setSelectionRange(nextEnd, nextEnd)
        }
        controller.updateDraftText(nextVal)
        return true
      }

      // Insert a reference after `=`, `+`, `>`, `(`, `,`, or `:`
      if (isFormulaRefInsertionPoint(val, selStart)) {
        const nextVal = val.slice(0, selStart) + clickedKey + val.slice(selEnd)
        const nextEnd = selStart + clickedKey.length
        formulaRefTokenRef.current = {
          start: selStart,
          end: nextEnd,
          anchorKey: clickedKey,
          text: clickedKey,
        }
        formulaRefCoordRef.current = coord
        if (el) {
          el.value = nextVal
          el.focus()
          el.setSelectionRange(nextEnd, nextEnd)
        }
        controller.updateDraftText(nextVal)
        return true
      }

      return false
    },
    [controller],
  )

  const handleCellClick = useCallback(
    (coord: CellCoord, shiftKey: boolean) => {
      if (applyFormulaCellRef(coord, shiftKey)) {
        return
      }

      formulaRefTokenRef.current = null
      formulaRefCoordRef.current = null
      editingInBarRef.current = false
      const prevCoord = controller.getView().draft.coord
      const sameCell = prevCoord.row === coord.row && prevCoord.col === coord.col
      const ok = controller.selectCell(coord, { commitDirty: true })
      if (ok) {
        if (sameCell) {
          focusGridInput(true)
        } else {
          selectInputOnNextSyncRef.current = true
        }
      }
    },
    [applyFormulaCellRef, controller, focusGridInput],
  )

  const handleFormulaKeyDown = (e: KeyboardEvent<HTMLInputElement>) => {
    // Never intercept navigation/commit keys while IME composition is active!
    if (controller.isComposing() || e.nativeEvent.isComposing || e.keyCode === 229) return

    if (e.key === "Escape") {
      e.preventDefault()
      formulaRefTokenRef.current = null
      formulaRefCoordRef.current = null
      editingInBarRef.current = false
      controller.revertDraft()
      return
    }

    if (
      e.key === "ArrowUp" ||
      e.key === "ArrowDown" ||
      e.key === "ArrowLeft" ||
      e.key === "ArrowRight"
    ) {
      const dRow = e.key === "ArrowUp" ? -1 : e.key === "ArrowDown" ? 1 : 0
      const dCol = e.key === "ArrowLeft" ? -1 : e.key === "ArrowRight" ? 1 : 0

      // In formula point mode (e.g. after `=`, `+`, `SUM(`), arrows pick referenced cells!
      if (isInFormulaPickState()) {
        e.preventDefault()
        const base = formulaRefCoordRef.current ?? activeCoord
        const nextRef: CellCoord = {
          row: Math.max(0, Math.min(bounds.maxRows - 1, base.row + dRow)),
          col: Math.max(0, Math.min(bounds.maxCols - 1, base.col + dCol)),
        }
        applyFormulaCellRef(nextRef, e.shiftKey)
        return
      }

      // Horizontal arrows edit text inside the formula bar when actively editing text
      if (dCol !== 0 && (editingInBarRef.current || view.draft.dirty)) {
        return
      }

      e.preventDefault()
      if (isSaving) return

      formulaRefTokenRef.current = null
      formulaRefCoordRef.current = null
      if (view.draft.dirty) {
        const committedNow = controller.commitDraft()
        if (!committedNow) return
      }

      editingInBarRef.current = false
      selectInputOnNextSyncRef.current = true
      controller.selectCell(
        { row: activeCoord.row + dRow, col: activeCoord.col + dCol },
        { commitDirty: false },
      )
      return
    }

    if (e.key === "Enter" || e.key === "Tab") {
      e.preventDefault()
      if (isSaving) {
        // Serialized commits: keep draft untouched and do not submit while saving
        return
      }

      formulaRefTokenRef.current = null
      formulaRefCoordRef.current = null
      editingInBarRef.current = false
      if (view.draft.dirty) {
        const committedNow = controller.commitDraft()
        if (!committedNow) {
          // Async save in flight OR save failed -> keep focus and draft on current cell!
          return
        }
      }

      const nextCoord: CellCoord =
        e.key === "Enter"
          ? { row: activeCoord.row + (e.shiftKey ? -1 : 1), col: activeCoord.col }
          : { row: activeCoord.row, col: activeCoord.col + (e.shiftKey ? -1 : 1) }

      selectInputOnNextSyncRef.current = true
      controller.selectCell(nextCoord, { commitDirty: false })
    }
  }

  const handleFormulaPaste = (e: ClipboardEvent<HTMLInputElement>) => {
    if (controller.isComposing()) return
    const text = e.clipboardData.getData("text/plain")
    if (!text.includes("\t") && !text.includes("\n")) {
      return
    }
    e.preventDefault()
    formulaRefTokenRef.current = null
    controller.commitTsvPaste(text)
  }

  const handleFillSubmit = () => {
    if (!canRunSheetCmd) return
    const parsed = parseRangeString(fillTargetText)
    if (!parsed) return
    controller.submitFill(activeCoord, parsed.start, parsed.end)
  }

  const handleFillDownOne = () => {
    if (!canFillDownOne) return
    const target: CellCoord = {
      row: activeCoord.row + 1,
      col: activeCoord.col,
    }
    controller.submitFill(activeCoord, target, target)
  }

  const handleFillDownRightOne = () => {
    if (!canFillDownRightOne) return
    const target: CellCoord = {
      row: activeCoord.row + 1,
      col: activeCoord.col + 1,
    }
    controller.submitFill(activeCoord, target, target)
  }

  const handleJump = () => {
    const parsed = parseCellKey(jumpCellText.trim().toUpperCase())
    if (!parsed) return
    formulaRefTokenRef.current = null
    controller.selectCell(parsed, { commitDirty: true })
    setJumpCellText("")
    formulaInputRef.current?.focus()
  }

  const rowIndices = useMemo(() => {
    const end = Math.min(bounds.maxRows, view.rowOffset + VIEWPORT_ROWS)
    const arr: number[] = []
    for (let r = view.rowOffset; r < end; r++) arr.push(r)
    return arr
  }, [bounds.maxRows, view.rowOffset])

  const colIndices = useMemo(() => {
    const end = Math.min(bounds.maxCols, view.colOffset + VIEWPORT_COLS)
    const arr: number[] = []
    for (let c = view.colOffset; c < end; c++) arr.push(c)
    return arr
  }, [bounds.maxCols, view.colOffset])

  const cmdDisabledTitle = hasPendingDraft
    ? "Press Enter or Commit (or Esc / Discard) before running sheet commands"
    : undefined

  return (
    <div className="app-shell">
      <header className="top-bar">
        <div className="title-group">
          <h1>Continuo Sheet</h1>
          <span className="pill" data-testid="session-status">
            {view.snapshot.status}
          </span>
          <span className="pill" data-testid="session-revision">
            rev {view.snapshot.revision}
          </span>
          <span className="pill" data-testid="cell-count">
            {view.snapshot.sheet.cells.size} cells
          </span>
        </div>
        <div className="meta-group">
          <span className="storage-tag" data-testid="storage-key">
            key: {view.storageKey}
          </span>
          <span className="storage-tag" data-testid="mount-count" title="React StrictMode mount count">
            mounts {mountCount}
          </span>
        </div>
      </header>

      {view.snapshot.status === "recovery" && (
        <section className="banner banner-recovery" data-testid="recovery-banner" role="alert">
          <div className="banner-row">
            <div>
              <strong>Recovery Mode — Stored workbook was preserved untouched.</strong>
              <div className="banner-detail" data-testid="recovery-reason">
                {view.snapshot.recoveryReason ?? "Unable to load stored workbook."}
              </div>
            </div>
            <button
              type="button"
              data-testid="retry-load-btn"
              onClick={() => controller.reloadFromStorage()}
            >
              Retry Load
            </button>
          </div>
          {view.session.preservedRaw !== null && (
            <pre className="preserved-raw" data-testid="preserved-raw">
              {view.session.preservedRaw}
            </pre>
          )}
        </section>
      )}

      {view.snapshot.status === "uninitialized" && (
        <section className="welcome-card" data-testid="uninitialized-panel">
          <h2>Interactive Verified Spreadsheet</h2>
          <p className="welcome-lead">
            Powered by <strong>continuo-lemmascript</strong> — a Dafny-verified incremental computation
            engine with verified reference rewriting and a TLC model-checked persistence session.
          </p>
          <ul className="welcome-list">
            <li>
              <strong>Build formulas by clicking cells:</strong> type <code>=</code>, click a cell,
              type <code>+</code>, click another, and press <code>Enter</code> (or <code>Shift+click</code> for ranges like <code>=SUM(B2:B4)</code>).
            </li>
            <li>
              <strong>Supported syntax:</strong> numbers, text, <code>TRUE</code>/<code>FALSE</code>,
              relative &amp; <code>$</code> absolute refs (<code>=A1</code>, <code>=$A$1</code>),
              <code>+</code>, <code>&gt;</code>, <code>IF</code>, <code>IFERROR</code>, and <code>SUM</code>.
            </li>
            <li>
              <strong>Local single-writer storage:</strong> saved to this browser&apos;s <code>localStorage</code> under key <code>{view.storageKey}</code>. Nothing is written until your first edit.
            </li>
          </ul>
          <div className="welcome-actions">
            <button
              type="button"
              className="primary-btn"
              data-testid="create-new-btn"
              onClick={() => {
                controller.createNewWorkbook()
                setTimeout(() => formulaInputRef.current?.focus(), 0)
              }}
            >
              New Blank Workbook
            </button>
            <button
              type="button"
              data-testid="load-sample-btn"
              onClick={() => {
                controller.loadSampleWorkbook()
                setTimeout(() => formulaInputRef.current?.focus(), 0)
              }}
            >
              Open Sample Workbook
            </button>
          </div>
        </section>
      )}

      {view.snapshot.lastError && view.snapshot.status !== "recovery" && (
        <section className="banner banner-error" data-testid="error-banner" role="alert">
          <div className="banner-row">
            <div>
              <strong>Save / Edit Failed:</strong>{" "}
              <span data-testid="error-message">{view.snapshot.lastError}</span>
            </div>
            <div className="banner-actions">
              {view.canRetrySave && (
                <button
                  type="button"
                  className="primary-btn"
                  data-testid="retry-save-btn"
                  onClick={() => controller.retryLastSave()}
                >
                  Retry Save
                </button>
              )}
              <button
                type="button"
                data-testid="dismiss-error-btn"
                onClick={() => controller.clearError()}
              >
                Dismiss
              </button>
            </div>
          </div>
        </section>
      )}

      {(view.snapshot.status === "ready" || view.snapshot.status === "saving") && (
        <>
          <section className="toolbar">
            <div className="tool-group">
              <button
                type="button"
                data-testid="undo-btn"
                title={cmdDisabledTitle}
                disabled={!canRunSheetCmd || !view.snapshot.canUndo}
                onClick={() => controller.submitUndo()}
              >
                Undo
              </button>
              <button
                type="button"
                data-testid="redo-btn"
                title={cmdDisabledTitle}
                disabled={!canRunSheetCmd || !view.snapshot.canRedo}
                onClick={() => controller.submitRedo()}
              >
                Redo
              </button>
            </div>

            <div className="tool-group">
              <button
                type="button"
                data-testid="insert-row-btn"
                title={cmdDisabledTitle ?? "Insert a row above the selected cell"}
                disabled={!canRunSheetCmd}
                onClick={() => controller.submitInsertRows(activeCoord.row, 1)}
              >
                +Row
              </button>
              <button
                type="button"
                data-testid="delete-row-btn"
                title={cmdDisabledTitle ?? "Delete the selected row"}
                disabled={!canRunSheetCmd}
                onClick={() => controller.submitDeleteRows(activeCoord.row, 1)}
              >
                -Row
              </button>
              <button
                type="button"
                data-testid="insert-col-btn"
                title={cmdDisabledTitle ?? "Insert a column left of the selected cell"}
                disabled={!canRunSheetCmd}
                onClick={() => controller.submitInsertCols(activeCoord.col, 1)}
              >
                +Col
              </button>
              <button
                type="button"
                data-testid="delete-col-btn"
                title={cmdDisabledTitle ?? "Delete the selected column"}
                disabled={!canRunSheetCmd}
                onClick={() => controller.submitDeleteCols(activeCoord.col, 1)}
              >
                -Col
              </button>
            </div>

            <div className="tool-group">
              <label className="inline-label">
                Fill {activeKey} →
                <input
                  type="text"
                  className="small-input"
                  data-testid="fill-target-input"
                  value={fillTargetText}
                  onChange={(e) => setFillTargetText(e.target.value)}
                  placeholder="B2:B5"
                />
              </label>
              <button
                type="button"
                data-testid="fill-btn"
                title={cmdDisabledTitle}
                disabled={!canRunSheetCmd}
                onClick={handleFillSubmit}
              >
                Fill
              </button>
              <button
                type="button"
                data-testid="fill-down-btn"
                title={cmdDisabledTitle ?? "Fill selected cell 1 row down"}
                disabled={!canFillDownOne}
                onClick={handleFillDownOne}
              >
                Fill Down 1
              </button>
              <button
                type="button"
                data-testid="fill-diag-btn"
                title={cmdDisabledTitle ?? "Fill selected cell 1 row down and 1 column right"}
                disabled={!canFillDownRightOne}
                onClick={handleFillDownRightOne}
              >
                Fill +1R,+1C
              </button>
            </div>

            <div className="tool-group">
              <button
                type="button"
                data-testid="prev-rows-btn"
                disabled={view.rowOffset === 0}
                onClick={() =>
                  controller.setViewportOffset(view.rowOffset - VIEWPORT_ROWS, view.colOffset)
                }
              >
                Prev Rows
              </button>
              <span className="viewport-label" data-testid="viewport-range">
                R{view.rowOffset + 1}–{Math.min(bounds.maxRows, view.rowOffset + VIEWPORT_ROWS)}
              </span>
              <button
                type="button"
                data-testid="next-rows-btn"
                disabled={view.rowOffset + VIEWPORT_ROWS >= bounds.maxRows}
                onClick={() =>
                  controller.setViewportOffset(view.rowOffset + VIEWPORT_ROWS, view.colOffset)
                }
              >
                Next Rows
              </button>
              <button
                type="button"
                data-testid="prev-cols-btn"
                disabled={view.colOffset === 0}
                onClick={() =>
                  controller.setViewportOffset(view.rowOffset, view.colOffset - VIEWPORT_COLS)
                }
              >
                &lt; Cols
              </button>
              <button
                type="button"
                data-testid="next-cols-btn"
                disabled={view.colOffset + VIEWPORT_COLS >= bounds.maxCols}
                onClick={() =>
                  controller.setViewportOffset(view.rowOffset, view.colOffset + VIEWPORT_COLS)
                }
              >
                Cols &gt;
              </button>
              <input
                type="text"
                className="small-input"
                data-testid="jump-cell-input"
                value={jumpCellText}
                onChange={(e) => setJumpCellText(e.target.value)}
                onKeyDown={(e) => {
                  if (e.key === "Enter") handleJump()
                }}
                placeholder="Go (e.g. A100)"
              />
            </div>
          </section>

          <section className="formula-section">
            <div className="formula-bar">
              <span className="cell-badge" data-testid="active-cell-label">
                {activeKey}
              </span>
              <input
                ref={formulaInputRef}
                type="text"
                className={"formula-input" + (isEditingFormula ? " formula-input-active" : "")}
                data-testid="formula-input"
                aria-label={`Formula for ${activeKey}`}
                defaultValue={view.draft.text}
                onMouseDown={() => {
                  editingInBarRef.current = true
                }}
                onChange={(e) => {
                  if (isComposingRef.current) return
                  formulaRefTokenRef.current = null
                  formulaRefCoordRef.current = null
                  editingInBarRef.current = true
                  controller.updateDraftText(e.target.value)
                }}
                onCompositionStart={() => {
                  isComposingRef.current = true
                  formulaRefTokenRef.current = null
                  formulaRefCoordRef.current = null
                  editingInBarRef.current = true
                  controller.setComposing(true)
                }}
                onCompositionEnd={(e) => {
                  isComposingRef.current = false
                  controller.setComposing(false)
                  controller.updateDraftText(e.currentTarget.value)
                }}
                onKeyDown={handleFormulaKeyDown}
                onPaste={handleFormulaPaste}
                placeholder="Type a value or = then click cells (supports +, >, IF, IFERROR, SUM, $ refs)"
              />
              <button
                type="button"
                className="primary-btn"
                data-testid="commit-btn"
                disabled={!isReady}
                onClick={() => {
                  formulaRefTokenRef.current = null
                  controller.commitDraft()
                }}
              >
                {isSaving ? "Saving…" : "Commit"}
              </button>
              <button
                type="button"
                data-testid="discard-draft-btn"
                disabled={!view.draft.dirty || isSaving}
                onClick={() => {
                  formulaRefTokenRef.current = null
                  controller.revertDraft()
                }}
              >
                Discard
              </button>
              <span className="draft-meta" data-testid="draft-meta">
                v{view.draft.version}
                {view.draft.dirty ? " (unsaved)" : ""}
              </span>
            </div>
            <div className={"formula-hint" + (isEditingFormula ? " formula-hint-active" : "")}>
              {isEditingFormula
                ? `Formula mode (${activeKey}): click any cell to insert its reference (Shift+click for a range) · Enter to commit · Esc to cancel`
                : view.draft.dirty
                  ? `Unsaved edit in ${activeKey} — press Enter or Commit to save (Esc or Discard to cancel) before running toolbar actions`
                  : `Type = then click cells to build formulas · Supported: +, >, IF, IFERROR, SUM, $ refs · Tab/Enter to move · Paste TSV for bulk import`}
            </div>
          </section>

          <div className="grid-wrap">
            <table className="sheet-grid" data-testid="sheet-grid">
              <thead>
                <tr>
                  <th className="corner-header">#</th>
                  {colIndices.map((c) => (
                    <th key={c} className="col-header">
                      {colToLetters(c)}
                    </th>
                  ))}
                </tr>
              </thead>
              <tbody>
                {rowIndices.map((r) => (
                  <tr key={r}>
                    <th className="row-header">{r + 1}</th>
                    {colIndices.map((c) => {
                      const k = cellKey(r, c)
                      return (
                        <GridCell
                          key={k}
                          row={r}
                          col={c}
                          cellKeyStr={k}
                          model={view.cells.get(k)}
                          isSelected={r === activeCoord.row && c === activeCoord.col}
                          isReferenced={referencedKeys.has(k)}
                          onCellMouseDown={handleCellMouseDown}
                          onCellClick={handleCellClick}
                        />
                      )
                    })}
                  </tr>
                ))}
              </tbody>
            </table>
          </div>
        </>
      )}
    </div>
  )
}
