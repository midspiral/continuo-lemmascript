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

interface GridCellProps {
  readonly row: number
  readonly col: number
  readonly cellKeyStr: string
  readonly model: CellRenderModel | undefined
  readonly isSelected: boolean
  readonly onSelect: (coord: CellCoord) => void
}

const GridCell = memo(function GridCell({
  row,
  col,
  cellKeyStr,
  model,
  isSelected,
  onSelect,
}: GridCellProps) {
  const display = model?.display ?? ""
  const formula = model?.formula ?? ""
  const isError = model?.isError ?? false
  return (
    <td
      className={
        "sheet-cell" +
        (isSelected ? " sheet-cell-selected" : "") +
        (isError ? " sheet-cell-error" : "")
      }
      data-testid={`cell-${cellKeyStr}`}
      data-formula={formula}
      title={formula ? `${cellKeyStr}: ${formula}` : cellKeyStr}
      onClick={() => onSelect({ row, col })}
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
  const [fillTargetText, setFillTargetText] = useState("B2")
  const [jumpCellText, setJumpCellText] = useState("")
  const [mountCount, setMountCount] = useState(0)

  // Sync draft text -> DOM input ONLY when NOT mid-IME composition!
  useLayoutEffect(() => {
    if (isComposingRef.current) return
    const el = formulaInputRef.current
    if (el && el.value !== view.draft.text) {
      el.value = view.draft.text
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

  const handleSelectCell = useCallback(
    (coord: CellCoord) => {
      const ok = controller.selectCell(coord, { commitDirty: true })
      if (ok) {
        formulaInputRef.current?.focus()
      }
    },
    [controller],
  )

  const handleFormulaKeyDown = (e: KeyboardEvent<HTMLInputElement>) => {
    // Never intercept Tab/Enter while IME composition is active!
    if (controller.isComposing() || e.nativeEvent.isComposing || e.keyCode === 229) return

    if (e.key === "Escape") {
      e.preventDefault()
      controller.revertDraft()
      return
    }

    if (e.key === "Enter" || e.key === "Tab") {
      e.preventDefault()
      if (isSaving) {
        // Serialized commits: keep draft untouched and do not submit while saving
        return
      }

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

      controller.selectCell(nextCoord, { commitDirty: false })
      formulaInputRef.current?.focus()
    }
  }

  const handleFormulaPaste = (e: ClipboardEvent<HTMLInputElement>) => {
    if (controller.isComposing()) return
    const text = e.clipboardData.getData("text/plain")
    if (!text.includes("\t") && !text.includes("\n")) {
      return
    }
    e.preventDefault()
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
          <span className="pill muted" data-testid="mount-count" title="React StrictMode mount count">
            mounts {mountCount}
          </span>
        </div>
        <div className="storage-tag" data-testid="storage-key">
          key: {view.storageKey}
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
        <section className="banner banner-init" data-testid="uninitialized-panel">
          <div>
            <strong>Unused storage key ({view.storageKey}).</strong>
            <div className="banner-detail">
              No workbook exists yet. Creating a new workbook starts at revision 0 without overwriting any stored record.
            </div>
          </div>
          <button
            type="button"
            className="primary-btn"
            data-testid="create-new-btn"
            onClick={() => {
              controller.createNewWorkbook()
              setTimeout(() => formulaInputRef.current?.focus(), 0)
            }}
          >
            Create New Workbook
          </button>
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
                disabled={!canRunSheetCmd || !view.snapshot.canUndo}
                onClick={() => controller.submitUndo()}
              >
                Undo
              </button>
              <button
                type="button"
                data-testid="redo-btn"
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
                disabled={!canRunSheetCmd}
                onClick={() => controller.submitInsertRows(activeCoord.row, 1)}
              >
                +Row
              </button>
              <button
                type="button"
                data-testid="delete-row-btn"
                disabled={!canRunSheetCmd}
                onClick={() => controller.submitDeleteRows(activeCoord.row, 1)}
              >
                -Row
              </button>
              <button
                type="button"
                data-testid="insert-col-btn"
                disabled={!canRunSheetCmd}
                onClick={() => controller.submitInsertCols(activeCoord.col, 1)}
              >
                +Col
              </button>
              <button
                type="button"
                data-testid="delete-col-btn"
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
                disabled={!canRunSheetCmd}
                onClick={handleFillSubmit}
              >
                Fill
              </button>
              <button
                type="button"
                data-testid="fill-down-btn"
                disabled={!canFillDownOne}
                onClick={handleFillDownOne}
              >
                Fill Down 1
              </button>
              <button
                type="button"
                data-testid="fill-diag-btn"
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

          <section className="formula-bar">
            <span className="cell-badge" data-testid="active-cell-label">
              {activeKey}
            </span>
            <input
              ref={formulaInputRef}
              type="text"
              className="formula-input"
              data-testid="formula-input"
              aria-label={`Formula for ${activeKey}`}
              defaultValue={view.draft.text}
              onChange={(e) => {
                if (isComposingRef.current) return
                controller.updateDraftText(e.target.value)
              }}
              onCompositionStart={() => {
                isComposingRef.current = true
                controller.setComposing(true)
              }}
              onCompositionEnd={(e) => {
                isComposingRef.current = false
                controller.setComposing(false)
                controller.updateDraftText(e.currentTarget.value)
              }}
              onKeyDown={handleFormulaKeyDown}
              onPaste={handleFormulaPaste}
              placeholder="Enter value or formula (=A1, =$A$1, =SUM(A1:A10)) or paste TSV"
            />
            <button
              type="button"
              className="primary-btn"
              data-testid="commit-btn"
              disabled={!isReady}
              onClick={() => controller.commitDraft()}
            >
              {isSaving ? "Saving…" : "Commit"}
            </button>
            <button
              type="button"
              data-testid="discard-draft-btn"
              disabled={!view.draft.dirty || isSaving}
              onClick={() => controller.revertDraft()}
            >
              Discard
            </button>
            <span className="draft-meta" data-testid="draft-meta">
              v{view.draft.version}
              {view.draft.dirty ? " (unsaved)" : ""}
            </span>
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
                          onSelect={handleSelectCell}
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
