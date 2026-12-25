# Continuo Sheet — Browser Demo (`examples/sheet`)

React + TypeScript spreadsheet demo backed by `continuo-lemmascript/session`, `continuo-lemmascript/sheet`, and browser `localStorage`.

## Run locally

```bash
# From repo root:
npm run build
npm --prefix examples/sheet install
npm --prefix examples/sheet run dev
```

Query parameters:
- `?key=<storageKey>` — `localStorage` key (default: `continuo-sheet-v1`)
- `?saveDelayMs=<ms>` — optional simulated async storage latency (default: `0`, synchronous `localStorage.setItem`)

## Architecture & Limits

- **Session boundary (`DESIGN.md` §7):** `SheetSession` owns the committed workbook, revision, bounded undo/redo history (`maxHistory = 100`), and at most one serialized pending save. `BrowserSheetController` (`src/controller.ts`) owns the active cell draft, `draftVersion`, IME composition flag, viewport window, and `localStorage` calls.
- **Grid & viewport bounds:**
  - Workbook bounds (`DEFAULT_GRID_BOUNDS`): up to **1,000 rows × 26 columns** (`maxRangeCells = 10,000`).
  - Rendered viewport window: **30 rows × 8 columns** (240 visible cells per refresh) with Prev/Next row paging and Jump-to-Cell navigation, keeping per-commit UI snapshots scoped to visible roots plus the active cell.
  - Persistence: single JSON record (`PersistedWorkbookV1`) per key in `localStorage` (single-writer local contract; no cross-tab locking).

## Tested Chromium Environment (`npm run test:browser`)

Measured via headless Chromium (`159.0.8154.113`, macOS arm64) running against Vite dev mode with `<React.StrictMode>` enabled (`mounts = 2` on initial load):

| Metric | Measured Value |
|---|---|
| React `<StrictMode>` initial effect mounts | `2` (0 spurious `localStorage.setItem` writes on unused key or reload) |
| Native `localStorage` quota limit (UTF-16 chars) | ~`5,238,281` chars (~10 MiB) before `QuotaExceededError` |
| 1,000-cell TSV paste (`200 × 5` + `=SUM(A1:E200)`) | `25 ms` (`58,667` chars serialized JSON; ~1.1% of Chromium quota) |
| Single-click Undo of 1,000-cell paste | `47 ms` (restores prior sheet under a fresh revision) |
| Single-click Redo of 1,000-cell paste | `49 ms` |
| Full page reload & cold evaluation (1,001 cells) | `54 ms` |

Storage and editor behavior verified in real Chromium (`13/13` scenarios):
- **`QuotaExceededError` on edit or Undo:** committed cells, revision, undo/redo stacks, and the unsaved draft remain intact; clicking **Retry Save** once storage succeeds commits under a fresh revision and survives reload.
- **Corrupt stored JSON & denied `localStorage` access:** enters Recovery Mode without crashing (including when accessing `window.localStorage` itself throws `SecurityError`), preserves exact raw bytes untouched, and refuses `CreateNew` on an occupied key.
- **Uncommitted draft & boundary protection:** sheet-level commands (`Fill`, `+Row`/`-Row`, `+Col`/`-Col`, `Undo`/`Redo`) are disabled and guarded until an active draft is committed or discarded; out-of-bounds multi-cell pastes (e.g. `2 × 2` at `Z1000`) reject atomically with zero partial writes; jumping to off-screen populated cells refreshes the viewport immediately even at an unchanged revision.
- **Async pending save & IME composition:** committing `7` while a save is pending and typing `8` commits `7` without clearing `8`; active Chromium CDP IME composition (`ni` → `你好`) survives both observer refreshes and in-flight save acknowledgments with zero artifact characters.
