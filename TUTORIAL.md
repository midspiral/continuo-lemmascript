# Tutorial: How Continuo Works & How to Use It

**Assumes zero background in incremental computation (Salsa/Adapton), Dafny, LemmaScript, or Quint.**  
Time to read & run: ~15 minutes.

---

## 1. The Problem: Why Incremental Recomputation Is Harder Than Caching

Suppose you have a graph of formulas—a spreadsheet, a pricing calculator, a build graph, or derived application state. When one input changes, you want to recompute as little as possible while guaranteeing the **exact same answer** you would get by throwing away the cache and evaluating everything from scratch.

A naive memo table ("cache each node's value and invalidate downstream nodes when an input changes") breaks in surprisingly subtle ways once formulas contain conditionals (`IF`), errors (`IFERROR`), or potential cycles.

Consider five nodes (`S`, `L`, `R`, `C`, `D`):

```text
S = TRUE
L = 7
R = 7
C = IF(S, L, R)
D = IFERROR(C, 99)
```

Notice that `C` **mentions** three nodes (`S`, `L`, `R`), but only **reads** two on any given run. Now watch what happens when we read `D` after each of five edits:

| Revision | Edit | Fresh reads of `C` | Result of `D` | Why naive caches fail here |
|---|---|---|---|---|
| 1 | Initial definitions | `S`, `L` | `7` | Baseline: `C` read `S` (true) and `L` (7). |
| 2 | `S = FALSE` | `S`, `R` | `7` | `C` still returns `7`, so `D` does **not** need to re-run—**but** `C`'s recorded reads must update from `[S, L]` to `[S, R]`. |
| 3 | `R = D` | `S`, `R` | `Cycle` | If revision 2 kept the old reads `[S, L]`, the cache would never notice `R` changed and would silently return `7` instead of `Cycle`! |
| 4 | `S = TRUE` | `S`, `L` | `7` | `R = D` is still in the program, yet `D` is no longer cyclic! If a validator checks `C`'s old reads in the **wrong order** (`R` before `S`), it gets trapped in the cycle through `R` instead of seeing `S` flipped back to `TRUE`. |
| 5 | `L = #DIV/0!` | `S`, `L` | `99` | Ordinary errors (`DIV0`, `VALUE`, `REF`, ...) are caught by `IFERROR`; `Cycle` is a separate outcome and is never swallowed. |

That single 5-node history dictates the entire core design of Continuo:

> **Keep a node's old `changedAt` timestamp when recomputation produces an equal value (early cutoff). Always replace its recorded `deps` in exact execution order whenever it runs.**

---

## 2. How Continuo Works Under the Hood

### Revision-Stamped Pull (Salsa-Style Validation)

Continuo uses **demand-driven, revision-stamped pull** rather than maintaining reverse-dependency pointers:

- Every batch of edits bumps a single global `revision` counter and stamps each modified definition with `editedAt = revision`. **Writes never walk downstream dependents.**
- Each cached node stores one completed `Memo`:
  - `value`: the cached `Value`
  - `changedAt`: the last revision at which `value` actually changed
  - `verifiedAt`: the latest revision at which `value` was confirmed still valid
  - `deps`: the exact list of `NodeId`s read during evaluation, **in read order**

When you call `getNodeFast(state, "D")` at revision `rev`:
1. If `D` has a memo with `verifiedAt === rev`, return it immediately (**cache hit**).
2. If `D` has an older memo (`verifiedAt < rev`) and `D.editedAt <= verifiedAt`, walk `D.deps` **in recorded order**:
   - Recursively validate each dependency `dep`.
   - If `dep` returns `Cycle`, abort validation (a stale dependency order may have hit a newly formed loop) and **retry `D` from scratch** (`retried: true`).
   - If every `dep` now has `dep.changedAt <= D.verifiedAt`, none of `D`'s actual inputs changed! Stamp `D.verifiedAt = rev` and return the cached value **without re-executing `D`** (**early cutoff**).
   - As soon as any `dep` has `dep.changedAt > D.verifiedAt`, stop validating and recompute `D`.
3. When recomputing `D`, record its new `deps` in read order. If the new value equals the old cached value (`valueEq`), **preserve the old `changedAt`** so downstream nodes can still cut off early!

```text
Example of Early Cutoff on a 5,000-node chain:
  A (1 -> 2)  ──▶  B = Greater(A, 0)  ──▶  N1  ──▶  N2  ──▶ ... ──▶ N5000
                     re-runs: true == true!
                     B.changedAt stays at rev 1
                     N1..N5000 validate cleanly with ZERO formula executions!
```

### Stack-Safe Iteration & Transient Retry-Local Sharing

A plain recursive evaluator overflows the JavaScript call stack around ~3,000–5,000 chained cells. Continuo keeps a small recursive specification (`getNode` / `evalFromScratch`) for clean reasoning and provides an iterative engine (`getNodeFast` / `evalFromScratchFast`) proved **bit-for-bit equivalent** in Dafny:

- **Explicit heap stack:** Traversal runs in a loop over explicit frames, handling 10,000-node chains and 5,000-deep nested expressions with zero JS recursion (`stats.peakFrames` reports stack depth).
- **Transient retry-local sharing:** When validation triggers a from-scratch retry on a diamond-shaped graph (e.g., 30 levels deep where each level reads its child twice), naive unmemoized retry takes $2^{30}$ steps. During a retry, `evalFromScratchFast` shares completed results locally within that single retry pass—turning $2^{30}$ work into linear time while never polluting the persistent memo map on a cycle.

---

## 3. Hands-On: Using All Three Layers

Continuo splits into three zero-dependency entry points (`package.json` exports), so you can use the core incremental engine on its own or layer spreadsheets and local persistence on top.

First build `dist/` from a checkout:

```sh
npm install
npm run build
```

### 3.1 Layer 1: Core Incremental Engine (`continuo-lemmascript`)

The root export knows nothing about cells, A1 coordinates, or browsers—only named nodes and typed expressions (`litNum`, `litBool`, `litStr`, `litEmpty`, `litErr`, `ref`, `add`, `greater`, `ifExpr`, `ifError`, `blankToZero`).

Here is the opening 5-node history running directly on `getNodeFast` and printing `stats` at every revision:

```ts
import {
  applyBatchFast,
  createEngine,
  getNodeFast,
  ifError,
  ifExpr,
  litBool,
  litErr,
  litNum,
  ref,
} from "continuo-lemmascript"

function mustApply(state, updates) {
  const res = applyBatchFast(state, updates)
  if (!res.ok) throw new Error(res.reason)
  return res.state
}

// Revision 1: initial 5-node program
let state = mustApply(createEngine(), [
  { id: "S", expr: litBool(true) },
  { id: "L", expr: litNum(7) },
  { id: "R", expr: litNum(7) },
  { id: "C", expr: ifExpr(ref("S"), ref("L"), ref("R")) },
  { id: "D", expr: ifError(ref("C"), litNum(99)) },
])

let r = getNodeFast(state, "D")
state = r.state
// r.outcome -> Value(Num(7)), r.stats.defsExecuted === 4 (D, C, S, L; R untouched!)

// Revision 2: flip S -> false. C re-runs and still returns 7 (early cutoff for D!),
// while replacing C's recorded deps from [S, L] to [S, R].
state = mustApply(state, [{ id: "S", expr: litBool(false) }])
r = getNodeFast(state, "D")
state = r.state
// r.outcome -> Value(Num(7)), r.stats.cacheHits === 1 (D reused without re-running!)

// Revision 3: R = D introduces a demanded cycle through R
state = mustApply(state, [{ id: "R", expr: ref("D") }])
r = getNodeFast(state, "D")
state = r.state
// r.outcome -> { tag: "Cycle" }, r.stats.retried === true

// Revision 4: flip S -> true. R = D is still in the graph, but C no longer reads R!
state = mustApply(state, [{ id: "S", expr: litBool(true) }])
r = getNodeFast(state, "D")
state = r.state
// r.outcome -> Value(Num(7))

// Revision 5: ordinary error in L is caught by IFERROR (unlike Cycle)
state = mustApply(state, [{ id: "L", expr: litErr("DIV0") }])
r = getNodeFast(state, "D")
state = r.state
// r.outcome -> Value(Num(99))
```

Key details to keep in mind when using the engine directly:
- Every `ref(id)` must target a node defined in the resulting program (`applyBatchFast` rejects dangling references atomically without mutating state).
- Numbers are checked safe integers (`MIN_SAFE_INT..MAX_SAFE_INT`), overflowing checked addition to `Err("NUM")`.
- `Empty`, `0`, `false`, and `""` are distinct values.
- `getNodeFast` returns a new `state` carrying updated memos; always pass `r.state` forward to benefit from caching.

### 3.2 Layer 2: Spreadsheet Translation (`continuo-lemmascript/sheet`)

Why is spreadsheet logic a separate layer? Because **an evaluator that faithfully executes the wrong formula still gives the user the wrong answer.**

Suppose `A1 = 7`, `A2 = 7`, and `B1 = =A1`. If a buggy fill tool copies `=A1` literally into `B2`, both the incremental engine and a from-scratch evaluator happily return `7`—until you change `A2` to `9` and `B2` stays stuck at `7`.

`continuo-lemmascript/sheet` stores a **source AST** preserving per-axis relative vs. `$` absolute flags (`absRow`, `absCol`), proves coordinate shifts and structural row/column rewrites in [`src/sheet_core.ts`](src/sheet_core.ts), and compiles formulas into core engine expressions:

```ts
import {
  createSheet,
  fillRange,
  formatCellInput,
  getCellContent,
  insertRows,
  readCell,
  reloadSheet,
  serializeSheet,
  setCell,
  setCells,
} from "continuo-lemmascript/sheet"

// 1. Set A1=7, A2=7, B1==A1, C1==$A$1
const s1 = setCells(createSheet(), [
  { coord: { row: 0, col: 0 }, input: "7" },
  { coord: { row: 1, col: 0 }, input: "7" },
  { coord: { row: 0, col: 1 }, input: "=A1" },
  { coord: { row: 0, col: 2 }, input: "=$A$1" },
])
if (!s1.ok) throw new Error(s1.message)

// 2. Fill B1 down into B2 -> shifts relative row to "=A2"
const s2 = fillRange(s1.state, { row: 0, col: 1 }, { row: 1, col: 1 }, { row: 1, col: 1 })
if (!s2.ok) throw new Error(s2.message)
formatCellInput(getCellContent(s2.state.sheet, { row: 1, col: 1 })) // "=A2"

// 3. Save & reload preserves exact source AST and `$` flags
const reloaded = reloadSheet(serializeSheet(s2.state.sheet), s2.state.engine.revision)
if (!reloaded.ok) throw new Error(reloaded.message)

// 4. Edit A2 -> 9: B2 updates to 9 while B1 stays 7
const s3 = setCell(reloaded.state, { row: 1, col: 0 }, "9")
if (!s3.ok) throw new Error(s3.message)
readCell(s3.state, { row: 1, col: 1 }).outcome // Value(Num(9))

// 5. Structural insert above row 1 moves A1 -> A2;
//    `$` governs copying (fill), NOT structural edits, so C1 (`=$A$1`) moves to C2 and becomes `=$A$2`!
const s4 = insertRows(s3.state, 0, 1)
if (!s4.ok) throw new Error(s4.message)
formatCellInput(getCellContent(s4.state.sheet, { row: 1, col: 2 })) // "=$A$2"
readCell(s4.state, { row: 1, col: 2 }).outcome // Value(Num(7))
```

Supported v0.1 formula syntax: integers, strings (`"hello"`), booleans (`TRUE`/`FALSE`), error literals (`#DIV/0!`, `#REF!`, ...), relative & `$` absolute references, `+`, `>`, `IF(test, yes, no)`, `IFERROR(expr, fallback)`, and strict bounded `SUM(A1:A10, ...)` (skips blanks, rejects non-numeric text/booleans with `#VALUE!`).

### 3.3 Layer 3: Local Persistence Session (`continuo-lemmascript/session`)

`SheetSession` is a pure reducer `(state, action) -> { state, effects, rejectedReason }` with zero I/O. Your host (browser, Electron, Node CLI, tests) executes the returned `effects` (`WriteStorage`, `ClearDraftIfVersionMatches`, `NotifyObservers`) and feeds storage results (`LoadSucceeded`, `LoadFailed`, `SaveSucceeded`, `SaveFailed`) back in:

```ts
import {
  createSession,
  outcomeEq,
  readSessionSnapshot,
  reduceSession,
} from "continuo-lemmascript/session"

// Toy durable store (replace with localStorage, IndexedDB, filesystem, etc.)
const disk = new Map<string, string>()
const key = "budget"

function runEffects(state, effects, failNextWrite = false) {
  let cur = state
  for (const eff of effects) {
    if (eff.tag === "WriteStorage") {
      if (failNextWrite) {
        cur = reduceSession(cur, { tag: "SaveFailed", reqId: eff.reqId, error: "QuotaExceededError" }).state
      } else {
        disk.set(key, eff.serialized)
        cur = reduceSession(cur, { tag: "SaveSucceeded", reqId: eff.reqId }).state
      }
    }
  }
  return cur
}

// 1. Load an unused key -> stays "uninitialized" (never auto-writes!)
let session = reduceSession(createSession(), { tag: "LoadSucceeded", raw: disk.get(key) ?? null }).state
// session.status === "uninitialized"

// 2. Explicit CreateNew, then commit A1 = 10
session = reduceSession(session, { tag: "CreateNew" }).state
let tr = reduceSession(session, {
  tag: "SubmitSetCell",
  coord: { row: 0, col: 0 },
  input: "10",
  draftVersion: 1,
})
session = runEffects(tr.state, tr.effects)
// committed revision === 1, disk has serialized rev 1

// 3. Simulate a failed save (e.g. QuotaExceededError) on Undo:
//    committed value (10), revision (1), and undoStack stay 100% intact!
tr = reduceSession(session, { tag: "SubmitUndo" })
session = runEffects(tr.state, tr.effects, /* failNextWrite */ true)
// session.committed.engine.revision === 1, session.undoStack.length === 1

// 4. Retry Undo when storage recovers -> advances to FRESH revision 2 (never decreases!)
tr = reduceSession(session, { tag: "SubmitUndo" })
session = runEffects(tr.state, tr.effects, false)
const snap = readSessionSnapshot(session, [{ row: 0, col: 0 }]).snapshot
// snap.revision === 2, snap.outcomes.get("A1") -> Value(Empty)

// 5. Corrupt stored bytes on reload -> enters "recovery" with ZERO WriteStorage effects!
const corrupt = reduceSession(createSession(), { tag: "LoadSucceeded", raw: "{corrupt" })
// corrupt.state.status === "recovery", corrupt.state.preservedRaw === "{corrupt"
// corrupt.effects.some(e => e.tag === "WriteStorage") === false
```

Notice `outcomeEq(prevOutcome, nextOutcome)` for UI observers: in the 5-node example, `D` transitions `7 → Cycle → 7` with the same internal `changedAt` on both `7`s, so UI subscribers always key updates on `snapshot.revision` and compare displayed values with `outcomeEq`.

---

## 4. Try the Live Demo & See What Each Layer Verifies

Open the **[live interactive spreadsheet demo →](https://midspiral.github.io/continuo-lemmascript/)** (or run it locally with `npm --prefix examples/sheet install && npm run dev:example`).

Try these three quick checks in the demo:
1. Click **Open Sample Workbook**, then edit `B2` from `40` to `45` (`D2` updates from `95` to `100`, `E2` updates to `110`, and `F2` stays `"High"` via early cutoff).
2. Click an empty cell, type `=`, click `B2`, type `+`, click `C2`, and press `Enter` (click-to-reference formula entry; `Shift+click` inserts a range like `B2:B4`, and arrow keys also pick cells in formula mode).
3. Select `A1` and click **+Row**: `H2` (`10`) moves to `H3`, and `=D2 + $H$2` automatically rewrites to `=D3 + $H$3`. Click **Undo** to watch revision advance strictly while restoring the prior sheet.
4. Append `?saveDelayMs=500` to the URL, commit `7` in a cell, and immediately type `8` while `saving` is displayed: the ack commits `7` without wiping `8` from your editor (`draftVersion` guard).

### How the Verification Layers Fit Together

| Layer | Verified by | What it guarantees | What it does **not** prove |
|---|---|---|---|
| [`src/continuo.ts`](src/continuo.ts) | **LemmaScript → Dafny** (2,200 VCs, 0 axioms) | From-scratch equivalence, dependency closure, no hidden cycles, iterative refinement, retry-local sharing for *all* inputs | Wall-clock runtime, JS memory/allocation |
| [`src/sheet_core.ts`](src/sheet_core.ts) | **LemmaScript → Dafny** (52 VCs, 0 axioms) | Signed fill, structural insert/delete rewrites, range bounding boxes, AST depth preservation for *all* coordinates | Parser/printer/JSON serialization (`src/sheet.ts`) |
| [`src/session.ts`](src/session.ts) | **Quint + TLC** (43,756 states) + **6 individual mutants** + **2,800-trace MBT** | All 5 persistence/history safety invariants within explicit bounds, locked to real `SheetSession` | Unbounded history, liveness without host fairness |
| [`examples/sheet/`](examples/sheet/README.md) | **14 real Chromium Playwright tests** | React `<StrictMode>`, IME composition, `QuotaExceededError`, corrupt storage, large TSV paste, draft guards | Formal proof of DOM/React glue |

For every real bug caught *outside* those proof boundaries during development, see [RETROSPECTIVE.md](RETROSPECTIVE.md).

---

## 5. Hands-On Verification Experiments

### Experiment A: Watch TLC Catch 6 Injected Session Bugs Individually

If you have Java and `lemmascript-quint` installed, run the individual mutation & reachability suite:

```sh
npm run test:mutate
```

It first proves via TLC that the unmutated [`specs/session.qnt`](specs/session.qnt) reaches all 8 key scenarios (batch commit, `$`-flag undo, redo, failed save, corrupt load, read error on valid storage, crash before write, crash after write). Then it injects 6 targeted bugs—one at a time—and checks **only the single corresponding named invariant** for each bug, printing the shortest counterexample trace (for example, `HistoryBindingsPreservedInv` alone catching a dropped `absCol` `$` flag on undo, and `FailedLoadPreservesStorageInv` alone catching a storage read error that erases a valid workbook).

### Experiment B: Break a Coordinate Proof and Watch Dafny Reject It

If you have Dafny 4.11+ and a sibling `LemmaScript` checkout (`LEMMASCRIPT_ROOT`):

1. Open [`src/sheet_core.ts`](src/sheet_core.ts) and find `fillAxis`:
   ```ts
   const target = abs ? pos : pos + delta
   ```
2. Introduce the classic spreadsheet fill bug—ignore `delta` so relative references never shift:
   ```ts
   const target = pos
   ```
3. Run verification on just `src/sheet_core.ts` (takes a few seconds):
   ```sh
   node scripts/verify.mjs dafny src/sheet_core.ts
   ```
4. LemmaScript regenerates `src/sheet_core.dfy.gen` from your edited TypeScript, and Dafny immediately rejects the fill theorems (`FillCellRefPerAxisSound`, `FillMixedReferenceTable`, `FillCellRefInvertible`)—no test cases needed to find the broken case.
5. Revert the change with `git checkout -- src/sheet_core.ts` and re-run to see `52 verified, 0 errors` return.
