# Tutorial: How Continuo Works & How to Use It

*No background in incremental computation, Dafny, LemmaScript, or Quint assumed (~10 min).*

---

## 1. Why Incremental Recomputation Is Harder Than Caching

When an input changes in a formula graph, you want to reuse as much prior work as possible while guaranteeing the **exact same result** as recomputing everything from scratch. With `IF`, `IFERROR`, and potential cycles, naive memoization breaks quickly.

Take five nodes:

```text
S = TRUE,  L = 7,  R = 7,  C = IF(S, L, R),  D = IFERROR(C, 99)
```

`C` mentions three nodes, but reads only two on any run. Query `D` after each edit:

| Rev | Edit | Fresh reads of `C` | `D` | What goes wrong in a naive cache |
|---|---|---|---|---|
| 1 | Initial program | `S`, `L` | `7` | Baseline. |
| 2 | `S = FALSE` | `S`, `R` | `7` | `C` still returns `7` (so `D` can reuse its cache), **but** `C`'s recorded reads must update to `[S, R]`. |
| 3 | `R = D` | `S`, `R` | `Cycle` | Stale reads `[S, L]` from rev 2 would silently return `7` and hide the cycle. |
| 4 | `S = TRUE` | `S`, `L` | `7` | `R = D` still exists, but `C` no longer reads `R`. Validating `R` before `S` gets trapped in the stale cycle. |
| 5 | `L = #DIV/0!` | `S`, `L` | `99` | `IFERROR` catches ordinary errors (`DIV0`, `VALUE`, `REF`, ...), never `Cycle`. |

This decides the core rule: **preserve `changedAt` when recomputation returns an equal value (early cutoff), and always replace recorded `deps` in exact read order whenever a node runs.**

---

## 2. How the Engine Works

Continuo uses **revision-stamped pull** (no reverse-dependency pointers):

- **Writes** bump a global `revision` once and stamp each edited definition's `editedAt = revision`. They never walk dependents.
- **Memos** store `{ value, changedAt, verifiedAt, deps }` where `deps` is the exact ordered list of `NodeId`s read.
- **Reads (`getNodeFast(state, id)`):**
  1. If `verifiedAt === revision`, return the cached value (**cache hit**).
  2. Otherwise, if `editedAt <= verifiedAt`, validate each `dep` in `deps` **in recorded order**. If every `dep` has `dep.changedAt <= verifiedAt`, stamp `verifiedAt = revision` and skip re-running `id` (**early cutoff**).
  3. If validating a `dep` hits a cycle, abort validation and **retry `id` from scratch** (`retried: true`) with an empty active path.
  4. When recomputing `id`, record the new ordered `deps`. If the new value equals the old (`valueEq`), keep the old `changedAt` so downstream nodes still cut off early (e.g., changing `A` from `1` to `2` upstream of `B = Greater(A, 0)` re-runs `B` once and skips 5,000 downstream cells).

Because JS recursion overflows the call stack around ~3,000–5,000 chained nodes, `getNodeFast` / `evalFromScratchFast` run an **explicit heap frame stack** plus **transient retry-local sharing** (turning $2^{30}$ retry blowup on deep diamonds into linear time), proved bit-for-bit equivalent to the recursive spec in Dafny.

---

## 3. Using All Three Layers

Build `dist/` first (`npm install && npm run build`). All three exports are pure ES2022 with zero runtime dependencies.

### 3.1 Core Engine (`continuo-lemmascript`)

The root export knows only named nodes and typed expressions—no cells or DOM. Here is the 5-node history running on `getNodeFast`:

```ts
import {
  applyBatchFast, createEngine, getNodeFast,
  ifError, ifExpr, litBool, litErr, litNum, ref,
  type BatchUpdate, type EngineState,
} from "continuo-lemmascript"

const edit = (s: EngineState, u: BatchUpdate[]) => {
  const res = applyBatchFast(s, u)
  if (!res.ok) throw new Error(res.reason)
  return res.state
}

let s = edit(createEngine(), [
  { id: "S", expr: litBool(true) },
  { id: "L", expr: litNum(7) },
  { id: "R", expr: litNum(7) },
  { id: "C", expr: ifExpr(ref("S"), ref("L"), ref("R")) },
  { id: "D", expr: ifError(ref("C"), litNum(99)) },
])

let r = getNodeFast(s, "D"); s = r.state
// rev 1: Value(Num(7)), defsExecuted === 4 (D, C, S, L; R untouched)

s = edit(s, [{ id: "S", expr: litBool(false) }])
r = getNodeFast(s, "D"); s = r.state
// rev 2: Value(Num(7)), cacheHits === 1 (D reused via early cutoff; C deps -> [S, R])

s = edit(s, [{ id: "R", expr: ref("D") }])
r = getNodeFast(s, "D"); s = r.state
// rev 3: { tag: "Cycle" }, retried === true

s = edit(s, [{ id: "S", expr: litBool(true) }])
r = getNodeFast(s, "D"); s = r.state
// rev 4: Value(Num(7)) (R = D is untaken)

s = edit(s, [{ id: "L", expr: litErr("DIV0") }])
r = getNodeFast(s, "D"); s = r.state
// rev 5: Value(Num(99)) (ordinary error caught by IFERROR)
```

*(Every `ref` must target a defined node in the resulting program, numbers are checked safe integers, `Empty`/`0`/`false`/`""` are distinct, and threading `r.state` forward preserves memos.)*

### 3.2 Spreadsheet Translation (`continuo-lemmascript/sheet`)

A correct evaluator will faithfully compute the wrong answer if fill or row insertion rewrites a formula incorrectly. `continuo-lemmascript/sheet` keeps a source AST with per-axis `$` flags, proves coordinate transforms in [`src/sheet_core.ts`](src/sheet_core.ts), and compiles to engine expressions:

```ts
import {
  createSheet, fillRange, formatCellInput, getCellContent,
  insertRows, readCell, reloadSheet, serializeSheet, setCell, setCells,
} from "continuo-lemmascript/sheet"

const s1 = setCells(createSheet(), [
  { coord: { row: 0, col: 0 }, input: "7" },      // A1
  { coord: { row: 1, col: 0 }, input: "7" },      // A2
  { coord: { row: 0, col: 1 }, input: "=A1" },    // B1
  { coord: { row: 0, col: 2 }, input: "=$A$1" },  // C1
])
if (!s1.ok) throw new Error(s1.message)

// Fill B1 down into B2 -> shifts relative row to "=A2"
const s2 = fillRange(s1.state, { row: 0, col: 1 }, { row: 1, col: 1 }, { row: 1, col: 1 })
if (!s2.ok) throw new Error(s2.message)
formatCellInput(getCellContent(s2.state.sheet, { row: 1, col: 1 })) // "=A2"

// Reload preserves exact source AST & `$` flags; changing A2 -> 9 updates B2 to 9
const reloaded = reloadSheet(serializeSheet(s2.state.sheet), s2.state.engine.revision)
if (!reloaded.ok) throw new Error(reloaded.message)
const s3 = setCell(reloaded.state, { row: 1, col: 0 }, "9")
if (!s3.ok) throw new Error(s3.message)
readCell(s3.state, { row: 1, col: 1 }).outcome // Value(Num(9))

// Inserting a row above row 1 moves A1 -> A2; `$` governs fill, NOT structural edits!
const s4 = insertRows(s3.state, 0, 1)
if (!s4.ok) throw new Error(s4.message)
formatCellInput(getCellContent(s4.state.sheet, { row: 1, col: 2 })) // "=$A$2"
```

Supported syntax: integers, strings, `TRUE`/`FALSE`, error literals, relative/`$` refs, `+`, `>`, `IF`, `IFERROR`, and strict bounded `SUM` (skips blanks, rejects text/booleans with `#VALUE!`).

### 3.3 Local Persistence Session (`continuo-lemmascript/session`)

`SheetSession` is a pure `(state, action) -> { state, effects, rejectedReason }` reducer with zero I/O. Your host runs `WriteStorage` effects and reports `SaveSucceeded` / `SaveFailed` back by `reqId`:

```ts
import {
  createSession, outcomeEq, readSessionSnapshot, reduceSession,
  type SessionEffect, type SessionState,
} from "continuo-lemmascript/session"

const disk = new Map<string, string>()
const applyWrite = (state: SessionState, effects: readonly SessionEffect[], fail = false) => {
  let cur = state
  for (const eff of effects) {
    if (eff.tag !== "WriteStorage") continue
    if (fail) {
      cur = reduceSession(cur, { tag: "SaveFailed", reqId: eff.reqId, error: "QuotaExceededError" }).state
    } else {
      disk.set("budget", eff.serialized)
      cur = reduceSession(cur, { tag: "SaveSucceeded", reqId: eff.reqId }).state
    }
  }
  return cur
}

// Unused key stays "uninitialized" (0 writes) until explicit CreateNew
let ses = reduceSession(createSession(), { tag: "LoadSucceeded", raw: disk.get("budget") ?? null }).state
ses = reduceSession(ses, { tag: "CreateNew" }).state

let tr = reduceSession(ses, { tag: "SubmitSetCell", coord: { row: 0, col: 0 }, input: "10", draftVersion: 1 })
ses = applyWrite(tr.state, tr.effects) // rev 1 committed

// Failed save on Undo leaves committed cell (10), rev (1), and undoStack untouched
tr = reduceSession(ses, { tag: "SubmitUndo" })
ses = applyWrite(tr.state, tr.effects, true) // still rev 1, undoStack.length === 1

// Retry Undo -> commits under FRESH revision 2 (never decreases!)
tr = reduceSession(ses, { tag: "SubmitUndo" })
ses = applyWrite(tr.state, tr.effects, false)
const { snapshot } = readSessionSnapshot(ses, [{ row: 0, col: 0 }])
// snapshot.revision === 2, outcomeEq(snapshot.outcomes.get("A1"), { tag: "Value", value: { tag: "Empty" } })

// Corrupt storage enters "recovery" with 0 WriteStorage effects and preserved raw bytes
const bad = reduceSession(createSession(), { tag: "LoadSucceeded", raw: "{corrupt" })
// bad.state.status === "recovery", bad.state.preservedRaw === "{corrupt"
```

UI subscribers should refresh on `snapshot.revision` and compare displayed outcomes with `outcomeEq` (an internal `changedAt` cannot distinguish `7 -> Cycle -> 7`).

---

## 4. Try the Demo & Verification Experiments

Open the **[live spreadsheet demo →](https://midspiral.github.io/continuo-lemmascript/)** (or run locally via `npm --prefix examples/sheet install && npm run dev:example`):

- **Sample & early cutoff:** Click **Open Sample Workbook**, change `B2` from `40` to `45` (`D2`→`100`, `E2`→`110`, `F2` stays `"High"`).
- **Point-and-click formulas:** Type `=` in an empty cell, click `B2`, type `+`, click `C2`, press `Enter` (`Shift+click` builds ranges; arrows pick cells in formula mode).
- **Structural rewrite + undo:** Select `A1`, click **+Row** (`=D2 + $H$2` moves to `=D3 + $H$3`), then **Undo**.
- **Async `draftVersion` guard:** Add `?saveDelayMs=500` to the URL, commit `7`, and immediately type `8` while `saving`—`7` commits without clearing `8`.

See [README.md](README.md) for the full verification matrix and [RETROSPECTIVE.md](RETROSPECTIVE.md) for every bug caught outside the proved core. To see the verifiers catch bugs live:

- **TLC individual mutants (~1 min, needs Java + `lemmascript-quint`):** Run `npm run test:mutate` to watch TLC prove 8/8 reachability witnesses and catch 6/6 injected session bugs individually (e.g., dropped `$` flag on undo, or read error erasing a valid workbook).
- **Break a Dafny proof (~5 s, needs Dafny + `LEMMASCRIPT_ROOT`):** In [`src/sheet_core.ts`](src/sheet_core.ts) (`fillAxis`), change `const target = abs ? pos : pos + delta` to `const target = pos` and run `node scripts/verify.mjs dafny src/sheet_core.ts`. Dafny immediately rejects `FillCellRefPerAxisSound`, `FillMixedReferenceTable`, and `FillCellRefInvertible`. Revert with `git checkout -- src/sheet_core.ts`.
