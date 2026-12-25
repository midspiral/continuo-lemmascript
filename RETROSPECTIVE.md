# Retrospective: What Proofs Held Up and What Still Broke (M1–M4)

This note records what held up—and every concrete bug that slipped past our first pass—while building `continuo-lemmascript` across four externally reviewed milestones (**M1** recursive engine, **M2** iterative engine, **M3** spreadsheet translation, **M4** session state machine and browser demo).

## What Held Up

- **Zero counterexamples inside the Dafny core.** Across 2,252 Dafny verification conditions (2,200 in [`src/continuo.ts`](src/continuo.ts) / [`proofs/continuo_laws.dfy`](proofs/continuo_laws.dfy) and 52 in [`src/sheet_core.ts`](src/sheet_core.ts) / [`proofs/sheet_laws.dfy`](proofs/sheet_laws.dfy), zero axioms), independent evaluators, 220,984+ differential reads, 211,968+ coordinate/fill checks, and 5,000-action randomized session histories found no violation of any proved theorem.
- **Separating coordinate translation paid off early.** Proving signed fill and structural row/column rewrites in [`src/sheet_core.ts`](src/sheet_core.ts) prevented silent intent bugs (such as leaving `=A1` unshifted during fill or losing `$` flags across undo/reload) before the browser UI existed.
- **A pure session reducer kept exhaustive TLC cheap.** Isolating persistence and history in [`src/session.ts`](src/session.ts) kept the bounded Quint model ([`specs/session.qnt`](specs/session.qnt)) to 43,756 distinct states (~1 s in TLC), making individual per-invariant mutation checking practical on every run.

## Concrete Bugs Caught Outside the Proved Core

Every significant bug caught during review and hands-on testing lived at a runtime, translation, model-coverage, or UI-adapter boundary:

### 1. Functional Equivalence Does Not Bound Allocation or JS Stack Depth (M2–M3)
- **Quadratic copying on cache hits (M2):** `copyMemo` copied a node's entire dependency array on every cache hit—proved equivalent in Dafny, yet copying 64 million array entries across 8,000 hits on a 3-node graph. Sharing immutable dependency lists reduced that to zero.
- **Wide `SUM` call-stack overflow (M3):** Recursive argument-list helpers in [`src/sheet_core.ts`](src/sheet_core.ts) verified cleanly in Dafny but blew the JavaScript stack on a 5,000-argument `SUM` during fill. Rewriting them with `.map()` (lowered by LemmaScript to native Dafny `seq` comprehensions) handled 50,000 arguments stack-safely and simplified the proofs.

### 2. Transformation-Induced Reload Failure (M3)
- **Parser vs. loader depth skew (M3):** A 258-term addition evaluated cleanly in memory but failed reload with `Invalid formula AST`. Worse, `SumRange` had depth 0 while `#REF!` had depth 1, so a fill or row deletion could turn an already-reloadable workbook into an unreadable one.
- **Fix:** Unified all three checks on one iterative `formulaAstDepth` and proved `FillFormulaPreservesDepth` and `RewriteFormulaStructPreservesDepth` in [`proofs/sheet_laws.dfy`](proofs/sheet_laws.dfy). Also added a `STALE_PLAN` guard in `applySheetPlan` for callers retaining plans across edits.

### 3. Verification Blind Spots in the Session Model and MBT (M4)
- **Individual invariant check missing a sibling fault branch:** Checking `FailedLoadPreservesStorageInv` alone caught mutant M5 (overwriting corrupt JSON with a blank workbook), yet TLC still accepted mutant M6 (erasing a valid stored workbook during `loadReadError`) because the invariant tracked only `hadCorruptLoad`. Generalizing to `hadLoadFault` plus a pre-fault storage snapshot closed both branches (8/8 reachability probes, 6/6 individual mutants caught).
- **Per-action MBT coverage hiding completion starvation:** Our first 2,000-trace replay reported `submitRedo: 6` and `saveSucceeded: 449` and passed—yet **zero** redos actually completed because terminal load faults and crashes kept cutting traces short, allowing a broken redo implementation to pass. Adding an 800-trace `stepHistoryFocus` pass and explicit semantic milestone assertions (`202` completed redos, `42` restoring `$` flags, `166` redo save failures across 2,800 traces / 25,120 steps) closed the gap.

### 4. Host-Adapter Shortcuts Creating Silent Data Loss Over a Verified Reducer (M4)
- **Uncommitted draft vs. committed sheet:** Clicking **Fill Down 1** or **Delete Row** while an unsaved draft sat in `A1` acted on the *committed* blank cell, wiping `A2 = 99`. Disabling and controller-guarding sheet-level commands until a draft is committed or discarded eliminated the mismatch.
- **Silent clamping and truncation:** Clamping `Math.min(maxRows - 1, row + 1)` turned diagonal fill from `A1000` into overwriting `B1000`; `break`ing out of an out-of-bounds paste loop silently committed 1 of 4 cells at `Z1000`. Removing both shortcuts lets the UI disable out-of-bounds buttons and lets `planSetCells` reject out-of-bounds pastes atomically.
- **Cache key and storage-getter assumptions:** Keying the viewport cell cache on `revision` alone (omitting `(rowOffset, colOffset)`) left off-screen populated cells (`A31`) blank on jump; reading `window.localStorage` eagerly in the controller constructor crashed before Recovery Mode could mount when a browser denied the property getter.

### 5. Automated Browser Tests vs. Hands-On Use (M4)
- Thirteen green Playwright scenarios still missed three immediate usability failures when a human opened the demo: a jargon-heavy initial screen, typing `=` and clicking a cell (which attempted to commit `"="` and threw a position-0 parse error), and pressing `ArrowUp` expecting grid movement rather than text-cursor movement. Adding click/arrow formula reference picking, full arrow navigation, and a sample workbook resolved all three (covered by Chromium Test 14).

## Summary

Formal proofs in Dafny and bounded TLC reliably pinned down the incremental evaluator, coordinate algebra, and persistence reducer—so whenever a bug surfaced, we knew immediately which boundary assumption had failed. The bugs that remained were overwhelmingly about **boundary consistency** (parser vs. loader depth, committed state vs. visible draft, out-of-bounds truncation, fault-branch coverage in specs, and completion coverage in MBT) plus **real-runtime ergonomics** (JS stack depth, allocation, storage getters, and human spreadsheet expectations).
