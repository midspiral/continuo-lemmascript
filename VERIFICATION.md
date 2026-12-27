# What is proved about `continuo-lemmascript`?

**Dafny proves that an incremental read gives the same answer as evaluating the current program from scratch.** This holds for every defined node after any finite history of modeled operations. Separate proofs cover spreadsheet reference rewrites. TLC checks a bounded Quint model of saving and recovery. Tests exercise the TypeScript session and the browser.

## What can change when the answer stays 7?

Start with `S = TRUE` and `L = R = 7`. Define `C = IF(S, L, R)` and `D = IFERROR(C, 99)`. Read only `D` after each edit.

| Revision | Edit | Direct reads of `C` in a fresh evaluation | Result of `D` |
| --- | --- | --- | --- |
| 1 | Initial definitions | `S, L` | `7` |
| 2 | Set `S` to false | `S, R` | `7` |
| 3 | Make `R` refer to `D` | `S, R` | `Cycle` |
| 4 | Set `S` to true | `S, L` | `7` |
| 5 | Give `L` the error `DIV0` | `S, L` | `99` |

At revision 2, `C` runs again and [records the new reads][opening]. Its value is still `7`, so it keeps `changedAt = 1`. The engine can reuse `D` without running its formula again. If `C` kept only its old list `S, L`, validation would skip `R` and miss the cycle `D → C → R → D` at revision 3.

At revision 4, `R` still refers to `D`, but evaluation takes the other branch. `IFERROR` catches the ordinary error at revision 5. It cannot catch a cycle.

**A cache timestamp can miss a visible change.** At revisions 2 and 4, the cached `changedAt` for `D` is 1. The [session test][observer] checks the published revision and outcome together so it sees `7 → Cycle → 7`.

## When is reuse sound?

Start with an empty engine. Apply any finite [sequence of edits, reads, cache clears and program resets][trace]. The **[main theorem][reachable]** says that for every node defined at the end, `getNode` agrees with [`evalFromScratch`][fresh]. A [well-formed program][program] defines every reference, even in untaken branches, and uses safe integer literals.

A *memo* stores a node’s value, the inputs it read in order, when the engine last checked the result (`verifiedAt`) and when the cached value last changed (`changedAt`). The [cache invariant][memo] requires a memo for every recorded dependency.

To reuse an older result, the engine checks that the definition is unchanged since `verifiedAt` and [validates the recorded reads in order][validate]. Each dependency must be current, with `changedAt` no later than the parent’s `verifiedAt`.

The [replay lemma][replay] explains why this works. If replaying a formula with a sequence of input values gives a result, and each input evaluates to that value from scratch, fresh evaluation of the formula gives **the same result and the same sequence of reads**.

| Question | Proved result and its scope |
| --- | --- |
| Does read order matter? | [Reading a defined node][read] in a valid state leaves the program and revision unchanged and the cache valid. Reading two nodes [in either order][order] gives each the same outcome. The theorem makes no claim about equality of the final caches. |
| Can a cached value hide a cycle? | A [cycle reached in fresh evaluation][cycle] forces the incremental attempt to abort. On [any abort][retry], the engine discards tentative cache changes, retries once from scratch and returns the original state with the retry’s outcome. |
| Which evaluator does the spreadsheet use? | [Reading a defined cell][cell] calls [`getNodeFast`][fast]. The explicit stack and recursive versions agree on the outcome, state, retry flag and counts of executed definitions, dependency checks and cache hits. The comparison excludes `peakFrames`. |
| Can the retry share work? | [Sharing completed results within one retry][sharing] preserves the fresh answer. The [iterative retry][fastretry] also agrees. In the [diamond test][diamond], each of 30 levels reads the previous level twice. |
| Do the fast update paths agree? | Iterative [batch updates][batch] and [program resets][reset] return the same results as their recursive counterparts. Reset requires a revision between 0 and `MAX_REVISION`. |

LemmaScript translates the [engine][engine] and [reference rewrites][sheetcore] from TypeScript to Dafny. The proofs rely on the translation and proof tools. Callers must use [safe integers][numbers] for numbers and leave expressions and engine state unmodified. Tests exercise JavaScript resource limits on [deep chains][deep] and [wide formulas][wide].

## Which cell should a formula read?

Put `7` in both `A1` and `A2`. Enter `=A1` in `B1` and fill down into `B2`. Both evaluators could agree on `7` even if the fill copied the wrong reference. The [binding test][binding] checks that `B2` contains `=A2` before and after a save and reload. Changing `A2` to `9` then makes `B2` show `9` while `B1` stays at `7`.

| Operation | What Dafny proves |
| --- | --- |
| Fill down one row | [Fill][fill] shifts each relative axis by the signed displacement. `$A1` becomes `$A2` and `A$1` stays `A$1`. A target outside the grid becomes a broken reference. |
| Insert a row above row 1 | A [structural edit][move] follows each surviving target [regardless of its dollar signs][dollar]. Even `$A$1` becomes `$A$2`. A lost target becomes a broken reference. |
| Insert or delete rows or columns through a range | The [new range][box] is the smallest rectangle enclosing the surviving cells in their new positions. An [interior row insertion][inside] expands the range when there is room. With no survivors, the range becomes a broken reference (`#REF!`). |

For in-bounds references and valid edits, [fill][filldepth] and [structural rewriting][movedepth] preserve formula depth. Tests check [parsing and printing][parse], [`SUM` compilation][sum] and [reload at the depth limit][depth]. An [independent grid of labeled cells][grid] checks where references land after structural edits.

## What if the browser closes during a save?

Suppose revision 1 is already saved and revision 2 is pending. The model separates the [storage write][write] from its [acknowledgment][ack]. The session publishes revision 2 only on acknowledgment. A [crash and reload][reload] before the write restores revision 1. After the write it restores revision 2, even if the acknowledgment never arrived. Reload clears both history stacks.

TLC exhaustively checks [five safety properties][safety] in a model with [two cells][bounds], [four possible edit batches][batches], revisions 0 through 4, up to two entries per history stack, at most six save attempts and one pending write at a time.

- Published values and revision agree with one complete commit. Revisions never go backwards.
- Undo and redo restore the original formulas, including `$` flags, at a fresh revision.
- A failed save preserves the commit and both stacks. A corrupt record or read error leaves storage untouched and puts the session in recovery.

[Trace replay][driver] compares the [TypeScript session][commit] with the model using simulated storage. The harness requires traces that [complete a redo with an absolute reference][redo].

The [browser adapter][host] reports success after `localStorage.setItem` returns. [Chromium tests][browser] exercise quota failures and retry. The demo assumes one writer per workbook. The checks establish neither eventual completion nor physical disk durability.

## Reproducing the checks

Follow the [CI setup][ci] and run these commands from the repository root. In a linked proof, `requires` gives the premises and `ensures` states the conclusion.

| Command | Evidence |
| --- | --- |
| `npm run build` and `npm test` | Type checks, [differential tests][oracle], [all 120 read orders][permutations] for the opening example, scale and session tests |
| `npm run verify:core` | LemmaScript translation and Dafny proofs for the engine and reference rewrites |
| `npm run quint:check` | Quint type checking, simulated traces and reachability witnesses |
| `npm run quint:verify` | Exhaustive TLC check within the session bounds |
| `npm run test:mutate` | [Reachability checks][probes] and [six deliberate faults][mutants], each checked against its target invariant alone |
| `npm run test:mbt` | Replay of session traces including failures and undo/redo histories |
| `npm run build:example` and `npm run test:browser` | Demo build and Chromium tests with browser storage |

[opening]: test/continuo.test.ts#L307 "opening 5-node example (D demanded only)"
[observer]: test/session.test.ts#L197 "observer snapshots distinguish"
[trace]: proofs/continuo_laws.dfy#L1914 "ghost function RunTrace("
[reachable]: proofs/continuo_laws.dfy#L1986 "lemma ReachableStateMatchesFromScratch("
[fresh]: src/continuo.ts#L599 "export function evalFromScratch("
[program]: proofs/continuo_laws.dfy#L69 "ghost predicate ProgramWellFormed("
[memo]: proofs/continuo_laws.dfy#L894 "ghost predicate ValidMemo("
[validate]: proofs/continuo_laws.dfy#L1242 "lemma ValidateDepsIncSound("
[replay]: proofs/continuo_laws.dfy#L874 "lemma {:fuel evalExprRef, 0, 0} ReplayToFromScratch("
[read]: proofs/continuo_laws.dfy#L1848 "lemma GetNodeMatchesFromScratch("
[order]: proofs/continuo_laws.dfy#L1888 "lemma QueryOrderIndependence("
[cycle]: proofs/continuo_laws.dfy#L1869 "lemma NoMaskedCycle("
[retry]: src/continuo.dfy#L858 "function getNode("
[cell]: src/sheet.ts#L1695 "const res: GetResult = getNodeFast("
[fast]: src/continuo.dfy#L1897 "method getNodeFast("
[sharing]: proofs/continuo_laws.dfy#L3197 "lemma RetryLocalSharingEquivalence("
[fastretry]: src/continuo.dfy#L1129 "method evalFromScratchFast("
[diamond]: test/continuo_m2.test.ts#L289 "30-level deep diamond"
[batch]: src/continuo.dfy#L1024 "method applyBatchFast("
[reset]: src/continuo.dfy#L1077 "method resetProgramFast("
[engine]: src/continuo.ts
[sheetcore]: src/sheet_core.ts
[numbers]: src/index.ts#L8 "export function numVal("
[deep]: test/continuo_m2.test.ts#L166 "stack safety: 10,000-node chain"
[wide]: test/sheet.test.ts#L989 "wide SUM with 5,000 and 50,000 scalar arguments"
[binding]: test/sheet.test.ts#L263 "fill binding example across save and reload"
[fill]: proofs/sheet_laws.dfy#L66 "lemma FillCellRefPerAxisSound("
[move]: proofs/sheet_laws.dfy#L321 "lemma RewriteCellRefStructSound("
[dollar]: proofs/sheet_laws.dfy#L345 "lemma RewriteCellRefStructIgnoresDollarFlags("
[box]: proofs/sheet_laws.dfy#L491 "lemma RewriteRangeRefStructBoundingBox("
[inside]: proofs/sheet_laws.dfy#L570 "lemma InteriorInsertRowsExpandsRange("
[filldepth]: proofs/sheet_laws.dfy#L231 "lemma FillFormulaPreservesDepth("
[movedepth]: proofs/sheet_laws.dfy#L654 "lemma RewriteFormulaStructPreservesDepth("
[parse]: test/sheet.test.ts#L96 "parse/print round-trips on supported formula syntax"
[sum]: test/sheet.test.ts#L714 "strict bounded SUM"
[depth]: test/sheet.test.ts#L934 "parser, validator, fill, structural rewrite, and reload agree"
[grid]: test/sheet.test.ts#L491 "independent physical labeled-grid oracle"
[write]: specs/session.qnt#L386 "action diskWriteCommits ="
[ack]: specs/session.qnt#L428 "action saveSucceeded ="
[reload]: specs/session.qnt#L518 "action crashAndReloadValid ="
[safety]: specs/session.qnt#L683 "val SnapshotMatchesCommittedInv:"
[bounds]: specs/session.qnt#L24 "pure val CELLS:"
[batches]: specs/session.qnt#L57 "pure val CANDIDATE_BATCHES:"
[driver]: test/session_mbt.mjs#L202 "function createSessionDriver("
[commit]: src/session.ts#L616 "committed: pending.candidateState,"
[redo]: test/session_mbt.mjs#L609 "milestones.redoCommittedWithAbsFlag >="
[host]: examples/sheet/src/controller.ts#L557 "this.resolveStorage().setItem("
[browser]: test/browser.test.mjs#L405 "QuotaExceededError on edit & undo, draft/history preservation, Retry & Reload"
[ci]: .github/workflows/verify.yml
[oracle]: test/continuo.test.ts#L956 "differential oracle fuzzer"
[permutations]: test/continuo.test.ts#L385 "all 120 permutations"
[probes]: scripts/mutate-session.mjs#L23 "const REACHABILITY_PROBES ="
[mutants]: scripts/mutate-session.mjs#L58 "const INDIVIDUAL_MUTANTS ="
