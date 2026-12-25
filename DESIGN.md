# Continuo

**Proposed design for v0.1 of `continuo-lemmascript`, a TypeScript library with no runtime dependencies**

Continuo answers a question about a changing program. When an input or formula changes, which previous results can we still use? The contract is that every requested result agrees with evaluating the current program from scratch, whatever the edit history or the order of requests.

The first client is a local spreadsheet. The engine knows about named computations, values and reads. The spreadsheet knows what a cell address means, how to fill a formula down a column and what survives a deleted row.

The first milestone ends with the recursive engine and its correctness proof. The remaining milestones add stack-safe execution, spreadsheet editing and a browser demo. The proofs, model checks and measurements below are targets.

## 1. The example that decides the design

Consider five nodes. The letters here are node names.

```text
S = TRUE
L = 7
R = 7
C = IF(S, L, R)
D = IFERROR(C, 99)
```

The formula for `C` **mentions** three nodes. Each execution here **reads** two. The distinction matters even when both branches have the same value.

Read `D` after each edit. Each row starts from the preceding row.

| Revision | Edit | Direct reads of C in a fresh evaluation | D |
|---|---|---|---|
| 1 | Initial definitions | S, L | 7 |
| 2 | Set S to false | S, R | 7 |
| 3 | Replace R with the formula `=D` | S, R | Cycle |
| 4 | Set S to true | S, L | 7 |
| 5 | Set L to the ordinary error `DIV0` | S, L | 99 |

At revision 2, the engine must replace the reads of `C` even though it can reuse the result of `D`. At revision 3, keeping the old reads would hide the cycle through `R`. At revision 4, the formulas still contain a cycle, but evaluating `D` no longer follows it. Revision 5 distinguishes an ordinary error from a cycle.

**Keep the old change timestamp when the result is equal. Always record the new reads when a computation runs.**

This is the first acceptance test. It exercises branch selection, early cutoff, formula replacement, cycle detection and recovery in one history.

## 2. What belongs where

| Module | Owns | Evidence |
|---|---|---|
| `src/continuo.ts` | Definitions, reference evaluation, incremental reads and memo state | LemmaScript and Dafny proofs, differential tests |
| `src/sheet.ts` | Source formulas, addresses, edit planning and translation into engine definitions | Rewrite and binding proofs, independent examples, parser tests |
| `src/session.ts` | Atomic batches, undo, redo, persistence decisions and observer snapshots | Quint, bounded TLC checks, targeted mutations and model-based tests |
| `examples/sheet` | React, browser events, rendering and storage I/O | Chromium tests with the actual adapters |

Publish the engine at the package root and the spreadsheet code under `continuo-lemmascript/sheet`. Keep them in one repository. The engine has no imports from the sheet, session or browser. React and verification tools are development dependencies.

This split follows a [lesson from Fugue](https://github.com/midspiral/fugue-lemmascript/blob/794ecd6/LESSONS.md). A correct evaluator can faithfully execute the wrong edit. We need independent checks for the program the user meant to construct and the result the engine computes.

## 3. Reference semantics

A program is a finite map from stable node IDs to finite expressions. Every `Ref` must name a defined node in the resulting program. Check this after planning an entire batch, so definitions can refer to one another. An input is a literal definition. An edit can replace any definition, including changing a literal to a formula. A batch installs all definitions in one new revision. Reads never change the program or its revision.

The first proof uses a small expression language. Each additional operator must specify its read order, errors and equality rules before it enters the verified subset.

| Expression | Evaluation |
|---|---|
| `Lit(v)` | Return the tagged value. |
| `Ref(id)` | Record a direct read and evaluate the referenced definition. |
| `Add(a, b)`, `Greater(a, b)` | Evaluate and type-check each operand before starting the next. Stop on the first error or nonnumeric operand. |
| `If(test, yes, no)` | Evaluate the Boolean test, then exactly one branch. |
| `IfError(expr, fallback)` | Evaluate the fallback only if the first result is an ordinary error. |

Use tagged numbers, Booleans, strings, empty cells and ordinary errors. A type mismatch produces `Err(VALUE)`. A blank cell is a readable node with value `Empty`, so writing to it later can invalidate an earlier read. The spreadsheet compiles a broken reference to `Lit(Err(REF))`.

For the first proof, use safe integer inputs and checked addition. Reject unsupported numeric inputs at the adapter, normalize signed zero to zero and produce `Err(NUM)` on overflow. Compare values by tag and payload, including error codes. In particular, `Empty`, `0`, `false` and `""` are distinct. A later floating-point extension must settle rounding, NaN and signed-zero behavior for every operator before reusing the cutoff proof.

### Cycles

`EvalFromScratch(program, root)` starts with an empty active path. Entering a node already on that path aborts the entire read with `Cycle`. Pop the node on return. Reading a shared node twice along different paths is legal.

`Cycle` is a separate outcome. It cannot appear in a literal or be caught by `IfError`. This gives the spreadsheet an explicit policy for circular references without introducing a fixed-point solver.

- `A = IF(FALSE, A, 1)` returns 1.
- `A = IFERROR(A, 99)` returns `Cycle`.
- `A = IFERROR(Err(DIV0), 99)` returns 99.
- `A = Add(TRUE, Ref(A))` returns `Err(VALUE)` before reaching the self-reference.

The reference evaluator has no access to prior revisions or cached values. It records direct reads in execution order, including repeated reads. Keep it small enough to review independently of the optimized evaluator.

## 4. Incremental evaluation

Use **revision-stamped pull**, following [Salsa](https://salsa-rs.github.io/salsa/reference/algorithm.html). A write updates the changed definitions and advances the revision once. It never walks the graph of dependents. A reader requests a root, and the engine checks as much of its previous computation as needed.

This avoids maintaining reverse edges when a branch changes. It also means a read after an unrelated edit can revisit every dependency of the requested root. A viewport limits the roots we request, but a single visible formula can still depend on the whole sheet.

### State

```ts
interface Definition {
  readonly expr: Expr
  readonly editedAt: Revision
}

interface Memo {
  readonly value: Value
  readonly changedAt: Revision
  readonly verifiedAt: Revision
  readonly deps: readonly NodeId[]
}
```

The program owns definitions. The cache holds at most one completed memo per node. A formula edit advances `editedAt` even when all previous inputs are unchanged. A successful check advances `verifiedAt`. The engine advances `changedAt` when it first caches a value or replaces a cached value with a different one. This is the timestamp that callers use for early cutoff.

These timestamps describe observations. A node can go from 7 to 8 and back to 7 between reads. The engine need not discover the intermediate 8 to answer a request for the current revision.

### Reading a node at revision r

A root read sees a fixed program. It stages memo updates in a private overlay, consulting staged entries before older entries. It publishes the overlay only after a successful return, including an ordinary error result.

1. If the node is active, abort this attempt and follow the retry rule below. If its memo is already verified at `r`, return it.
2. Mark the node active. If its memo is missing or `editedAt > memo.verifiedAt`, go to step 5.
3. Otherwise validate the old direct reads in their original order. For each child, first bring its memo up to date. At the first child whose `changedAt > memo.verifiedAt`, stop validating and go to step 5. Do not visit the remaining old branches.
4. If every check passed, keep the value, reads and change timestamp. Set `verifiedAt = r` and go to step 6.
5. When evaluating, start a fresh list of reads and run the current expression. Record only the direct `Ref` calls made by this execution. Validation traffic and transitive reads do not belong in the list. Set `verifiedAt = r`. Keep the old `changedAt` if the new value equals the old value, otherwise set it to `r`. Install the fresh list in either case.
6. Remove the node from the active path, stage the memo and return it.

At revision 2 of the opening example, the memo for `C` becomes `{value: 7, changedAt: 1, verifiedAt: 2, deps: [S, R]}`. Checking `D` visits `C` and leaves the body of `D` unexecuted. Count those two kinds of work separately.

### Conservative retry on re-entry

Validation follows reads from an earlier execution. Only the current program's demanded reads define a cycle. For the first implementation, if any active node is encountered during validation or evaluation, discard the overlay and retry the original root **once** with an empty active path and no prior memos.

The retry follows the reference semantics using an explicit stack. In M2, retry-local sharing (a transient per-retry result map discarded on return, never published to memos) is a planned refinement with its own equivalence proof to avoid exponential blowup on diamond-shaped graphs. It publishes no memos. If a demanded read re-enters the active path, return `Cycle` immediately. A later edit can break the cycle, and the next request checks again. This costs an extra traversal on a retry and can repeat work across cyclic roots.

Node identities are stable within a cache epoch: never reuse an ID for an unrelated node while its old memos can survive, and never evict an individual memo independently of its dependents. The cache maintains a **dependency-closure invariant**: every `id` present in any cached memo's `deps` is defined in the current program and has a memo in the cache. Keep prior memos across ordinary definition edits so their stamps remain comparable, and clear the whole cache on structural remapping, node removal or reload. Reject revision overflow before publishing a change.

## 5. What to prove

For every state reachable by finite edits and reads, every valid root `k` and every legal query order, prove the following in LemmaScript and Dafny.

```text
get(state, k).outcome == EvalFromScratch(state.program, k)
```

Equality includes the value tag, error code and `Cycle` outcome. The theorem quantifies over all requests, including the first read after a change. Deterministic reference semantics then give query-order independence of results. Different demand orders can leave different caches.

The central proof is about reuse. A parent remembers an ordered list of reads. For the proof, associate each read with the value returned when the parent last ran. These values are proof data and need no runtime storage.

1. **Replay.** If the definition is unchanged and each recorded read returns the same value, execution takes the same branches, performs the same reads and returns the same value.
2. **Cache closure and timestamps.** Maintain the dependency-closure invariant across stable node identities (every `d` in `memo.deps` is defined and present in the cache; no independent memo eviction; wholesale cache clear on structural remapping or node removal). After validating a child, if its `changedAt` is no later than the parent's previous `verifiedAt`, its current value equals the value the parent read. Prove this across skipped revisions, equal-result recomputations and discarded attempts.
3. **Recomputation.** The new direct reads exactly match this execution. Keeping an old change timestamp preserves the timestamp property for callers. Updating the reads preserves it for future validations of this node.
4. **Cycles and termination.** A fresh evaluation follows only demanded edges. Prove that an incremental attempt that returns normally cannot mask a demanded cycle, and that retry discards all speculative changes. An active path has at most as many distinct IDs as the program. Combine that bound with structural descent through expressions and finite read lists. The incremental attempt can restart at most once.
5. **Stack safety.** Refine the recursive specification to explicit frames for expressions, node evaluation, validation and retry. Prove the iterative implementation returns the same outcome and commits the same memo updates for a given initial state and request. Test stack depth on the actual JavaScript runtime.

Keep the proof target free of application callbacks and ambient state. Pin Dafny and Z3 in CI, check generated proof artifacts and require zero assumed lemmas or added axioms. Any runtime index or optimization outside the proved code needs an explicit equivalence test against that code.

## 6. The spreadsheet client

### Preserve the formula users can edit

The workbook stores a source syntax tree with coordinates, independent absolute flags for each axis, range endpoints and explicit broken references. Save, reload and undo preserve this representation. The sheet compiles it into engine expressions, which may discard distinctions the evaluator never uses.

Suppose `A1` and `A2` both contain 7. Fill `B1 = A1` down one row. A faulty planner can leave `B2` pointing at `A1`. Both evaluators will return 7. Change `A2` to 9 and they will still agree on the wrong answer. Test the binding immediately, then test the result after the later edit.

The same problem appears with mixed references. All four formulas below initially read the same node.

| Source | Fill one row down and one column right |
|---|---|
| `=A1` | `=B2` |
| `=$A1` | `=$A2` |
| `=A$1` | `=B$1` |
| `=$A$1` | `=$A$1` |

Prove the fill rule per axis. Relative coordinates shift by the signed displacement (supporting fills in any direction, including up or left) and absolute coordinates stay fixed. An out-of-bounds target becomes `#REF!`. For v0.1, fill copies a single source cell across a target range; for overlapping fills, read the source from the pre-edit sheet. Defer multi-cell rectangular tiling beyond v0.1.

### Structural edits have a different rule

Inserting a row above row 1 moves the original `A1` to `A2`. A formula pointing to that cell must follow it, including an absolute reference such as `=$A$1`. The dollar signs govern copying. They do not pin an address during structural edits.

For each surviving formula and each surviving target, prove that rewriting then resolving finds the moved target. A deleted single-cell target becomes `#REF!`. For a rectangular range, take the smallest rectangle containing the moved survivors. This includes new rows inserted strictly inside the old range, contracts a partially deleted range and yields `#REF!` when nothing survives. Reject an edit that would silently move populated cells outside the supported grid.

For the first range operation, evaluate a bounded `SUM` in row-major order with checked addition starting at zero. Skip blanks, propagate ordinary errors and intentionally reject other nonnumeric values (including text cells) with `Err(VALUE)`. This strict rule is a deliberate v0.1 policy, diverging from spreadsheets that ignore text inside ranges. Stop on the first error. Define these rules in the reference evaluator before adding an optimized fold. Check the range limit before expanding it. Keep the source range intact for future edits.

Use static references for rewriting and formula inspection. Use actual reads for memo validation and cycle detection. An eventual `INDIRECT("A1")` must track address resolution as well as the target value. Inserting a blank first row changes the meaning of that string even if the former `A1` survives unchanged at `A2`. Defer computed addresses until this behavior is specified and tested.

## 7. Local session and persistence

`SheetSession` takes actions and returns a new state plus effects for the host to execute. It owns the committed workbook, its revision, undo and redo history, and at most one pending save. The browser owns the editor draft, event listeners and storage calls.

For the first demo, persist a single versioned workbook record in `localStorage`. Give each workbook one writer. A commit means the storage adapter acknowledged the write. This is a local application contract with no claim about physical disk durability or concurrent tabs.

| Action | Session behavior |
|---|---|
| Submit an edit or batch | Plan against the committed source, check limits, prepare the next revision privately and request one save. Keep the previous snapshot visible. |
| Matching save succeeds | Publish the candidate, advance the revision once, update history and notify observers once. All requested values come from this revision. |
| Save fails | Leave the committed workbook, revision and history unchanged. Retain the draft for retry and report the failure. |
| Undo or redo | Restore the selected source content through the same commit path under a fresh revision. Move history entries only on success. |
| Reload | Validate the schema, revision, limits and source formulas. Rebuild the engine without memos. Start a fresh undo history. |
| Storage read fails or data is invalid | Preserve the stored bytes and enter recovery. Create a new workbook only on an explicit request for an unused key. |

Serialize commits. Until the current save resolves, keep further typing in the draft and disable new submissions. Match completions by request ID and clear a draft only if its edit version still matches the submitted version. If a user submits 7 and then types 8 while the save is pending, the acknowledgment commits 7 and leaves 8 in the editor. After a restart, load the last successfully stored record, including a write that completed just before a crash.

**Observers follow published revisions.** In the opening example, a read can return 7, then `Cycle`, then 7 with the same cached `changedAt` on both successful reads. Use the revision to refresh visible roots and compare the displayed outcomes when suppressing redundant renders. An internal cache stamp cannot tell a subscriber what it last saw.

## 8. Implementation and verification plan

Each milestone has a result that can be reviewed independently.

### M1 · Recursive engine and proof

The primary acceptance criterion for M1 is the mechanized LemmaScript and Dafny proof of from-scratch equivalence (`get(state, k).outcome == EvalFromScratch(state.program, k)`) from §5, including the cache dependency-closure invariant and the explicit obligation that a normal, memo-reusing return cannot conceal a demanded cycle.

Implement the reference semantics, incremental reads and the reuse proof in §5. Run the opening history with only `D` demanded, then with each of the 120 permutations of the five roots at every revision. Include a same-valued formula replacement, a diamond with a shared input, a self-reference in an untaken branch and a cycle that disappears after an edit.

Use an independent TypeScript oracle on small generated programs. Vary both edits and requested roots, including long stretches without reading a changed input. Compare outcomes after each request, inspect direct reads after recomputation and retain failing seeds as small deterministic tests.

### M2 · Iterative engine and costs

Prove the explicit-stack refinement and retry-local sharing equivalence before connecting the engine to a UI. Exercise a 10,000-node chain, deeply nested expressions, a deep cycle that later breaks, a deep diamond-shaped dependency graph triggering retry (e.g. 30 levels deep) and a 50,000-node batch. Avoid recursion and unbounded argument spreading on every path, including retry.

Measure definitions executed, dependencies checked, cache hits, retries, peak frames and elapsed time. Warm a 5,000-node chain downstream of `B = Greater(A, 0)`, change `A` from 1 to 2 and demand the tail. Require one execution of `B` and zero downstream formula executions. Report validation work even when the execution count is zero.

### M3 · Spreadsheet translation

Implement parsing, printing, fill and structural editing in the sheet module. Prove the coordinate transformations. Test parse/print round trips on supported syntax, including mixed references. Compare rewritten targets against an independent grid of labeled cells that physically move under edits. Run the fill example across save and reload. A test that sends the same incorrectly rewritten formula to both evaluators cannot check the planner.

### M4 · Session and browser

Model a small workbook in Quint. Bound cells, values, revision count, history depth and pending writes explicitly. Give the model a fresh evaluation function independent of the implementation. Include failed writes, corrupt loads and restarts on either side of a successful write.

| Safety property | Targeted change the individual check must catch |
|---|---|
| A published snapshot agrees with one complete committed program | Publish one cell from a pending batch early |
| Revisions never decrease for the same workbook | Restore the old revision number on undo |
| Undo and redo restore the intended source bindings | Drop an absolute flag when restoring a formula |
| A failed save preserves the previous commit and history | Pop undo history before the write succeeds |
| A failed load preserves the stored record | Save a blank workbook after a parse error |

Run TLC on the bounded model. For each row, check the named property alone against its mutant and inspect the witness. Confirm the original model can reach the relevant action. Replay generated traces through the real session, comparing formulas, values, revisions, effects and stored records. A bounded safety check gives no eventual-delivery guarantee. Specify fairness and completion assumptions separately if asynchronous work is added.

Run the React demo in Chromium with real storage. Cover fill, mixed references, rapid Tab and Enter, IME composition during a refresh, StrictMode remount, quota failure, retry and reload. Exercise a large paste followed by undo. Record the actual limits and storage behavior of the tested environment.

## 9. Scope after the first release

The initial release targets synchronous, deterministic computation and a local single-writer demo. Defer arbitrary JavaScript closures, full floating-point semantics, `INDIRECT`, compressed range indexes, worker scheduling and collaboration beyond v0.1. Each introduces a new obligation. For example, a worker must establish that its result still belongs to the current revision, and a host callback must account for every external read.

## Reading behind the design

- [Peter Sestoft, *A Spreadsheet Core Implementation in C#*, §§1.6 and 1.7.6](https://web.archive.org/web/20260329234526/https://studwww.itu.dk/~sestoft/funcalc/ITU-TR-2006-91.pdf#page=14) distinguishes static references, dynamic reads and conditional cycles.
- [Mokhov, Mitchell and Peyton Jones, *Build Systems à la Carte*, §§2.2 and 4.2.2](https://simon.peytonjones.org/assets/pdfs/build-systems-original.pdf) separates dependency discovery from the decision to rebuild.
- [Hammer et al., *Adapton*, §5](https://matthewhammer.org/adapton/adapton-pldi2014.pdf) describes demand-driven computation and the replacement of dependencies during reevaluation.
- [Salsa's red-green algorithm](https://salsa-rs.github.io/salsa/reference/algorithm.html) motivates revisions and backdating. The [Rust compiler guide](https://rustc-dev-guide.rust-lang.org/queries/incremental-compilation.html) illustrates why a validator must respect the original read order.
