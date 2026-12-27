# `continuo-lemmascript`

[![Verify](https://github.com/midspiral/continuo-lemmascript/actions/workflows/verify.yml/badge.svg)](https://github.com/midspiral/continuo-lemmascript/actions/workflows/verify.yml)
[![Live Demo](https://img.shields.io/badge/Live%20Demo-GitHub%20Pages-2563eb)](https://midspiral.github.io/continuo-lemmascript/)

**Continuo is a formally verified incremental computation engine for TypeScript, demonstrated through an interactive spreadsheet with verified reference rewriting and a model-checked persistence protocol.**

**[Try the live interactive spreadsheet demo →](https://midspiral.github.io/continuo-lemmascript/)** · [Tutorial](TUTORIAL.md) · [What is proved?](VERIFICATION.md) · [Design](DESIGN.md) · [Retrospective](RETROSPECTIVE.md)

Built with [LemmaScript](https://github.com/midspiral/LemmaScript), [Dafny](https://dafny.org/), and [Quint](https://quint-lang.org/), with zero runtime dependencies. Published as an open-source research and engineering showcase (not a stability commitment for the public API or npm distribution; see [`examples/sheet/README.md`](examples/sheet/README.md) for local demo instructions and measured Chromium limits).

## Architecture

`continuo-lemmascript` separates three independent obligations across three entry points (`package.json` exports), all portable ES2022 with zero runtime dependencies:

1. **Incremental engine (`continuo-lemmascript` — [`src/continuo.ts`](src/continuo.ts)):** Demand-driven, revision-tracked memoization with dynamic dependency discovery, early cutoff, ordered validation, conditional cycle handling, verified checked arithmetic/comparison/equality/min-max binary operators (`Add`, `Sub`, `Mul`, `Div`, `<`, `<=`, `>`, `>=`, `==`, `!=`, `Min`, `Max`, `If`, `IfError`, `BlankToZero`), stack-safe explicit-frame iteration, and transient retry-local sharing. Has zero spreadsheet or DOM knowledge.
2. **Spreadsheet translation (`continuo-lemmascript/sheet` — [`src/sheet_core.ts`](src/sheet_core.ts), [`src/sheet.ts`](src/sheet.ts)):** Source formula ASTs with independent relative/absolute (`$`) flags per axis, parsing/printing, single-source signed fill, structural row/column insert & delete rewriting, strict bounded `SUM` compilation, canonical depth checks, stale-plan protection, and lossless JSON serialization.
3. **Local session & persistence (`continuo-lemmascript/session` — [`src/session.ts`](src/session.ts)):** Pure `(state, action) -> { state, effects, rejectedReason }` state machine owning the committed workbook, monotone revision, bounded undo/redo history, and at most one serialized pending save. The browser demo ([`examples/sheet/`](examples/sheet/README.md)) owns only the active draft, `draftVersion`, IME state, viewport window, and `localStorage` I/O.

## Verification Scope & Boundaries

See [What is proved?](VERIFICATION.md) for worked examples and links to the proofs, model and tests.

- **Proved in Dafny (all inputs, zero `assume`s / zero `axiom`s):** Only [`src/continuo.ts`](src/continuo.ts) (incremental computation engine) and [`src/sheet_core.ts`](src/sheet_core.ts) (coordinate arithmetic, signed fill, structural insert/delete rewrites, range bounds, and AST depth preservation) are translated via LemmaScript and verified directly in Dafny (`src/*.dfy` is additions-only over `src/*.dfy.gen`).
- **Model-checked in bounded TLC + MBT replay (not unbounded Dafny proofs):** [`src/session.ts`](src/session.ts) is verified against [`specs/session.qnt`](specs/session.qnt) within explicit finite bounds (2 cells, revisions `0..4`, history depth `2`, at most 1 pending save) with 6 individual targeted-invariant mutants and 2,800 replayed traces. Bounded safety checking provides no liveness or eventual-delivery guarantee without a host weak-fairness assumption on async storage resolution.
- **Tested (not formally proved):** Formula parsing/printing/compilation/serialization in [`src/sheet.ts`](src/sheet.ts) and the React/`localStorage` host adapter in [`examples/sheet/`](examples/sheet/README.md) are checked by differential/physical-grid oracle tests and 14 real Chromium Playwright tests.

**Demo storage model:** The interactive demo ([`examples/sheet/`](examples/sheet/README.md)) persists a single versioned JSON record (`PersistedWorkbookV1`) per key in browser `localStorage` under a **local, single-writer contract** — one tab/writer per workbook, where a commit means `localStorage.setItem` succeeded. It makes no claim about physical disk durability, cross-tab concurrency, or multi-user collaboration.

| Layer | Artifact | Scope & Verified Result |
|---|---|---|
| Engine semantics & refinement | [`src/continuo.ts`](src/continuo.ts), [`src/continuo.dfy`](src/continuo.dfy), [`proofs/continuo_laws.dfy`](proofs/continuo_laws.dfy) | **2,621 Dafny VCs, 0 errors, 0 axioms** (Dafny 4.11.0 + Z3 4.16.0). Proves from-scratch equivalence (`get(state, k).outcome == EvalFromScratch(state.program, k)`), cache dependency-closure invariant, no concealed demanded cycles, explicit-stack refinement (`evalFromScratchFast`, `readNodeIncFast`, `getNodeFast`), and retry-local sharing equivalence. |
| Spreadsheet coordinate rewrites | [`src/sheet_core.ts`](src/sheet_core.ts), [`src/sheet_core.dfy`](src/sheet_core.dfy), [`proofs/sheet_laws.dfy`](proofs/sheet_laws.dfy) | **52 Dafny VCs, 0 errors, 0 axioms**. Proves per-axis signed fill shifts, structural row/column insert & delete target preservation (`rewrite -> resolve == move`), range expansion/contraction/`#REF!`, and formula AST depth preservation across fill and structural rewrites. |
| Session protocol (bounded TLC) | [`specs/session.qnt`](specs/session.qnt) | **115,298 generated / 43,756 distinct states, depth 19, 0 violations**. Exhaustively checks all 5 named safety invariants across 2 cells, revisions `0..4`, history depth `2`, failed writes, corrupt loads, storage read errors, and crashes on both sides of a disk write. |
| Individual mutation & reachability | [`scripts/mutate-session.mjs`](scripts/mutate-session.mjs) | **8/8 reachability probes** proved via TLC; **6/6 targeted mutants** caught by their single named invariant **alone** (early partial publish, non-monotone undo revision, dropped `$` flag on undo, eager undo pop on failed save, blank overwrite on corrupt load, and storage erasure on read error). |
| Real-session MBT replay | [`test/session_mbt.mjs`](test/session_mbt.mjs) | **2,800 traces / 25,120 verified steps** (`2,000` full-fault + `800` history-focus, `0` mismatches, including `202` completed redos and `42` completed `$`-flag redos), comparing exact formulas, independent outcomes, revisions, undo/redo stacks, effects, and stored JSON records. |
| Unit, oracle & scale tests | [`test/`](test/) | **34/34 passed**: 120 query-order permutations on the opening example, verified `BinOp` edge-case suite (truncating division, overflow, `-0`, polymorphic equality, short-circuit, early cutoff), 250-seed differential oracle fuzzer, 10,000-node chain/cycle, 5,000-deep `BinOp` nesting, 30-level retry diamond, 50,000-node batch, 50,000-arg wide `SUM`, 200-seed physical labeled-grid structural oracle, and session reducer tests. |
| Real Chromium E2E | [`test/browser.test.mjs`](test/browser.test.mjs), [`examples/sheet/`](examples/sheet/README.md) | **14/14 passed** in headless Chromium (`159.0.8154.113`) against Vite dev mode with `<React.StrictMode>` (`mounts = 2`) and real `localStorage` (welcome/sample workbook, click/arrow formula reference picking, full arrow navigation, fill, mixed refs, `+Row`, boundary fill guards at `A1000`/`Z1`, rapid `Tab`/`Enter`, async `draftVersion`, CDP IME `ni -> 你好`, `QuotaExceededError` + retry, corrupt load, denied `localStorage` getter, uncommitted draft guard, viewport jump, OOB paste rejection, 1,000-cell TSV paste + Undo/Redo/Reload). |

## Usage

Build `dist/` first (`npm run build`), or consume from a workspace/GitHub dependency:

### 1. Incremental engine (`continuo-lemmascript`)

```ts
import {
  applyBatchFast,
  createEngine,
  getNodeFast,
  greater,
  ifExpr,
  lit,
  ref,
} from "continuo-lemmascript"

const s0 = createEngine()
const b1 = applyBatchFast(s0, [
  { id: "A", expr: lit({ tag: "Num", value: 1 }) },
  { id: "B", expr: greater(ref("A"), lit({ tag: "Num", value: 0 })) },
  { id: "C", expr: ifExpr(ref("B"), lit({ tag: "Str", value: "pos" }), lit({ tag: "Str", value: "nonpos" })) },
])
if (!b1.ok) throw new Error(b1.reason)

const r1 = getNodeFast(b1.state, "C")
// r1.outcome -> { tag: "Value", value: { tag: "Str", value: "pos" } }

// Changing A from 1 to 2 recomputes B (same boolean value -> early cutoff),
// so C validates cleanly with 0 formula executions!
const b2 = applyBatchFast(r1.state, [{ id: "A", expr: lit({ tag: "Num", value: 2 }) }])
if (!b2.ok) throw new Error(b2.reason)

const r2 = getNodeFast(b2.state, "C")
// r2.outcome -> { tag: "Value", value: { tag: "Str", value: "pos" } }
// r2.stats.defsExecuted === 2 (A and B only; 0 executions of C), r2.stats.cacheHits === 1
```

### 2. Spreadsheet translation (`continuo-lemmascript/sheet`)

```ts
import { createSheet, fillRange, readCell, setCell, setCells } from "continuo-lemmascript/sheet"

const s1 = setCells(createSheet(), [
  { coord: { row: 0, col: 0 }, input: "7" },    // A1
  { coord: { row: 1, col: 0 }, input: "7" },    // A2
  { coord: { row: 0, col: 1 }, input: "=A1" },  // B1
])
if (!s1.ok) throw new Error(s1.message)

// Fill B1 down into B2 -> produces `=A2` (not `=A1`)
const s2 = fillRange(s1.state, { row: 0, col: 1 }, { row: 1, col: 1 }, { row: 1, col: 1 })
if (!s2.ok) throw new Error(s2.message)

// Update A2 -> 9; B2 updates to 9 while B1 stays 7
const s3 = setCell(s2.state, { row: 1, col: 0 }, "9")
if (!s3.ok) throw new Error(s3.message)

readCell(s3.state, { row: 1, col: 1 }).outcome // Num(9)
```

### 3. Local persistence session (`continuo-lemmascript/session`)

```ts
import {
  createSession,
  readSessionSnapshot,
  reduceSession,
} from "continuo-lemmascript/session"

let state = createSession()
state = reduceSession(state, { tag: "CreateNew" }).state

const submit = reduceSession(state, {
  tag: "SubmitSetCell",
  coord: { row: 0, col: 0 },
  input: "42",
  draftVersion: 1,
})
state = submit.state

for (const eff of submit.effects) {
  if (eff.tag === "WriteStorage") {
    // Persist eff.serialized, then report SaveSucceeded or SaveFailed with eff.reqId
    state = reduceSession(state, { tag: "SaveSucceeded", reqId: eff.reqId }).state
  }
}

const { snapshot } = readSessionSnapshot(state, [{ row: 0, col: 0 }])
// snapshot.revision === 1, snapshot.outcomes.get("A1") -> Value(Num(42))
```

## Development & Verification Commands

```bash
npm install
npm run build           # TypeScript strict + portable ES2022 check + dist/ build
npm test                # 34 unit, differential, scale, sheet & session tests
npm run quint:check     # Quint typecheck + 4,000-trace simulation & witnesses
npm run quint:verify    # Exhaustive TLC model check (43,756 distinct states)
npm run test:mutate     # 8 TLC reachability probes + 6 individual named-invariant mutants
npm run test:mbt        # 2,800-trace (25,120-step) real-session MBT replay
npm run verify:core     # LemmaScript codegen + Dafny verification (2,673 VCs)
npm --prefix examples/sheet install
npm run build:example   # Build React spreadsheet demo (examples/sheet)
npm run dev:example     # Run interactive React spreadsheet demo locally
npm run test:browser    # 14 real Chromium E2E tests with real localStorage
```

For Dafny and TLC checks locally, set `LEMMASCRIPT_ROOT`, `LEMMASCRIPT_QUINT_ROOT`, and (recommended for deterministic solver performance) `DAFNY_SOLVER_PATH` pointing to Z3 4.16.0 (matching [`.github/workflows/verify.yml`](.github/workflows/verify.yml)).

