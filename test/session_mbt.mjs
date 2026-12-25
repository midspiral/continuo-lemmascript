// Lossless Model-Based Testing (`quint-connect`) bridge for `SheetSession` (`src/session.ts`)
// against the bounded Quint specification (`specs/session.qnt`, DESIGN.md §8 M4).
//
// Replays Quint-generated traces through REAL `SheetSession` + real JSON record
// serialization (`parseWorkbookRecordJson`) + simulated durable storage, comparing
// on EVERY SINGLE STEP:
//   - Cell source formulas (exact AST including relative vs `$` absolute flags)
//   - Published observer snapshot values (compared against Quint's independent `evalFresh`)
//   - Committed & published revisions (monotonicity across edits, undos, redos, reloads)
//   - Undo/redo stacks (exact stored source ASTs, never popped early on failed saves)
//   - Pending commit metadata (serialized single writer, stale `reqId` no-ops)
//   - Emitted `SessionEffect`s (`WriteStorage`, `ClearDraftIfVersionMatches`, `NotifyObservers`)
//   - Stored JSON records (parsed back cleanly, or exact corrupt bytes preserved untouched)

import assert from "node:assert/strict"
import { existsSync } from "node:fs"
import { registerHooks } from "node:module"
import { dirname, resolve } from "node:path"
import { fileURLToPath, pathToFileURL } from "node:url"
import { envWithLocalBins } from "../scripts/tooling.mjs"

process.env.PATH = envWithLocalBins().PATH

registerHooks({
  resolve(specifier, context, nextResolve) {
    if ((specifier.startsWith("./") || specifier.startsWith("../")) && context.parentURL) {
      const base = dirname(fileURLToPath(context.parentURL))
      if (specifier.endsWith(".js")) {
        const jsPath = resolve(base, specifier)
        const tsPath = resolve(base, `${specifier.slice(0, -3)}.ts`)
        if (!existsSync(jsPath) && existsSync(tsPath)) {
          return nextResolve(pathToFileURL(tsPath).href, context)
        }
      } else if (!specifier.endsWith(".ts") && !specifier.endsWith(".mjs")) {
        const candidate = resolve(base, `${specifier}.ts`)
        if (existsSync(candidate)) {
          return nextResolve(pathToFileURL(candidate).href, context)
        }
      }
    }
    return nextResolve(specifier, context)
  },
})

async function loadConnect() {
  for (const dir of [
    process.env.LEMMASCRIPT_QUINT_ROOT,
    ".tooling/lemmascript-quint",
    "../lemmascript-quint",
  ].filter(Boolean)) {
    const local = resolve(dir, "dist/connect.js")
    if (existsSync(local)) return await import(pathToFileURL(local).href)
  }
  return await import("lemmascript-quint/connect")
}

const { runQuintMBT } = await loadConnect()
const {
  createSession,
  parseWorkbookRecordJson,
  readSessionSnapshot,
  reduceSession,
} = await import("../src/session.ts")
const { cellKey, getCellContent } = await import("../src/sheet.ts")

const COORD_A1 = { row: 0, col: 0 }
const COORD_B1 = { row: 0, col: 1 }
const COORDS = [COORD_A1, COORD_B1]
const KEY_A1 = cellKey(0, 0)
const KEY_B1 = cellKey(0, 1)
const CORRUPT_BYTES = '{"version":1,"corrupt":true,"tag":777'
const SESSION_BOUNDS = { maxRows: 10, maxCols: 10, maxRangeCells: 100 }
const MAX_HISTORY = 2

const BLANK_DEF = {
  kind: "blank",
  numVal: 0,
  refTarget: "A1",
  absRow: false,
  absCol: false,
}

const EMPTY_PROG_DEF = { A1: BLANK_DEF, B1: BLANK_DEF }

function getVar(s, name) {
  return s[name] ?? s[`sheet_session::${name}`]
}

function cellDefToInput(def) {
  if (def.kind === "blank") return ""
  if (def.kind === "num") return String(def.numVal)
  if (def.kind === "ref") {
    const colPart = def.refTarget === "B1" ? "B" : "A"
    return `=${def.absCol ? "$" : ""}${colPart}${def.absRow ? "$" : ""}1`
  }
  throw new Error(`Unknown CellDef kind: ${def.kind}`)
}

function sheetCellToDef(sheet, coord) {
  const content = getCellContent(sheet, coord)
  if (content.tag === "Blank") return BLANK_DEF
  if (content.tag === "Literal") {
    if (content.value.tag !== "Num") {
      throw new Error(`Unexpected literal tag in MBT: ${content.value.tag}`)
    }
    return {
      kind: "num",
      numVal: content.value.value,
      refTarget: "A1",
      absRow: false,
      absCol: false,
    }
  }
  if (content.tag === "Formula") {
    const ast = content.expr
    if (ast.tag !== "FCellRef" || ast.target.tag !== "Valid") {
      throw new Error(`Unexpected formula AST in MBT: ${JSON.stringify(ast)}`)
    }
    const ref = ast.target.ref
    const target = ref.row === 0 && ref.col === 1 ? "B1" : "A1"
    return {
      kind: "ref",
      numVal: 0,
      refTarget: target,
      absRow: ref.absRow,
      absCol: ref.absCol,
    }
  }
  throw new Error(`Unexpected cell content tag: ${content.tag}`)
}

function sheetToProgDef(sheet) {
  return {
    A1: sheetCellToDef(sheet, COORD_A1),
    B1: sheetCellToDef(sheet, COORD_B1),
  }
}

function outcomeToSpec(outcome) {
  if (outcome.tag === "Cycle") {
    return { tag: "cycle", numVal: 0 }
  }
  if (outcome.value.tag === "Empty") {
    return { tag: "empty", numVal: 0 }
  }
  if (outcome.value.tag === "Num") {
    return { tag: "num", numVal: outcome.value.value }
  }
  throw new Error(`Unexpected outcome in MBT: ${JSON.stringify(outcome)}`)
}

function snapshotOutcomesToSpec(snapshot) {
  return {
    A1: outcomeToSpec(snapshot.outcomes.get(KEY_A1)),
    B1: outcomeToSpec(snapshot.outcomes.get(KEY_B1)),
  }
}

function extractSpecState(s) {
  const storageKind = getVar(s, "storageKind")
  return {
    status: getVar(s, "status"),
    committedRev: getVar(s, "committedRev"),
    committedProg: getVar(s, "committedProg"),
    publishedRev: getVar(s, "publishedRev"),
    publishedOutcomes: getVar(s, "publishedOutcomes"),
    undoStack: getVar(s, "undoStack"),
    redoStack: getVar(s, "redoStack"),
    hasPending: Boolean(getVar(s, "hasPending")),
    pendingKind: getVar(s, "pendingKind"),
    pendingNextRev: getVar(s, "pendingNextRev"),
    storageKind,
    storedRev: storageKind === "valid" ? getVar(s, "storedRev") : 0,
    storedProg: storageKind === "valid" ? getVar(s, "storedProg") : EMPTY_PROG_DEF,
    corruptPreserved: storageKind === "corrupt" ? getVar(s, "corruptPayloadId") === 777 : false,
  }
}

function createSessionDriver() {
  let session = null
  let publishedRev = 0
  let publishedOutcomes = null
  let pendingWrite = null // { reqId, serialized, draftVersion }
  let storageKind = "empty" // "empty" | "valid" | "corrupt"
  let storageRaw = null
  let nextDraftVersion = 1

  function refreshPublished() {
    const res = readSessionSnapshot(session, COORDS)
    session = res.state
    publishedRev = res.snapshot.revision
    publishedOutcomes = snapshotOutcomesToSpec(res.snapshot)
  }

  return {
    async step(action, picks) {
      if (action === "init") {
        session = createSession({ bounds: SESSION_BOUNDS, maxHistory: MAX_HISTORY })
        pendingWrite = null
        storageKind = "empty"
        storageRaw = null
        nextDraftVersion = 1
        refreshPublished()
        return
      }

      if (action === "createNew") {
        const tr = reduceSession(session, { tag: "CreateNew" })
        assert.equal(tr.rejectedReason, null, "createNew must succeed on unused key")
        assert.deepEqual(
          tr.effects,
          [{ tag: "NotifyObservers", revision: 0, status: "ready" }],
          "createNew must notify observers without writing storage",
        )
        session = tr.state
        refreshPublished()
        return
      }

      if (action === "submitBatch") {
        const candProg = picks.candProg
        const prevPublishedRev = publishedRev
        const prevPublishedOutcomes = publishedOutcomes
        const draftVersion = nextDraftVersion++
        const tr = reduceSession(session, {
          tag: "SubmitSetCells",
          edits: [
            { coord: COORD_A1, input: cellDefToInput(candProg.A1) },
            { coord: COORD_B1, input: cellDefToInput(candProg.B1) },
          ],
          draftVersion,
        })
        assert.equal(tr.rejectedReason, null, "submitBatch must succeed when ready")
        assert.equal(tr.effects.length, 1, "submitBatch must emit exactly 1 WriteStorage effect")
        assert.equal(tr.effects[0].tag, "WriteStorage")
        const writeEff = tr.effects[0]

        // Validate serialized candidate payload strictly matches candProg + nextRev
        const parsed = parseWorkbookRecordJson(writeEff.serialized)
        assert.equal(parsed.ok, true, "serialized pending batch must be valid JSON record")
        if (parsed.ok) {
          assert.equal(parsed.revision, session.committed.engine.revision + 1)
          assert.deepEqual(sheetToProgDef(parsed.state.sheet), candProg)
        }

        // Verify busy guard rejects overlapping submission while saving
        const busy = reduceSession(tr.state, { tag: "SubmitUndo" })
        assert.equal(busy.rejectedReason, "BUSY")
        assert.equal(busy.effects.length, 0)

        session = tr.state
        pendingWrite = { reqId: writeEff.reqId, serialized: writeEff.serialized, draftVersion }

        // Reading snapshot during pending save MUST keep previous committed revision & outcomes!
        const duringSave = readSessionSnapshot(session, COORDS)
        assert.equal(duringSave.snapshot.revision, prevPublishedRev)
        assert.deepEqual(snapshotOutcomesToSpec(duringSave.snapshot), prevPublishedOutcomes)
        return
      }

      if (action === "submitUndo" || action === "submitRedo") {
        const prevUndoLen = session.undoStack.length
        const prevRedoLen = session.redoStack.length
        const prevRev = session.committed.engine.revision
        const tr = reduceSession(session, {
          tag: action === "submitUndo" ? "SubmitUndo" : "SubmitRedo",
        })
        assert.equal(tr.rejectedReason, null, `${action} must succeed`)
        assert.equal(tr.effects.length, 1, `${action} must emit exactly 1 WriteStorage effect`)
        assert.equal(tr.effects[0].tag, "WriteStorage")
        const writeEff = tr.effects[0]

        // Undo/redo stacks MUST NOT mutate eagerly before SaveSucceeded!
        assert.equal(tr.state.undoStack.length, prevUndoLen)
        assert.equal(tr.state.redoStack.length, prevRedoLen)

        // Serialized record MUST advance to a fresh revision (> prevRev)
        const parsed = parseWorkbookRecordJson(writeEff.serialized)
        assert.equal(parsed.ok, true)
        if (parsed.ok) {
          assert.equal(parsed.revision, prevRev + 1)
        }

        session = tr.state
        pendingWrite = { reqId: writeEff.reqId, serialized: writeEff.serialized, draftVersion: null }
        return
      }

      if (action === "diskWriteCommits") {
        assert.ok(pendingWrite !== null, "diskWriteCommits requires a pending WriteStorage effect")
        storageRaw = pendingWrite.serialized
        storageKind = "valid"
        return
      }

      if (action === "saveSucceeded") {
        assert.ok(pendingWrite !== null, "saveSucceeded requires pendingWrite")
        const { reqId, draftVersion } = pendingWrite

        // Stale reqId MUST be ignored with zero effects!
        const stale = reduceSession(session, { tag: "SaveSucceeded", reqId: reqId + 999 })
        assert.equal(stale.state, session)
        assert.equal(stale.effects.length, 0)

        const tr = reduceSession(session, { tag: "SaveSucceeded", reqId })
        assert.equal(tr.rejectedReason, null)
        const expectedEffects = []
        if (draftVersion !== null) {
          expectedEffects.push({ tag: "ClearDraftIfVersionMatches", draftVersion })
        }
        expectedEffects.push({
          tag: "NotifyObservers",
          revision: tr.state.committed.engine.revision,
          status: "ready",
        })
        assert.deepEqual(tr.effects, expectedEffects)

        session = tr.state
        pendingWrite = null
        refreshPublished()
        return
      }

      if (action === "saveFailed") {
        assert.ok(pendingWrite !== null, "saveFailed requires pendingWrite")
        const { reqId } = pendingWrite
        const prevCommittedRev = session.committed.engine.revision
        const prevUndo = session.undoStack
        const prevRedo = session.redoStack

        const tr = reduceSession(session, {
          tag: "SaveFailed",
          reqId,
          error: "QuotaExceededError",
        })
        assert.equal(tr.rejectedReason, null)
        assert.deepEqual(tr.effects, [
          { tag: "NotifyObservers", revision: prevCommittedRev, status: "ready" },
        ])
        assert.equal(tr.state.committed.engine.revision, prevCommittedRev)
        assert.equal(tr.state.undoStack, prevUndo)
        assert.equal(tr.state.redoStack, prevRedo)

        session = tr.state
        pendingWrite = null
        refreshPublished()
        return
      }

      if (action === "crashAndReloadValid") {
        assert.equal(storageKind, "valid")
        assert.ok(storageRaw !== null)
        pendingWrite = null
        const fresh = createSession({ bounds: SESSION_BOUNDS, maxHistory: MAX_HISTORY })
        const tr = reduceSession(fresh, { tag: "LoadSucceeded", raw: storageRaw })
        assert.equal(tr.rejectedReason, null)
        assert.equal(tr.state.status, "ready")
        assert.equal(tr.state.committed.engine.memos.size, 0, "reload must start with empty memos")
        assert.deepEqual(tr.effects, [
          {
            tag: "NotifyObservers",
            revision: tr.state.committed.engine.revision,
            status: "ready",
          },
        ])
        session = tr.state
        refreshPublished()
        return
      }

      if (action === "loadCorruptStorage") {
        storageKind = "corrupt"
        storageRaw = CORRUPT_BYTES
        pendingWrite = null
        const tr = reduceSession(session, { tag: "LoadSucceeded", raw: storageRaw })
        assert.equal(tr.rejectedReason, null)
        assert.equal(tr.state.status, "recovery")
        assert.equal(tr.state.preservedRaw, CORRUPT_BYTES)
        assert.equal(
          tr.effects.some((e) => e.tag === "WriteStorage"),
          false,
          "corrupt load must NEVER emit WriteStorage",
        )
        // Explicit CreateNew MUST be rejected while stored record exists!
        const createAttempt = reduceSession(tr.state, { tag: "CreateNew" })
        assert.equal(createAttempt.rejectedReason, "KEY_IN_USE")
        assert.equal(createAttempt.effects.length, 0)

        session = tr.state
        return
      }

      if (action === "loadReadError") {
        pendingWrite = null
        const tr = reduceSession(session, {
          tag: "LoadFailed",
          error: "SecurityError: storage unavailable",
        })
        assert.equal(tr.rejectedReason, null)
        assert.equal(tr.state.status, "recovery")
        assert.equal(
          tr.effects.some((e) => e.tag === "WriteStorage"),
          false,
          "storage read error must NEVER emit WriteStorage",
        )
        session = tr.state
        return
      }

      throw new Error(`Unknown Quint action: ${action}`)
    },

    getState() {
      let storedRev = 0
      let storedProg = EMPTY_PROG_DEF
      let corruptPreserved = false

      if (storageKind === "valid") {
        const parsed = parseWorkbookRecordJson(storageRaw)
        assert.equal(parsed.ok, true, "stored valid JSON record must parse cleanly")
        if (parsed.ok) {
          storedRev = parsed.revision
          storedProg = sheetToProgDef(parsed.state.sheet)
        }
      } else if (storageKind === "corrupt") {
        corruptPreserved = storageRaw === CORRUPT_BYTES && session.preservedRaw === CORRUPT_BYTES
      }

      return {
        status: session.status,
        committedRev: session.committed.engine.revision,
        committedProg: sheetToProgDef(session.committed.sheet),
        publishedRev,
        publishedOutcomes,
        undoStack: session.undoStack.map(sheetToProgDef),
        redoStack: session.redoStack.map(sheetToProgDef),
        hasPending: session.pending !== null,
        pendingKind: session.pending ? session.pending.kind : "none",
        pendingNextRev: session.pending ? session.pending.nextRevision : 0,
        storageKind,
        storedRev,
        storedProg,
        corruptPreserved,
      }
    },
  }
}

const res = await runQuintMBT({
  spec: "specs/session.qnt",
  main: "sheet_session",
  nTraces: 2000,
  maxSteps: 25,
  seed: "0x2026",
  invariant: "SessionSafetyInv",
  decode: { bigint: "number", maps: "object", sets: "array" },
  requiredActions: [
    "createNew",
    "submitBatch",
    "submitUndo",
    "submitRedo",
    "diskWriteCommits",
    "saveSucceeded",
    "saveFailed",
    "crashAndReloadValid",
    "loadCorruptStorage",
    "loadReadError",
  ],
  createDriver: createSessionDriver,
  extractSpecState,
})

console.log(
  `ok   session MBT: replayed ${res.tracesReplayed} traces (${res.totalSteps} verified steps, exact formulas + outcomes + revisions + history + effects + stored records)`,
)
console.log("     action coverage:", res.actionCounts)
