import test from "node:test"
import assert from "node:assert/strict"
import { numVal } from "../src/index.js"
import { formatCellInput, getCellContent } from "../src/sheet.js"
import {
  createSession,
  outcomeEq,
  parseWorkbookRecordJson,
  readSessionSnapshot,
  reduceSession,
  serializeWorkbookRecord,
  type SessionState,
} from "../src/session.js"

function commitAction(state: SessionState, action: Parameters<typeof reduceSession>[1]): {
  state: SessionState
  stored: string
  clearedDraftVersion: number | null
} {
  const t1 = reduceSession(state, action)
  assert.equal(t1.rejectedReason, null, `unexpected rejection: ${String(t1.rejectedReason)}`)
  assert.equal(t1.state.status, "saving")
  const writeEff = t1.effects.find((e) => e.tag === "WriteStorage")
  assert.ok(writeEff && writeEff.tag === "WriteStorage", "expected WriteStorage effect")
  const t2 = reduceSession(t1.state, { tag: "SaveSucceeded", reqId: writeEff.reqId })
  assert.equal(t2.state.status, "ready")
  const clearEff = t2.effects.find((e) => e.tag === "ClearDraftIfVersionMatches")
  return {
    state: t2.state,
    stored: writeEff.serialized,
    clearedDraftVersion:
      clearEff && clearEff.tag === "ClearDraftIfVersionMatches" ? clearEff.draftVersion : null,
  }
}

test("M4 session: create only on unused key; corrupt or failed load preserves stored bytes and enters recovery", () => {
  // 1. Unused key -> uninitialized -> explicit CreateNew succeeds
  let s = createSession({ bounds: { maxRows: 20, maxCols: 10, maxRangeCells: 100 } })
  const loadEmpty = reduceSession(s, { tag: "LoadSucceeded", raw: null })
  assert.equal(loadEmpty.state.status, "uninitialized")
  assert.equal(loadEmpty.effects.some((e) => e.tag === "WriteStorage"), false)

  const created = reduceSession(loadEmpty.state, { tag: "CreateNew" })
  assert.equal(created.rejectedReason, null)
  assert.equal(created.state.status, "ready")
  assert.equal(created.state.committed.engine.revision, 0)

  // Calling CreateNew again once ready is rejected
  const dupCreate = reduceSession(created.state, { tag: "CreateNew" })
  assert.equal(dupCreate.rejectedReason, "KEY_IN_USE")

  // 2. Corrupt stored record -> enters recovery, preserves raw bytes, ZERO WriteStorage effects!
  const corruptRaw = '{"version":1,"revision":3,"sheet":{"version":1,"bounds":{"maxRows":0}}}'
  const loadCorrupt = reduceSession(createSession(), { tag: "LoadSucceeded", raw: corruptRaw })
  assert.equal(loadCorrupt.state.status, "recovery")
  assert.equal(loadCorrupt.state.preservedRaw, corruptRaw)
  assert.equal(loadCorrupt.effects.some((e) => e.tag === "WriteStorage"), false)
  // CreateNew is refused in recovery (must NEVER overwrite corrupt stored bytes!)
  const createOverCorrupt = reduceSession(loadCorrupt.state, { tag: "CreateNew" })
  assert.equal(createOverCorrupt.rejectedReason, "KEY_IN_USE")
  assert.equal(createOverCorrupt.state.status, "recovery")
  assert.equal(createOverCorrupt.effects.length, 0)

  // 3. Storage read failure -> enters recovery with ZERO WriteStorage effects!
  const loadErr = reduceSession(createSession(), { tag: "LoadFailed", error: "SecurityError" })
  assert.equal(loadErr.state.status, "recovery")
  assert.equal(loadErr.state.recoveryReason, "SecurityError")
  assert.equal(loadErr.effects.some((e) => e.tag === "WriteStorage"), false)
})

test("M4 session: serialized commits, draft version matching, and failed save preservation", () => {
  let s = reduceSession(createSession({ bounds: { maxRows: 20, maxCols: 10, maxRangeCells: 100 } }), {
    tag: "CreateNew",
  }).state

  // Submit A1 = 7 with draftVersion 1 -> enters "saving", committed still rev 0 (A1 blank!)
  const sub1 = reduceSession(s, {
    tag: "SubmitSetCell",
    coord: { row: 0, col: 0 },
    input: "7",
    draftVersion: 1,
  })
  assert.equal(sub1.state.status, "saving")
  assert.equal(sub1.state.committed.engine.revision, 0)
  assert.equal(getCellContent(sub1.state.committed.sheet, { row: 0, col: 0 }).tag, "Blank")
  const w1 = sub1.effects[0]
  assert.ok(w1 && w1.tag === "WriteStorage")

  // Concurrent submit while saving is rejected (BUSY)
  const busy = reduceSession(sub1.state, {
    tag: "SubmitSetCell",
    coord: { row: 0, col: 0 },
    input: "8",
    draftVersion: 2,
  })
  assert.equal(busy.rejectedReason, "BUSY")
  assert.equal(busy.effects.length, 0)

  // Stale/wrong reqId completion is ignored
  const wrongAck = reduceSession(sub1.state, { tag: "SaveSucceeded", reqId: w1.reqId + 99 })
  assert.equal(wrongAck.state.status, "saving")
  assert.equal(wrongAck.effects.length, 0)

  // Matching SaveSucceeded emits ClearDraftIfVersionMatches(1) -> host retains draftVersion 2 if user typed 8!
  const ack1 = reduceSession(sub1.state, { tag: "SaveSucceeded", reqId: w1.reqId })
  s = ack1.state
  assert.equal(s.status, "ready")
  assert.equal(s.committed.engine.revision, 1)
  assert.equal(s.undoStack.length, 1)
  assert.deepEqual(
    ack1.effects.find((e) => e.tag === "ClearDraftIfVersionMatches"),
    { tag: "ClearDraftIfVersionMatches", draftVersion: 1 },
  )

  // Failed save on A1 = 99 preserves committed rev 1 (A1 = 7) AND undoStack (len 1), emits NO ClearDraft!
  const sub2 = reduceSession(s, {
    tag: "SubmitSetCell",
    coord: { row: 0, col: 0 },
    input: "99",
    draftVersion: 3,
  })
  const w2 = sub2.effects[0]
  assert.ok(w2 && w2.tag === "WriteStorage")
  const fail2 = reduceSession(sub2.state, { tag: "SaveFailed", reqId: w2.reqId, error: "QuotaExceededError" })
  assert.equal(fail2.state.status, "ready")
  assert.equal(fail2.state.committed.engine.revision, 1)
  assert.equal(formatCellInput(getCellContent(fail2.state.committed.sheet, { row: 0, col: 0 })), "7")
  assert.equal(fail2.state.undoStack.length, 1)
  assert.equal(fail2.state.redoStack.length, 0)
  assert.equal(fail2.state.lastError, "QuotaExceededError")
  assert.equal(fail2.effects.some((e) => e.tag === "ClearDraftIfVersionMatches"), false)

  // Failed undo also preserves undoStack and redoStack completely!
  const subUndo = reduceSession(fail2.state, { tag: "SubmitUndo" })
  assert.equal(subUndo.state.undoStack.length, 1) // NOT popped before save succeeds!
  const wUndo = subUndo.effects[0]
  assert.ok(wUndo && wUndo.tag === "WriteStorage")
  const failUndo = reduceSession(subUndo.state, { tag: "SaveFailed", reqId: wUndo.reqId, error: "disk full" })
  assert.equal(failUndo.state.committed.engine.revision, 1)
  assert.equal(failUndo.state.undoStack.length, 1)
  assert.equal(failUndo.state.redoStack.length, 0)
})

test("M4 session: undo/redo advance revision strictly and preserve mixed-reference AST flags + reload", () => {
  let s = reduceSession(createSession({ bounds: { maxRows: 20, maxCols: 10, maxRangeCells: 100 } }), {
    tag: "CreateNew",
  }).state

  const c1 = commitAction(s, {
    tag: "SubmitSetCells",
    edits: [
      { coord: { row: 0, col: 0 }, input: "10" },
      { coord: { row: 1, col: 0 }, input: "20" },
      { coord: { row: 0, col: 1 }, input: "=$A1" },
    ],
  })
  s = c1.state
  assert.equal(s.committed.engine.revision, 1)

  const c2 = commitAction(s, {
    tag: "SubmitSetCell",
    coord: { row: 0, col: 1 },
    input: "=A$2",
  })
  s = c2.state
  assert.equal(s.committed.engine.revision, 2)
  assert.equal(formatCellInput(getCellContent(s.committed.sheet, { row: 0, col: 1 })), "=A$2")

  // Undo restores =$A1 under FRESH revision 3 (NOT 1!)
  const u1 = commitAction(s, { tag: "SubmitUndo" })
  s = u1.state
  assert.equal(s.committed.engine.revision, 3)
  assert.equal(formatCellInput(getCellContent(s.committed.sheet, { row: 0, col: 1 })), "=$A1")
  assert.equal(s.undoStack.length, 1)
  assert.equal(s.redoStack.length, 1)

  // Redo restores =A$2 under FRESH revision 4!
  const r1 = commitAction(s, { tag: "SubmitRedo" })
  s = r1.state
  assert.equal(s.committed.engine.revision, 4)
  assert.equal(formatCellInput(getCellContent(s.committed.sheet, { row: 0, col: 1 })), "=A$2")

  // Reload from stored record preserves revision 4, AST, empty memos, fresh undo history
  const parsed = parseWorkbookRecordJson(r1.stored)
  assert.equal(parsed.ok, true)
  const reloaded = reduceSession(createSession(), { tag: "LoadSucceeded", raw: r1.stored }).state
  assert.equal(reloaded.status, "ready")
  assert.equal(reloaded.committed.engine.revision, 4)
  assert.equal(reloaded.committed.engine.memos.size, 0)
  assert.equal(reloaded.undoStack.length, 0)
  assert.equal(reloaded.redoStack.length, 0)
  assert.equal(formatCellInput(getCellContent(reloaded.committed.sheet, { row: 0, col: 1 })), "=A$2")
  const snap = readSessionSnapshot(reloaded, [{ row: 0, col: 1 }]).snapshot
  assert.deepEqual(snap.outcomes.get("B1"), { tag: "Value", value: numVal(20) })
})

test("M4 session: observer snapshots distinguish 7 -> Cycle -> 7 by revision & outcomeEq (not changedAt)", () => {
  let s = reduceSession(createSession({ bounds: { maxRows: 10, maxCols: 10, maxRangeCells: 50 } }), {
    tag: "CreateNew",
  }).state

  // Opening example in A1..E1
  s = commitAction(s, {
    tag: "SubmitSetCells",
    edits: [
      { coord: { row: 0, col: 0 }, input: "TRUE" },
      { coord: { row: 0, col: 1 }, input: "7" },
      { coord: { row: 0, col: 2 }, input: "7" },
      { coord: { row: 0, col: 3 }, input: "=IF(A1, B1, C1)" },
      { coord: { row: 0, col: 4 }, input: "=IFERROR(D1, 99)" },
    ],
  }).state
  const r1 = readSessionSnapshot(s, [{ row: 0, col: 4 }])
  s = r1.state
  assert.equal(r1.snapshot.revision, 1)
  assert.deepEqual(r1.snapshot.outcomes.get("E1"), { tag: "Value", value: numVal(7) })

  // Rev 2: A1 = FALSE -> E1 still 7
  s = commitAction(s, { tag: "SubmitSetCell", coord: { row: 0, col: 0 }, input: "FALSE" }).state
  const r2 = readSessionSnapshot(s, [{ row: 0, col: 4 }])
  s = r2.state
  assert.equal(r2.snapshot.revision, 2)
  assert.equal(outcomeEq(r1.snapshot.outcomes.get("E1")!, r2.snapshot.outcomes.get("E1")!), true)

  // Rev 3: C1 = =E1 -> Cycle!
  s = commitAction(s, { tag: "SubmitSetCell", coord: { row: 0, col: 2 }, input: "=E1" }).state
  const r3 = readSessionSnapshot(s, [{ row: 0, col: 4 }])
  s = r3.state
  assert.equal(r3.snapshot.revision, 3)
  assert.deepEqual(r3.snapshot.outcomes.get("E1"), { tag: "Cycle" })
  assert.equal(outcomeEq(r2.snapshot.outcomes.get("E1")!, r3.snapshot.outcomes.get("E1")!), false)

  // Rev 4: A1 = TRUE -> back to 7 (even though cached E1.changedAt was 1 both times!)
  s = commitAction(s, { tag: "SubmitSetCell", coord: { row: 0, col: 0 }, input: "TRUE" }).state
  const r4 = readSessionSnapshot(s, [{ row: 0, col: 4 }])
  assert.equal(r4.snapshot.revision, 4)
  assert.deepEqual(r4.snapshot.outcomes.get("E1"), { tag: "Value", value: numVal(7) })
  assert.equal(outcomeEq(r3.snapshot.outcomes.get("E1")!, r4.snapshot.outcomes.get("E1")!), false)
  assert.equal(serializeWorkbookRecord(r4.state.committed.sheet, 4).revision, 4)
})
