// Bounded Quint specification of `SheetSession` (`src/session.ts`, M4).
//
// Explicit finite bounds (DESIGN.md §8 M4):
//   - Cells:           2 cells ("A1", "B1")
//   - Values/Formulas: Blank, Num(1|2), Ref(target, absRow=false, absCol=true|false)
//   - Revisions:       0 .. MAX_REV (4)
//   - History depth:   undoStack / redoStack length <= MAX_HISTORY (2)
//   - Pending writes:  at most 1 serialized pending save at any time
//   - Storage faults:  save failures, corrupt loads, storage read errors,
//                      and crashes on BOTH sides of a successful storage write
//                      (before disk write commits AND after disk write commits
//                       while completion ack is still in flight)
//
// Safety vs liveness scope:
//   TLC exhaustively checks all five safety invariants below over all reachable
//   states within these bounds. Bounded safety verification makes NO liveness or
//   eventual-delivery guarantee: if asynchronous storage I/O is used, eventual
//   completion of a pending save requires a weak-fairness assumption on the host
//   storage adapter resolving each `WriteStorage(reqId)` with either
//   `SaveSucceeded(reqId)` or `SaveFailed(reqId)`.

module sheet_session {
  // ── Explicit Bounds ────────────────────────────────────────────────────────
  pure val CELLS: Set[str] = Set("A1", "B1")
  pure val MAX_REV: int = 4
  pure val MAX_HISTORY: int = 2
  pure val MAX_ATTEMPTS: int = 6
  pure val CORRUPT_TAG: int = 777

  // ── Source Cell AST & Independent Fresh Evaluator ──────────────────────────
  type CellDef = {
    kind: str,        // "blank" | "num" | "ref"
    numVal: int,      // 0 | 1 | 2
    refTarget: str,   // "A1" | "B1"
    absRow: bool,
    absCol: bool
  }

  type EvalOutcome = {
    tag: str,         // "empty" | "num" | "cycle"
    numVal: int
  }

  pure val BLANK_CELL: CellDef = {
    kind: "blank", numVal: 0, refTarget: "A1", absRow: false, absCol: false
  }

  pure val EMPTY_PROG: str -> CellDef = Map("A1" -> BLANK_CELL, "B1" -> BLANK_CELL)

  // Candidate cell definitions used in edits and multi-cell batches:
  pure val NUM_1: CellDef = { kind: "num", numVal: 1, refTarget: "A1", absRow: false, absCol: false }
  pure val NUM_2: CellDef = { kind: "num", numVal: 2, refTarget: "A1", absRow: false, absCol: false }
  pure val REF_A1_REL: CellDef = { kind: "ref", numVal: 0, refTarget: "A1", absRow: false, absCol: false }
  pure val REF_A1_ABS: CellDef = { kind: "ref", numVal: 0, refTarget: "A1", absRow: false, absCol: true }
  pure val REF_B1_REL: CellDef = { kind: "ref", numVal: 0, refTarget: "B1", absRow: false, absCol: false }

  pure val CANDIDATE_BATCHES: Set[str -> CellDef] = Set(
    // Single-cell / multi-cell atomic batches exercising literals, relative & absolute refs, and cycles
    Map("A1" -> NUM_1, "B1" -> REF_A1_ABS),
    Map("A1" -> NUM_2, "B1" -> REF_A1_REL),
    Map("A1" -> NUM_2, "B1" -> NUM_1),
    Map("A1" -> REF_B1_REL, "B1" -> REF_A1_REL)
  )

  // Independent fresh evaluator (2-hop exact evaluation for the 2-cell workbook)
  pure def evalFresh(prog: str -> CellDef, cell: str): EvalOutcome = {
    val d = prog.get(cell)
    if (d.kind == "blank") {
      { tag: "empty", numVal: 0 }
    } else if (d.kind == "num") {
      { tag: "num", numVal: d.numVal }
    } else {
      val t = d.refTarget
      if (t == cell) {
        { tag: "cycle", numVal: 0 }
      } else {
        val d2 = prog.get(t)
        if (d2.kind == "blank") {
          { tag: "empty", numVal: 0 }
        } else if (d2.kind == "num") {
          { tag: "num", numVal: d2.numVal }
        } else {
          // 2 cells: any ref from the other cell either self-loops or cycles back to `cell`
          { tag: "cycle", numVal: 0 }
        }
      }
    }
  }

  pure def evalProgram(prog: str -> CellDef): str -> EvalOutcome =
    CELLS.mapBy(c => evalFresh(prog, c))

  pure def pushBounded(stk: List[str -> CellDef], entry: str -> CellDef): List[str -> CellDef] =
    if (stk.length() < MAX_HISTORY) stk.append(entry)
    else stk.slice(1, stk.length()).append(entry)

  pure def dropLast(stk: List[str -> CellDef]): List[str -> CellDef] =
    stk.slice(0, stk.length() - 1)

  pure def lastElem(stk: List[str -> CellDef]): str -> CellDef =
    stk[stk.length() - 1]

  // ── Session & Host Storage State ───────────────────────────────────────────
  var status: str                        // "uninitialized" | "ready" | "saving" | "recovery"
  var committedProg: str -> CellDef
  var committedRev: int
  var undoStack: List[str -> CellDef]
  var redoStack: List[str -> CellDef]

  // Pending serialized save (at most 1 in flight)
  var hasPending: bool
  var pendingKind: str                   // "none" | "edit" | "undo" | "redo"
  var pendingReqId: int
  var pendingNextRev: int
  var pendingProg: str -> CellDef
  var pendingNextUndo: List[str -> CellDef]
  var pendingNextRedo: List[str -> CellDef]
  var pendingDiskWritten: bool
  var nextReqId: int

  // Observer published snapshot
  var publishedRev: int
  var publishedOutcomes: str -> EvalOutcome

  // Host durable storage model
  var storageKind: str                   // "empty" | "valid" | "corrupt"
  var storedRev: int
  var storedProg: str -> CellDef
  var corruptPayloadId: int

  // Ghost / trace-audit variables (used by the 5 individual invariants & MBT replay)
  var prevCommittedRev: int
  var prevStoredRev: int
  var checkedHistoryCommit: bool
  var expectedHistoryTarget: str -> CellDef
  var preSubmitProg: str -> CellDef
  var preSubmitRev: int
  var preSubmitUndo: List[str -> CellDef]
  var preSubmitRedo: List[str -> CellDef]
  var hadLoadFault: bool
  var preFaultStorageKind: str
  var preFaultStoredRev: int
  var preFaultStoredProg: str -> CellDef
  var preFaultCorruptId: int
  var lastEvent: str
  var lastBatchProg: str -> CellDef

  // ── Initial State ──────────────────────────────────────────────────────────
  action init = all {
    status' = "uninitialized",
    committedProg' = EMPTY_PROG,
    committedRev' = 0,
    undoStack' = [],
    redoStack' = [],
    hasPending' = false,
    pendingKind' = "none",
    pendingReqId' = 0,
    pendingNextRev' = 0,
    pendingProg' = EMPTY_PROG,
    pendingNextUndo' = [],
    pendingNextRedo' = [],
    pendingDiskWritten' = false,
    nextReqId' = 1,
    publishedRev' = 0,
    publishedOutcomes' = evalProgram(EMPTY_PROG),
    storageKind' = "empty",
    storedRev' = 0,
    storedProg' = EMPTY_PROG,
    corruptPayloadId' = 0,
    prevCommittedRev' = 0,
    prevStoredRev' = 0,
    checkedHistoryCommit' = false,
    expectedHistoryTarget' = EMPTY_PROG,
    preSubmitProg' = EMPTY_PROG,
    preSubmitRev' = 0,
    preSubmitUndo' = [],
    preSubmitRedo' = [],
    hadLoadFault' = false,
    preFaultStorageKind' = "empty",
    preFaultStoredRev' = 0,
    preFaultStoredProg' = EMPTY_PROG,
    preFaultCorruptId' = 0,
    lastEvent' = "init",
    lastBatchProg' = EMPTY_PROG,
  }

  // ── Action 1: Explicit CreateNew on an unused key ──────────────────────────
  action createNew = all {
    status == "uninitialized",
    storageKind == "empty",
    status' = "ready",
    committedProg' = EMPTY_PROG,
    committedRev' = 0,
    undoStack' = [],
    redoStack' = [],
    hasPending' = false,
    pendingKind' = "none",
    pendingReqId' = 0,
    pendingNextRev' = 0,
    pendingProg' = EMPTY_PROG,
    pendingNextUndo' = [],
    pendingNextRedo' = [],
    pendingDiskWritten' = false,
    nextReqId' = nextReqId,
    publishedRev' = 0,
    publishedOutcomes' = evalProgram(EMPTY_PROG),
    storageKind' = storageKind,
    storedRev' = storedRev,
    storedProg' = storedProg,
    corruptPayloadId' = corruptPayloadId,
    prevCommittedRev' = 0,
    prevStoredRev' = prevStoredRev,
    checkedHistoryCommit' = false,
    expectedHistoryTarget' = expectedHistoryTarget,
    preSubmitProg' = preSubmitProg,
    preSubmitRev' = preSubmitRev,
    preSubmitUndo' = preSubmitUndo,
    preSubmitRedo' = preSubmitRedo,
    hadLoadFault' = hadLoadFault,
    preFaultStorageKind' = preFaultStorageKind,
    preFaultStoredRev' = preFaultStoredRev,
    preFaultStoredProg' = preFaultStoredProg,
    preFaultCorruptId' = preFaultCorruptId,
    lastEvent' = "createNew",
    lastBatchProg' = lastBatchProg,
  }

  // ── Action 2: Submit atomic batch edit (keeps previous snapshot visible) ───
  action submitBatch = {
    nondet candProg = CANDIDATE_BATCHES.oneOf()
    all {
      status == "ready",
      not(hasPending),
      committedRev < MAX_REV,
      nextReqId <= MAX_ATTEMPTS,
      candProg != committedProg,
      val nextRev = committedRev + 1
      val nextUndo = pushBounded(undoStack, committedProg)
      all {
        status' = "saving",
        committedProg' = committedProg,
        committedRev' = committedRev,
        undoStack' = undoStack,
        redoStack' = redoStack,
        hasPending' = true,
        pendingKind' = "edit",
        pendingReqId' = nextReqId,
        pendingNextRev' = nextRev,
        pendingProg' = candProg,
        pendingNextUndo' = nextUndo,
        pendingNextRedo' = [],
        pendingDiskWritten' = false,
        nextReqId' = nextReqId + 1,
        // Keep previous committed snapshot visible until save succeeds!
        publishedRev' = publishedRev,
        publishedOutcomes' = publishedOutcomes,
        storageKind' = storageKind,
        storedRev' = storedRev,
        storedProg' = storedProg,
        corruptPayloadId' = corruptPayloadId,
        prevCommittedRev' = committedRev,
        prevStoredRev' = prevStoredRev,
        checkedHistoryCommit' = false,
        expectedHistoryTarget' = expectedHistoryTarget,
        preSubmitProg' = committedProg,
        preSubmitRev' = committedRev,
        preSubmitUndo' = undoStack,
        preSubmitRedo' = redoStack,
        hadLoadFault' = hadLoadFault,
        preFaultStorageKind' = preFaultStorageKind,
        preFaultStoredRev' = preFaultStoredRev,
        preFaultStoredProg' = preFaultStoredProg,
        preFaultCorruptId' = preFaultCorruptId,
        lastEvent' = "submitBatch",
        lastBatchProg' = candProg,
      }
    }
  }

  // ── Action 3: Submit Undo (fresh revision, source bindings preserved) ──────
  action submitUndo = all {
    status == "ready",
    not(hasPending),
    committedRev < MAX_REV,
    nextReqId <= MAX_ATTEMPTS,
    undoStack.length() > 0,
    val targetProg = lastElem(undoStack)
    val nextUndo = dropLast(undoStack)
    val nextRedo = pushBounded(redoStack, committedProg)
    // Always advance to a fresh revision (NEVER restore old revision!)
    val nextRev = committedRev + 1
    // Restore exact source AST including absolute flags!
    val restoredProg = targetProg
    all {
      status' = "saving",
      committedProg' = committedProg,
      committedRev' = committedRev,
      // Move history entries ONLY on saveSucceeded (never pop eagerly!)
      undoStack' = undoStack,
      redoStack' = redoStack,
      hasPending' = true,
      pendingKind' = "undo",
      pendingReqId' = nextReqId,
      pendingNextRev' = nextRev,
      pendingProg' = restoredProg,
      pendingNextUndo' = nextUndo,
      pendingNextRedo' = nextRedo,
      pendingDiskWritten' = false,
      nextReqId' = nextReqId + 1,
      publishedRev' = publishedRev,
      publishedOutcomes' = publishedOutcomes,
      storageKind' = storageKind,
      storedRev' = storedRev,
      storedProg' = storedProg,
      corruptPayloadId' = corruptPayloadId,
      prevCommittedRev' = committedRev,
      prevStoredRev' = prevStoredRev,
      checkedHistoryCommit' = false,
      expectedHistoryTarget' = targetProg,
      preSubmitProg' = committedProg,
      preSubmitRev' = committedRev,
      preSubmitUndo' = undoStack,
      preSubmitRedo' = redoStack,
      hadLoadFault' = hadLoadFault,
      preFaultStorageKind' = preFaultStorageKind,
      preFaultStoredRev' = preFaultStoredRev,
      preFaultStoredProg' = preFaultStoredProg,
      preFaultCorruptId' = preFaultCorruptId,
      lastEvent' = "submitUndo",
      lastBatchProg' = lastBatchProg,
    }
  }

  // ── Action 4: Submit Redo (fresh revision, source bindings preserved) ──────
  action submitRedo = all {
    status == "ready",
    not(hasPending),
    committedRev < MAX_REV,
    nextReqId <= MAX_ATTEMPTS,
    redoStack.length() > 0,
    val targetProg = lastElem(redoStack)
    val nextRedo = dropLast(redoStack)
    val nextUndo = pushBounded(undoStack, committedProg)
    val nextRev = committedRev + 1
    val restoredProg = targetProg
    all {
      status' = "saving",
      committedProg' = committedProg,
      committedRev' = committedRev,
      undoStack' = undoStack,
      redoStack' = redoStack,
      hasPending' = true,
      pendingKind' = "redo",
      pendingReqId' = nextReqId,
      pendingNextRev' = nextRev,
      pendingProg' = restoredProg,
      pendingNextUndo' = nextUndo,
      pendingNextRedo' = nextRedo,
      pendingDiskWritten' = false,
      nextReqId' = nextReqId + 1,
      publishedRev' = publishedRev,
      publishedOutcomes' = publishedOutcomes,
      storageKind' = storageKind,
      storedRev' = storedRev,
      storedProg' = storedProg,
      corruptPayloadId' = corruptPayloadId,
      prevCommittedRev' = committedRev,
      prevStoredRev' = prevStoredRev,
      checkedHistoryCommit' = false,
      expectedHistoryTarget' = targetProg,
      preSubmitProg' = committedProg,
      preSubmitRev' = committedRev,
      preSubmitUndo' = undoStack,
      preSubmitRedo' = redoStack,
      hadLoadFault' = hadLoadFault,
      preFaultStorageKind' = preFaultStorageKind,
      preFaultStoredRev' = preFaultStoredRev,
      preFaultStoredProg' = preFaultStoredProg,
      preFaultCorruptId' = preFaultCorruptId,
      lastEvent' = "submitRedo",
      lastBatchProg' = lastBatchProg,
    }
  }

  // ── Action 5: Host storage write commits atomically (before UI ack arrives) ─
  action diskWriteCommits = all {
    status == "saving",
    hasPending,
    not(pendingDiskWritten),
    status' = status,
    committedProg' = committedProg,
    committedRev' = committedRev,
    undoStack' = undoStack,
    redoStack' = redoStack,
    hasPending' = hasPending,
    pendingKind' = pendingKind,
    pendingReqId' = pendingReqId,
    pendingNextRev' = pendingNextRev,
    pendingProg' = pendingProg,
    pendingNextUndo' = pendingNextUndo,
    pendingNextRedo' = pendingNextRedo,
    pendingDiskWritten' = true,
    nextReqId' = nextReqId,
    publishedRev' = publishedRev,
    publishedOutcomes' = publishedOutcomes,
    storageKind' = "valid",
    storedRev' = pendingNextRev,
    storedProg' = pendingProg,
    corruptPayloadId' = 0,
    prevCommittedRev' = prevCommittedRev,
    prevStoredRev' = if (storageKind == "valid") storedRev else 0,
    checkedHistoryCommit' = checkedHistoryCommit,
    expectedHistoryTarget' = expectedHistoryTarget,
    preSubmitProg' = preSubmitProg,
    preSubmitRev' = preSubmitRev,
    preSubmitUndo' = preSubmitUndo,
    preSubmitRedo' = preSubmitRedo,
    hadLoadFault' = hadLoadFault,
    preFaultStorageKind' = preFaultStorageKind,
    preFaultStoredRev' = preFaultStoredRev,
    preFaultStoredProg' = preFaultStoredProg,
    preFaultCorruptId' = preFaultCorruptId,
    lastEvent' = "diskWriteCommits",
    lastBatchProg' = lastBatchProg,
  }

  // ── Action 6: Matching SaveSucceeded publishes candidate & updates history ─
  action saveSucceeded = all {
    status == "saving",
    hasPending,
    pendingDiskWritten,
    val isHist = pendingKind == "undo" or pendingKind == "redo"
    val ev = if (pendingKind == "undo") "undoCommitted"
             else if (pendingKind == "redo") "redoCommitted"
             else "saveSucceeded"
    all {
      status' = "ready",
      committedProg' = pendingProg,
      committedRev' = pendingNextRev,
      undoStack' = pendingNextUndo,
      redoStack' = pendingNextRedo,
      hasPending' = false,
      pendingKind' = "none",
      pendingReqId' = 0,
      pendingNextRev' = 0,
      pendingProg' = EMPTY_PROG,
      pendingNextUndo' = [],
      pendingNextRedo' = [],
      pendingDiskWritten' = false,
      nextReqId' = nextReqId,
      publishedRev' = pendingNextRev,
      publishedOutcomes' = evalProgram(pendingProg),
      storageKind' = storageKind,
      storedRev' = storedRev,
      storedProg' = storedProg,
      corruptPayloadId' = corruptPayloadId,
      prevCommittedRev' = committedRev,
      prevStoredRev' = prevStoredRev,
      checkedHistoryCommit' = isHist,
      expectedHistoryTarget' = expectedHistoryTarget,
      preSubmitProg' = preSubmitProg,
      preSubmitRev' = preSubmitRev,
      preSubmitUndo' = preSubmitUndo,
      preSubmitRedo' = preSubmitRedo,
      hadLoadFault' = hadLoadFault,
      preFaultStorageKind' = preFaultStorageKind,
      preFaultStoredRev' = preFaultStoredRev,
      preFaultStoredProg' = preFaultStoredProg,
      preFaultCorruptId' = preFaultCorruptId,
      lastEvent' = ev,
      lastBatchProg' = lastBatchProg,
    }
  }

  // ── Action 7: SaveFailed (storage rejected write; commit & history intact) ─
  action saveFailed = all {
    status == "saving",
    hasPending,
    not(pendingDiskWritten),
    status' = "ready",
    committedProg' = committedProg,
    committedRev' = committedRev,
    undoStack' = undoStack,
    redoStack' = redoStack,
    hasPending' = false,
    pendingKind' = "none",
    pendingReqId' = 0,
    pendingNextRev' = 0,
    pendingProg' = EMPTY_PROG,
    pendingNextUndo' = [],
    pendingNextRedo' = [],
    pendingDiskWritten' = false,
    nextReqId' = nextReqId,
    publishedRev' = committedRev,
    publishedOutcomes' = evalProgram(committedProg),
    storageKind' = storageKind,
    storedRev' = storedRev,
    storedProg' = storedProg,
    corruptPayloadId' = corruptPayloadId,
    prevCommittedRev' = committedRev,
    prevStoredRev' = prevStoredRev,
    checkedHistoryCommit' = false,
    expectedHistoryTarget' = expectedHistoryTarget,
    preSubmitProg' = preSubmitProg,
    preSubmitRev' = preSubmitRev,
    preSubmitUndo' = preSubmitUndo,
    preSubmitRedo' = preSubmitRedo,
    hadLoadFault' = hadLoadFault,
    preFaultStorageKind' = preFaultStorageKind,
    preFaultStoredRev' = preFaultStoredRev,
    preFaultStoredProg' = preFaultStoredProg,
    preFaultCorruptId' = preFaultCorruptId,
    lastEvent' = "saveFailed",
    lastBatchProg' = lastBatchProg,
  }

  // ── Action 8: Crash & Reload on EITHER side of a pending write ─────────────
  action crashAndReloadValid = all {
    storageKind == "valid",
    status == "ready" or status == "saving",
    val ev = if (hasPending and pendingDiskWritten) "reloadedCommittedWrite"
             else if (hasPending) "reloadedBeforeWrite"
             else "reloadedIdle"
    all {
      status' = "ready",
      committedProg' = storedProg,
      committedRev' = storedRev,
      // Reload starts a fresh undo/redo history and rebuilds engine without memos
      undoStack' = [],
      redoStack' = [],
      hasPending' = false,
      pendingKind' = "none",
      pendingReqId' = 0,
      pendingNextRev' = 0,
      pendingProg' = EMPTY_PROG,
      pendingNextUndo' = [],
      pendingNextRedo' = [],
      pendingDiskWritten' = false,
      nextReqId' = nextReqId,
      publishedRev' = storedRev,
      publishedOutcomes' = evalProgram(storedProg),
      storageKind' = storageKind,
      storedRev' = storedRev,
      storedProg' = storedProg,
      corruptPayloadId' = corruptPayloadId,
      prevCommittedRev' = committedRev,
      prevStoredRev' = prevStoredRev,
      checkedHistoryCommit' = false,
      expectedHistoryTarget' = expectedHistoryTarget,
      preSubmitProg' = preSubmitProg,
      preSubmitRev' = preSubmitRev,
      preSubmitUndo' = preSubmitUndo,
      preSubmitRedo' = preSubmitRedo,
      hadLoadFault' = hadLoadFault,
      preFaultStorageKind' = preFaultStorageKind,
      preFaultStoredRev' = preFaultStoredRev,
      preFaultStoredProg' = preFaultStoredProg,
      preFaultCorruptId' = preFaultCorruptId,
      lastEvent' = ev,
      lastBatchProg' = lastBatchProg,
    }
  }

  // ── Action 9: Load encounters corrupt stored bytes -> preserve & recovery ──
  action loadCorruptStorage = all {
    not(hadLoadFault),
    status == "uninitialized" or status == "ready",
    // Model external corruption in storage before reload, then attempt load:
    // Session MUST preserve the corrupt bytes and enter recovery (never overwrite!)
    status' = "recovery",
    committedProg' = committedProg,
    committedRev' = committedRev,
    undoStack' = [],
    redoStack' = [],
    hasPending' = false,
    pendingKind' = "none",
    pendingReqId' = 0,
    pendingNextRev' = 0,
    pendingProg' = EMPTY_PROG,
    pendingNextUndo' = [],
    pendingNextRedo' = [],
    pendingDiskWritten' = false,
    nextReqId' = nextReqId,
    publishedRev' = publishedRev,
    publishedOutcomes' = publishedOutcomes,
    // Preserve stored corrupt record untouched!
    storageKind' = "corrupt",
    storedRev' = storedRev,
    storedProg' = storedProg,
    corruptPayloadId' = CORRUPT_TAG,
    prevCommittedRev' = committedRev,
    prevStoredRev' = prevStoredRev,
    checkedHistoryCommit' = false,
    expectedHistoryTarget' = expectedHistoryTarget,
    preSubmitProg' = preSubmitProg,
    preSubmitRev' = preSubmitRev,
    preSubmitUndo' = preSubmitUndo,
    preSubmitRedo' = preSubmitRedo,
    hadLoadFault' = true,
    preFaultStorageKind' = "corrupt",
    preFaultStoredRev' = storedRev,
    preFaultStoredProg' = storedProg,
    preFaultCorruptId' = CORRUPT_TAG,
    lastEvent' = "loadCorrupt",
    lastBatchProg' = lastBatchProg,
  }

  // ── Action 10: Storage read error during load -> preserve & recovery ───────
  action loadReadError = all {
    not(hadLoadFault),
    status == "uninitialized" or status == "ready",
    status' = "recovery",
    committedProg' = committedProg,
    committedRev' = committedRev,
    undoStack' = [],
    redoStack' = [],
    hasPending' = false,
    pendingKind' = "none",
    pendingReqId' = 0,
    pendingNextRev' = 0,
    pendingProg' = EMPTY_PROG,
    pendingNextUndo' = [],
    pendingNextRedo' = [],
    pendingDiskWritten' = false,
    nextReqId' = nextReqId,
    publishedRev' = publishedRev,
    publishedOutcomes' = publishedOutcomes,
    // Preserve existing stored record untouched on read error!
    storageKind' = storageKind,
    storedRev' = storedRev,
    storedProg' = storedProg,
    corruptPayloadId' = corruptPayloadId,
    prevCommittedRev' = committedRev,
    prevStoredRev' = prevStoredRev,
    checkedHistoryCommit' = false,
    expectedHistoryTarget' = expectedHistoryTarget,
    preSubmitProg' = preSubmitProg,
    preSubmitRev' = preSubmitRev,
    preSubmitUndo' = preSubmitUndo,
    preSubmitRedo' = preSubmitRedo,
    hadLoadFault' = true,
    preFaultStorageKind' = storageKind,
    preFaultStoredRev' = storedRev,
    preFaultStoredProg' = storedProg,
    preFaultCorruptId' = corruptPayloadId,
    lastEvent' = "loadReadError",
    lastBatchProg' = lastBatchProg,
  }

  action loadFault = any {
    loadCorruptStorage,
    loadReadError,
  }

  action step = any {
    createNew,
    submitBatch,
    submitUndo,
    submitRedo,
    diskWriteCommits,
    saveSucceeded,
    saveFailed,
    crashAndReloadValid,
    loadFault,
  }

  // History-focused trace profile (exact subset of `step` transitions without
  // premature terminal load faults or history-clearing crashes, used as a second
  // MBT pass so completed undo/redo & `$`-flag restoration paths get deep coverage).
  action stepHistoryFocus = any {
    createNew,
    submitBatch,
    submitUndo,
    submitRedo,
    diskWriteCommits,
    saveSucceeded,
    saveFailed,
  }

  // ── Five Named Safety Invariants (DESIGN.md §8 M4 Table) ───────────────────

  // Row 1: A published snapshot agrees with one complete committed program
  val SnapshotMatchesCommittedInv: bool =
    (status == "ready" or status == "saving") implies (
      publishedRev == committedRev and
      CELLS.forall(c => publishedOutcomes.get(c) == evalFresh(committedProg, c))
    )

  // Row 2: Revisions never decrease for the same workbook
  val RevisionMonotoneInv: bool =
    committedRev >= prevCommittedRev and
    (storageKind == "valid" implies storedRev >= prevStoredRev)

  // Row 3: Undo and redo restore the intended source bindings (including `$` flags)
  val HistoryBindingsPreservedInv: bool =
    checkedHistoryCommit implies (
      committedProg == expectedHistoryTarget and
      committedRev > prevCommittedRev
    )

  // Row 4: A failed save preserves the previous commit and history
  val FailedSavePreservesStateInv: bool =
    lastEvent == "saveFailed" implies (
      committedProg == preSubmitProg and
      committedRev == preSubmitRev and
      undoStack == preSubmitUndo and
      redoStack == preSubmitRedo
    )

  // Row 5: A failed load (corrupt record OR storage read error) preserves the stored record
  val FailedLoadPreservesStorageInv: bool =
    hadLoadFault implies (
      status == "recovery" and
      storageKind == preFaultStorageKind and
      storedRev == preFaultStoredRev and
      storedProg == preFaultStoredProg and
      corruptPayloadId == preFaultCorruptId
    )

  val SessionSafetyInv: bool = all {
    SnapshotMatchesCommittedInv,
    RevisionMonotoneInv,
    HistoryBindingsPreservedInv,
    FailedSavePreservesStateInv,
    FailedLoadPreservesStorageInv,
  }

  // ── Reachability Witnesses (confirm unmutated model reaches every action) ──
  val witnessBatchCommitted: bool =
    lastEvent == "saveSucceeded" and committedProg.get("A1").kind == "num" and committedProg.get("B1").kind == "ref"
  val witnessUndoAbsFlag: bool =
    checkedHistoryCommit and lastEvent == "undoCommitted" and committedProg.get("B1").absCol
  val witnessRedoAbsFlag: bool =
    checkedHistoryCommit and lastEvent == "redoCommitted"
  val witnessFailedSave: bool =
    lastEvent == "saveFailed" and undoStack.length() > 0
  val witnessCorruptLoad: bool =
    hadLoadFault and lastEvent == "loadCorrupt" and status == "recovery" and storageKind == "corrupt"
  val witnessReadErrorOnValidStorage: bool =
    hadLoadFault and lastEvent == "loadReadError" and status == "recovery" and storageKind == "valid" and storedRev > 0
  val witnessCrashAfterWrite: bool =
    lastEvent == "reloadedCommittedWrite"
  val witnessCrashBeforeWrite: bool =
    lastEvent == "reloadedBeforeWrite"
}
