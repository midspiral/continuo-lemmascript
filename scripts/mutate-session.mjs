/**
 * Individual Targeted Mutation & Reachability Suite for `specs/session.qnt` (DESIGN.md §8 M4).
 *
 * Unlike a conjunction-only check, this script verifies:
 *   1. Unmutated reachability (via TLC): proves the original spec actually reaches
 *      EVERY action / scenario involved in the 5 safety properties, and prints the
 *      exact shortest witness trace for each.
 *   2. Individual targeted mutation checks (via TLC): injects each of the 5 targeted
 *      faults from DESIGN.md §8 M4 into a temporary copy of `specs/session.qnt`, checks
 *      ONLY the single corresponding named safety invariant ALONE (`--invariant=<name>`),
 *      and extracts and displays the TLC counterexample witness.
 */

import { execFileSync } from "node:child_process"
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { envWithLocalBins, resolveLsqCli } from "./tooling.mjs"

const SPEC_PATH = resolve("specs/session.qnt")
const baseSource = readFileSync(SPEC_PATH, "utf8")

const REACHABILITY_PROBES = [
  {
    name: "witnessBatchCommitted",
    description: "Atomic multi-cell batch commits and updates published snapshot",
  },
  {
    name: "witnessUndoAbsFlag",
    description: "Undo commits and restores a formula with absCol=true ($A1)",
  },
  {
    name: "witnessRedoAbsFlag",
    description: "Redo commits under a fresh revision after undo",
  },
  {
    name: "witnessFailedSave",
    description: "Save failure occurs while undo history is non-empty",
  },
  {
    name: "witnessCorruptLoad",
    description: "Corrupt stored record enters recovery while preserving stored bytes",
  },
  {
    name: "witnessReadErrorOnValidStorage",
    description: "Storage read error on a committed workbook enters recovery while preserving valid stored record",
  },
  {
    name: "witnessCrashAfterWrite",
    description: "Crash & reload after disk write committed but before SaveSucceeded ack",
  },
  {
    name: "witnessCrashBeforeWrite",
    description: "Crash & reload before pending write reached disk",
  },
]

const INDIVIDUAL_MUTANTS = [
  {
    id: "M1",
    invariant: "SnapshotMatchesCommittedInv",
    description: "Publish one cell (A1) from a pending batch early during submitBatch",
    target:
      "        // Keep previous committed snapshot visible until save succeeds!\n" +
      "        publishedRev' = publishedRev,\n" +
      "        publishedOutcomes' = publishedOutcomes,",
    replacement:
      "        // MUTANT M1: publish one cell from a pending batch early!\n" +
      "        publishedRev' = publishedRev,\n" +
      '        publishedOutcomes\' = publishedOutcomes.set("A1", evalFresh(candProg, "A1")),',
  },
  {
    id: "M2",
    invariant: "RevisionMonotoneInv",
    description: "Restore the old revision number on undo instead of advancing to a fresh revision",
    target:
      "    // Always advance to a fresh revision (NEVER restore old revision!)\n" +
      "    val nextRev = committedRev + 1",
    replacement:
      "    // MUTANT M2: restore the old revision number on undo!\n" +
      "    val nextRev = committedRev - 1",
  },
  {
    id: "M3",
    invariant: "HistoryBindingsPreservedInv",
    description: "Drop an absolute flag (absCol) on B1 when restoring a formula on undo",
    target:
      "    // Restore exact source AST including absolute flags!\n" +
      "    val restoredProg = targetProg",
    replacement:
      "    // MUTANT M3: drop absolute column flag when restoring formula on undo!\n" +
      '    val restoredProg = targetProg.set("B1", { ...targetProg.get("B1"), absCol: false })',
  },
  {
    id: "M4",
    invariant: "FailedSavePreservesStateInv",
    description: "Pop undo history eagerly before the storage write succeeds",
    target:
      "      // Move history entries ONLY on saveSucceeded (never pop eagerly!)\n" +
      "      undoStack' = undoStack,\n" +
      "      redoStack' = redoStack,",
    replacement:
      "      // MUTANT M4: pop undo history before the write succeeds!\n" +
      "      undoStack' = nextUndo,\n" +
      "      redoStack' = redoStack,",
  },
  {
    id: "M5",
    invariant: "FailedLoadPreservesStorageInv",
    description: "Overwrite corrupt storage with a blank workbook after a parse error",
    target:
      "    // Preserve stored corrupt record untouched!\n" +
      '    storageKind\' = "corrupt",\n' +
      "    storedRev' = storedRev,\n" +
      "    storedProg' = storedProg,\n" +
      "    corruptPayloadId' = CORRUPT_TAG,",
    replacement:
      "    // MUTANT M5: save a blank workbook after a parse error!\n" +
      '    storageKind\' = "valid",\n' +
      "    storedRev' = 0,\n" +
      "    storedProg' = EMPTY_PROG,\n" +
      "    corruptPayloadId' = 0,",
  },
  {
    id: "M6",
    invariant: "FailedLoadPreservesStorageInv",
    description: "Erase an existing valid stored workbook when a storage read error occurs",
    target:
      "    // Preserve existing stored record untouched on read error!\n" +
      "    storageKind' = storageKind,\n" +
      "    storedRev' = storedRev,\n" +
      "    storedProg' = storedProg,\n" +
      "    corruptPayloadId' = corruptPayloadId,",
    replacement:
      "    // MUTANT M6: erase stored workbook when a storage read fails!\n" +
      '    storageKind\' = "empty",\n' +
      "    storedRev' = 0,\n" +
      "    storedProg' = EMPTY_PROG,\n" +
      "    corruptPayloadId' = 0,",
  },
]

function extractWitnessTrace(tlcOutput) {
  const states = []
  const lines = tlcOutput.split(/\r?\n/)
  let curState = null
  for (const line of lines) {
    const sm = line.match(/^State\s+(\d+):/)
    if (sm) {
      if (curState) states.push(curState)
      curState = { num: Number(sm[1]), event: null, status: null, rev: null, storage: null }
      continue
    }
    if (!curState) continue
    const ev = line.match(/lastEvent\s*=\s*"([^"]+)"/)
    if (ev) curState.event = ev[1]
    const st = line.match(/status\s*=\s*"([^"]+)"/)
    if (st) curState.status = st[1]
    const rv = line.match(/\bcommittedRev\s*=\s*(-?\d+)/)
    if (rv) curState.rev = rv[1]
    const sk = line.match(/storageKind\s*=\s*"([^"]+)"/)
    if (sk) curState.storage = sk[1]
  }
  if (curState) states.push(curState)
  if (states.length === 0) return "(trace summary unavailable)"
  return states
    .map((s) => `${s.event ?? "?"}[${s.status ?? "?"},rev=${s.rev ?? "?"},disk=${s.storage ?? "?"}]`)
    .join(" -> ")
}

function runTlcExpectViolation(lsqCli, env, workDir, specFile, invariantName) {
  let output = ""
  try {
    execFileSync(
      process.execPath,
      [
        lsqCli,
        "verify",
        specFile,
        `--invariant=${invariantName}`,
        "--main=sheet_session",
        "--verifier=tlc",
      ],
      { env, cwd: workDir, stdio: "pipe", encoding: "utf8" },
    )
    return { violated: false, output: "" }
  } catch (err) {
    output = `${err.stdout ?? ""}\n${err.stderr ?? ""}`
    if (
      output.includes("Invariant") &&
      (output.includes("violated") || output.includes("violation"))
    ) {
      return { violated: true, output }
    }
    throw new Error(
      `TLC exited non-zero WITHOUT an invariant violation for ${invariantName}:\n${output}`,
    )
  }
}

const lsqCli = resolveLsqCli()
const env = envWithLocalBins()
const workDir = mkdtempSync(join(tmpdir(), "continuo-tlc-mutants-"))

try {
  // Phase 1: Confirm the UNMUTATED model reaches every relevant action via TLC
  console.log("=== Phase 1: Unmutated Model Reachability (TLC shortest witness traces) ===")
  const probeDefs = REACHABILITY_PROBES.map(
    (p) => `  val notReach_${p.name}: bool = not(${p.name})`,
  ).join("\n")
  const closingIdx = baseSource.lastIndexOf("}")
  if (closingIdx < 0) throw new Error("Malformed Quint module: missing closing brace")
  const probeSpecSource =
    baseSource.slice(0, closingIdx) + "\n  // Auto-generated reachability probes\n" + probeDefs + "\n}\n"
  const probeSpecFile = join(workDir, "reachability_probes.qnt")
  writeFileSync(probeSpecFile, probeSpecSource, "utf8")

  for (const probe of REACHABILITY_PROBES) {
    const res = runTlcExpectViolation(
      lsqCli,
      env,
      workDir,
      probeSpecFile,
      `notReach_${probe.name}`,
    )
    if (!res.violated) {
      throw new Error(
        `UNREACHABLE ACTION DETECTED! Unmutated model NEVER reached ${probe.name} (${probe.description})!`,
      )
    }
    const trace = extractWitnessTrace(res.output)
    console.log(`ok   [REACHABLE] ${probe.name}: ${trace}`)
  }

  // Phase 2: Check EACH of the 5 named safety invariants ALONE against its targeted mutant
  console.log("\n=== Phase 2: Individual Targeted Mutation Checks (single named invariant per mutant) ===")
  let caught = 0
  for (const mutant of INDIVIDUAL_MUTANTS) {
    if (!baseSource.includes(mutant.target)) {
      throw new Error(`Mutant target snippet not found in ${SPEC_PATH} for ${mutant.id}`)
    }
    const mutated = baseSource.replace(mutant.target, mutant.replacement)
    const mutantFile = join(workDir, `mutant_${mutant.id}.qnt`)
    writeFileSync(mutantFile, mutated, "utf8")

    // Check ONLY mutant.invariant (NOT the conjunction SessionSafetyInv!)
    const res = runTlcExpectViolation(lsqCli, env, workDir, mutantFile, mutant.invariant)
    if (!res.violated) {
      throw new Error(
        `VACUOUS INVARIANT DETECTED! Mutant ${mutant.id} (${mutant.description}) PASSED TLC under ${mutant.invariant}!`,
      )
    }
    caught += 1
    const witness = extractWitnessTrace(res.output)
    console.log(`ok   [CAUGHT ${mutant.id}] ${mutant.invariant} ALONE caught: ${mutant.description}`)
    console.log(`     witness: ${witness}`)
  }

  console.log(
    `\nok   individual mutation & reachability suite: ${REACHABILITY_PROBES.length}/${REACHABILITY_PROBES.length} actions reachable, ${caught}/${INDIVIDUAL_MUTANTS.length} individual invariants non-vacuous!`,
  )
} finally {
  rmSync(workDir, { recursive: true, force: true })
}
