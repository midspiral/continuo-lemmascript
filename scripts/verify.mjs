import { execFileSync } from "node:child_process"
import { mkdtempSync, rmSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { envWithLocalBins, resolveLscCli, resolveLsqCli } from "./tooling.mjs"

const mode = process.argv[2] || "dafny"
const targetArg = process.argv[3]
const env = envWithLocalBins()

if (mode === "quint-run") {
  execFileSync("quint", ["typecheck", "specs/session.qnt"], { stdio: "inherit", env })
  execFileSync(
    "quint",
    [
      "run",
      "specs/session.qnt",
      "--main=sheet_session",
      "--backend=typescript",
      "--invariant=SessionSafetyInv",
      "--witnesses",
      "witnessBatchCommitted",
      "witnessUndoAbsFlag",
      "witnessRedoAbsFlag",
      "witnessFailedSave",
      "witnessCorruptLoad",
      "witnessReadErrorOnValidStorage",
      "witnessCrashAfterWrite",
      "witnessCrashBeforeWrite",
      "--max-steps=25",
      "--max-samples=4000",
      "--seed=0x42",
      "--verbosity=1",
    ],
    { stdio: "inherit", env },
  )
} else if (mode === "quint-verify") {
  const specPath = resolve("specs/session.qnt")
  const workDir = mkdtempSync(join(tmpdir(), "continuo-tlc-verify-"))
  try {
    execFileSync(
      process.execPath,
      [
        resolveLsqCli(),
        "verify",
        specPath,
        "--invariant=SessionSafetyInv",
        "--main=sheet_session",
        "--verifier=tlc",
      ],
      { stdio: "inherit", env, cwd: workDir },
    )
  } finally {
    rmSync(workDir, { recursive: true, force: true })
  }
} else {
  const targets = targetArg ? [targetArg] : ["src/continuo.ts", "src/sheet_core.ts"]
  for (const target of targets) {
    const args = [resolveLscCli(), "check", "--backend=" + mode]
    if (mode === "dafny" && process.env.DAFNY_SOLVER_PATH) {
      args.push(`--extra-flags=--solver-path:${process.env.DAFNY_SOLVER_PATH}`)
    }
    args.push(target)
    execFileSync(process.execPath, args, {
      stdio: "inherit",
      env,
    })
  }
}
