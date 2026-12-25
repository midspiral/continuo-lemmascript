import { execFileSync } from "node:child_process"
import { envWithLocalBins, resolveLscCli } from "./tooling.mjs"

const mode = process.argv[2] || "dafny"
const targetArg = process.argv[3]
const targets = targetArg ? [targetArg] : ["src/continuo.ts", "src/sheet_core.ts"]
const env = envWithLocalBins()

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
