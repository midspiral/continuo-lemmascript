import { execFileSync } from "node:child_process"
import { envWithLocalBins, resolveLscCli } from "./tooling.mjs"

const mode = process.argv[2] || "dafny"
const env = envWithLocalBins()

const args = [resolveLscCli(), "check", "--backend=" + mode]
if (mode === "dafny" && process.env.DAFNY_SOLVER_PATH) {
  args.push(`--extra-flags=--solver-path:${process.env.DAFNY_SOLVER_PATH}`)
}
args.push("src/continuo.ts")
execFileSync(process.execPath, args, {
  stdio: "inherit",
  env,
})
