/**
 * Real Headless Chromium (Playwright) E2E Suite for `examples/sheet` (DESIGN.md §8 M4).
 *
 * Serves `examples/sheet` via Vite dev server (so React `<StrictMode>` genuinely
 * runs development double-mounts/double-effects!) and tests against real `localStorage`:
 *   1. StrictMode double-mount on unused key (0 spurious writes) + explicit Create New + reload
 *   2. Fill & mixed references (`=A1`, `=$A1`, `=A$1`, `=$A$1`, plus `A1=7, A2=7, B1==A1` reload test)
 *      + Undo preserving `$` absolute flags under a fresh revision
 *   3. Rapid `Tab` and `Enter` navigation + async pending save `draftVersion` guard
 *   4. Real Chromium CDP IME composition (`ni` -> `你好`) during observer refresh & async save ack
 *   5. Real `QuotaExceededError` on edit & undo, draft/history preservation, Retry, and reload
 *   6. Corrupt `localStorage` record enters Recovery and preserves exact stored bytes untouched
 *   7. Large TSV paste (200 rows x 5 cols = 1,000 cells + `=SUM(A1:E200)`) + single Undo/Redo/Reload
 *   8. Environment probe: measures actual Chromium version, real `localStorage` quota limit,
 *      serialized workbook sizes, and paste/undo/reload latencies.
 */

import assert from "node:assert/strict"
import { spawn } from "node:child_process"
import { existsSync } from "node:fs"
import { createServer as createNetServer } from "node:net"
import { resolve } from "node:path"
import { chromium } from "playwright-core"

const EXAMPLE_DIR = resolve("examples/sheet")

function findChromeExecutable() {
  const candidates = [
    process.env.PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH,
    "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
    "/usr/bin/chromium",
    "/usr/bin/chromium-browser",
    "/usr/bin/google-chrome",
  ].filter(Boolean)
  for (const p of candidates) {
    if (existsSync(p)) return p
  }
  return undefined
}

function getFreePort() {
  return new Promise((res, rej) => {
    const srv = createNetServer()
    srv.listen(0, "127.0.0.1", () => {
      const addr = srv.address()
      const port = typeof addr === "object" && addr ? addr.port : 0
      srv.close(() => res(port))
    })
    srv.on("error", rej)
  })
}

async function waitForHttp(url, timeoutMs = 15_000) {
  const deadline = Date.now() + timeoutMs
  while (Date.now() < deadline) {
    try {
      const resp = await fetch(url)
      if (resp.ok) return
    } catch {
      // keep polling until server is listening
    }
    await new Promise((r) => setTimeout(r, 150))
  }
  throw new Error(`Timed out waiting for dev server at ${url}`)
}

async function startViteDevServer() {
  const port = await getFreePort()
  const viteBin = resolve(EXAMPLE_DIR, "node_modules/.bin/vite")
  if (!existsSync(viteBin)) {
    throw new Error("Run `npm --prefix examples/sheet install` before `npm run test:browser`")
  }
  const proc = spawn(viteBin, ["--host", "127.0.0.1", "--port", String(port), "--strictPort"], {
    cwd: EXAMPLE_DIR,
    stdio: ["ignore", "pipe", "pipe"],
  })
  let logs = ""
  proc.stdout.on("data", (d) => {
    logs += d.toString()
  })
  proc.stderr.on("data", (d) => {
    logs += d.toString()
  })
  const baseUrl = `http://127.0.0.1:${port}`
  try {
    await waitForHttp(baseUrl, 20_000)
  } catch (err) {
    proc.kill("SIGTERM")
    throw new Error(`${err instanceof Error ? err.message : String(err)}\nVite logs:\n${logs}`)
  }
  return {
    baseUrl,
    stop: async () => {
      if (!proc.killed) {
        proc.kill("SIGTERM")
        await new Promise((r) => {
          proc.once("exit", r)
          setTimeout(r, 2000)
        })
      }
    },
  }
}

async function setCell(page, key, value) {
  await page.getByTestId(`cell-${key}`).click()
  const input = page.getByTestId("formula-input")
  await input.fill(value)
  await page.getByTestId("commit-btn").click()
}

async function cellDisplay(page, key) {
  return (await page.getByTestId(`cell-${key}`).innerText()).trim()
}

async function cellFormula(page, key) {
  return (await page.getByTestId(`cell-${key}`).getAttribute("data-formula")) ?? ""
}

const server = await startViteDevServer()
const executablePath = findChromeExecutable()
const browser = await chromium.launch({
  headless: true,
  ...(executablePath ? { executablePath } : {}),
})

const metrics = {
  chromiumVersion: browser.version(),
  strictModeMountCount: 0,
  largePasteCells: 0,
  largePasteMs: 0,
  largePasteBytes: 0,
  largeUndoMs: 0,
  largeRedoMs: 0,
  largeReloadMs: 0,
  realStorageQuotaChars: 0,
  realStorageQuotaError: "",
}

try {
  // ── Test 1: StrictMode remount, unused key, zero spurious writes, Create New & Reload ──
  {
    const context = await browser.newContext()
    const page = await context.newPage()
    await page.addInitScript(() => {
      window.__setItemCalls = 0
      const origSet = Storage.prototype.setItem
      Storage.prototype.setItem = function (...args) {
        window.__setItemCalls += 1
        return origSet.apply(this, args)
      }
    })

    await page.goto(`${server.baseUrl}/?key=test-strict-1`)
    await page.getByTestId("uninitialized-panel").waitFor()

    const mountText = (await page.getByTestId("mount-count").innerText()).trim()
    assert.equal(mountText, "mounts 2", "React StrictMode dev server must double-mount")
    metrics.strictModeMountCount = 2

    assert.equal((await page.getByTestId("session-status").innerText()).trim(), "uninitialized")
    assert.equal(await page.evaluate(() => localStorage.getItem("test-strict-1")), null)
    assert.equal(await page.evaluate(() => window.__setItemCalls), 0, "0 writes before Create New")

    await page.getByTestId("create-new-btn").click()
    await page.getByTestId("sheet-grid").waitFor()
    assert.equal((await page.getByTestId("session-status").innerText()).trim(), "ready")
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 0")
    assert.equal(await page.evaluate(() => window.__setItemCalls), 0, "0 writes on Create New before edit")

    await setCell(page, "A1", "42")
    assert.equal(await cellDisplay(page, "A1"), "42")
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 1")
    assert.equal(await page.evaluate(() => window.__setItemCalls), 1, "exactly 1 write for 1 edit")

    await page.reload()
    await page.getByTestId("sheet-grid").waitFor()
    assert.equal((await page.getByTestId("mount-count").innerText()).trim(), "mounts 2")
    assert.equal(await cellDisplay(page, "A1"), "42")
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 1")
    assert.equal(await page.evaluate(() => window.__setItemCalls), 0, "0 writes on reload")

    await context.close()
    console.log("ok   browser 1: StrictMode remount (mounts=2), unused key, CreateNew, zero spurious writes")
  }

  // ── Test 2: Fill, mixed references, DESIGN.md §6 reload check, and Undo preserving `$` ──
  {
    const context = await browser.newContext()
    const page = await context.newPage()
    await page.goto(`${server.baseUrl}/?key=test-fill-mixed`)
    await page.getByTestId("create-new-btn").click()
    await page.getByTestId("sheet-grid").waitFor()

    // DESIGN.md §6 opening example: A1=7, A2=7, B1==A1 -> fill B2 -> check binding -> reload -> A2=9
    await setCell(page, "A1", "7")
    await setCell(page, "A2", "7")
    await setCell(page, "B1", "=A1")
    await page.getByTestId("cell-B1").click()
    await page.getByTestId("fill-down-btn").click()

    assert.equal(await cellDisplay(page, "B2"), "7")
    assert.equal(await cellFormula(page, "B2"), "=A2", "binding must shift immediately to =A2")

    // Mixed references table: =A1, =$A1, =A$1, =$A$1 filled +1 row, +1 col
    await setCell(page, "C1", "=A1")
    await page.getByTestId("cell-C1").click()
    await page.getByTestId("fill-diag-btn").click() // -> D2

    await setCell(page, "C3", "=$A1")
    await page.getByTestId("cell-C3").click()
    await page.getByTestId("fill-diag-btn").click() // -> D4

    await setCell(page, "C5", "=A$1")
    await page.getByTestId("cell-C5").click()
    await page.getByTestId("fill-diag-btn").click() // -> D6

    await setCell(page, "C7", "=$A$1")
    await page.getByTestId("cell-C7").click()
    await page.getByTestId("fill-diag-btn").click() // -> D8

    assert.equal(await cellFormula(page, "D2"), "=B2")
    assert.equal(await cellFormula(page, "D4"), "=$A2")
    assert.equal(await cellFormula(page, "D6"), "=B$1")
    assert.equal(await cellFormula(page, "D8"), "=$A$1")

    // Reload from real localStorage, then mutate A2 -> 9
    await page.reload()
    await page.getByTestId("sheet-grid").waitFor()
    await setCell(page, "A2", "9")

    assert.equal(await cellDisplay(page, "B1"), "7")
    assert.equal(await cellDisplay(page, "B2"), "9")
    assert.equal(await cellFormula(page, "B2"), "=A2")
    assert.equal(await cellFormula(page, "D2"), "=B2")
    assert.equal(await cellDisplay(page, "D2"), "9")
    assert.equal(await cellFormula(page, "D4"), "=$A2")
    assert.equal(await cellDisplay(page, "D4"), "9")
    assert.equal(await cellFormula(page, "D6"), "=B$1")
    assert.equal(await cellDisplay(page, "D6"), "7")
    assert.equal(await cellFormula(page, "D8"), "=$A$1")
    assert.equal(await cellDisplay(page, "D8"), "7")

    // Overwrite D8 (=$A$1) with =A1, then Undo -> must restore =$A$1 under a fresh revision!
    const revBeforeOverwrite = Number(
      (await page.getByTestId("session-revision").innerText()).replace("rev ", "").trim(),
    )
    await setCell(page, "D8", "=A1")
    assert.equal(await cellFormula(page, "D8"), "=A1")
    await page.getByTestId("undo-btn").click()
    assert.equal(await cellFormula(page, "D8"), "=$A$1", "Undo must restore exact $A$1 flags")
    const revAfterUndo = Number(
      (await page.getByTestId("session-revision").innerText()).replace("rev ", "").trim(),
    )
    assert.equal(revAfterUndo, revBeforeOverwrite + 2, "Undo must advance to a fresh revision")

    // Structural +Row above row 1: A1 (7) moves to A2, D8 (=$A$1) moves to D9 and rewrites to =$A$2
    await page.getByTestId("cell-A1").click()
    await page.getByTestId("insert-row-btn").click()
    assert.equal(await cellDisplay(page, "A2"), "7")
    assert.equal(await cellFormula(page, "D9"), "=$A$2", "absolute ref must follow moved cell on +Row")
    assert.equal(await cellDisplay(page, "D9"), "7")
    await page.getByTestId("undo-btn").click()
    assert.equal(await cellFormula(page, "D8"), "=$A$1")

    await context.close()
    console.log("ok   browser 2: fill, mixed refs (=A1/$A1/A$1/$A$1), reload A2=9, +Row structural rewrite, Undo preserves $ flags")
  }

  // ── Test 3: Rapid Tab/Enter navigation + async pending save draftVersion guard ──
  {
    const context = await browser.newContext()
    const page = await context.newPage()
    await page.goto(`${server.baseUrl}/?key=test-rapid-keys`)
    await page.getByTestId("create-new-btn").click()
    await page.getByTestId("sheet-grid").waitFor()

    await page.getByTestId("cell-A1").click()
    const input = page.getByTestId("formula-input")
    await input.focus()

    // Rapid Tab & Enter across two rows without artificial waits
    await page.keyboard.type("10")
    await page.keyboard.press("Tab")
    await page.keyboard.type("20")
    await page.keyboard.press("Tab")
    await page.keyboard.type("=A1 + B1")
    await page.keyboard.press("Enter")

    await page.getByTestId("cell-A2").click()
    await page.keyboard.type("5")
    await page.keyboard.press("Tab")
    await page.keyboard.type("=A2 + 10")
    await page.keyboard.press("Tab")
    await page.keyboard.type("=SUM(A1:B2)")
    await page.keyboard.press("Enter")

    assert.equal(await cellDisplay(page, "A1"), "10")
    assert.equal(await cellDisplay(page, "B1"), "20")
    assert.equal(await cellDisplay(page, "C1"), "30")
    assert.equal(await cellDisplay(page, "A2"), "5")
    assert.equal(await cellDisplay(page, "B2"), "15")
    assert.equal(await cellDisplay(page, "C2"), "50")

    await page.reload()
    await page.getByTestId("sheet-grid").waitFor()
    assert.equal(await cellDisplay(page, "C1"), "30")
    assert.equal(await cellDisplay(page, "C2"), "50")

    // Async pending save draftVersion guard (DESIGN.md §7: submit 7, type 8 while saving!)
    await page.goto(`${server.baseUrl}/?key=test-async-draft&saveDelayMs=200`)
    await page.getByTestId("create-new-btn").click()
    await page.getByTestId("sheet-grid").waitFor()

    await page.getByTestId("cell-A1").click()
    await input.fill("7")
    await page.keyboard.press("Enter") // starts async 200ms save for "7"

    assert.equal((await page.getByTestId("session-status").innerText()).trim(), "saving")
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 0")
    assert.equal(await cellDisplay(page, "A1"), "", "previous snapshot must stay visible while saving")

    // While save for "7" is still pending, user types "8" in the editor!
    await input.fill("8")
    // Pressing Enter while saving must NOT drop "8" or start an overlapping save
    await page.keyboard.press("Enter")
    assert.equal((await page.getByTestId("session-status").innerText()).trim(), "saving")

    // Wait for save of "7" to resolve
    await page.waitForFunction(
      () => document.querySelector('[data-testid="session-status"]')?.textContent?.trim() === "ready",
    )
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 1")
    assert.equal(await cellDisplay(page, "A1"), "7", "committed cell A1 must now show 7")
    assert.equal(await input.inputValue(), "8", "draft '8' must NOT be cleared when save for '7' resolves")
    assert.ok((await page.getByTestId("draft-meta").innerText()).includes("(unsaved)"))

    // Commit "8" now that session is ready
    await page.keyboard.press("Enter")
    await page.waitForFunction(
      () => document.querySelector('[data-testid="session-revision"]')?.textContent?.trim() === "rev 2",
    )
    assert.equal(await cellDisplay(page, "A1"), "8")

    await context.close()
    console.log("ok   browser 3: rapid Tab/Enter + async pending save draftVersion guard (7 committed, 8 kept)")
  }

  // ── Test 4: Real Chromium CDP IME composition during observer refresh & async save ack ──
  {
    const context = await browser.newContext()
    const page = await context.newPage()
    const cdp = await context.newCDPSession(page)

    await page.goto(`${server.baseUrl}/?key=test-ime&saveDelayMs=250`)
    await page.getByTestId("create-new-btn").click()
    await page.getByTestId("sheet-grid").waitFor()

    await page.getByTestId("cell-A1").click()
    const input = page.getByTestId("formula-input")
    await input.fill("7")
    await page.getByTestId("commit-btn").click() // starts 250ms async save for "7"
    assert.equal((await page.getByTestId("session-status").innerText()).trim(), "saving")

    // Clear editor and begin genuine Chromium IME composition ("ni") while save is in flight
    await input.fill("")
    await input.focus()
    await cdp.send("Input.imeSetComposition", {
      text: "ni",
      selectionStart: 2,
      selectionEnd: 2,
    })

    // Fire an explicit observer refresh mid-composition
    await page.evaluate(() => window.__continuoController?.triggerObserverRefresh())

    // Wait for the in-flight SaveSucceeded(rev 1) for "7" to complete WHILE STILL COMPOSING!
    await page.waitForFunction(
      () => document.querySelector('[data-testid="session-revision"]')?.textContent?.trim() === "rev 1",
    )

    // Grid cell A1 updated to committed "7", while live IME buffer "ni" is completely untouched!
    assert.equal(await cellDisplay(page, "A1"), "7")
    assert.equal(await input.inputValue(), "ni", "mid-composition IME text must NOT be clobbered")

    // Finalize IME composition to "你好"
    await cdp.send("Input.insertText", { text: "你好" })
    assert.equal(await input.inputValue(), "你好", "composed text must have zero 'ni' artifact")

    // Commit composed text and verify across reload
    await page.keyboard.press("Enter")
    await page.waitForFunction(
      () => document.querySelector('[data-testid="session-revision"]')?.textContent?.trim() === "rev 2",
    )
    assert.equal(await cellDisplay(page, "A1"), "你好")

    await page.reload()
    await page.getByTestId("sheet-grid").waitFor()
    assert.equal(await cellDisplay(page, "A1"), "你好")

    await context.close()
    console.log("ok   browser 4: real Chromium CDP IME composition ('ni' -> '你好') survives mid-composition refresh & save ack")
  }

  // ── Test 5: QuotaExceededError on edit & undo, draft/history preservation, Retry & Reload ──
  {
    const context = await browser.newContext()
    const page = await context.newPage()
    await page.addInitScript(() => {
      window.__failNextWrite = false
      const origSet = Storage.prototype.setItem
      Storage.prototype.setItem = function (...args) {
        if (window.__failNextWrite) {
          throw new DOMException("Storage quota exceeded", "QuotaExceededError")
        }
        return origSet.apply(this, args)
      }
    })

    await page.goto(`${server.baseUrl}/?key=test-quota`)
    await page.getByTestId("create-new-btn").click()
    await page.getByTestId("sheet-grid").waitFor()

    await setCell(page, "A1", "10")
    await setCell(page, "A2", "20")
    await setCell(page, "B1", "=SUM(A1:A2)")
    assert.equal(await cellDisplay(page, "B1"), "30")
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 3")

    // Fault 1: QuotaExceededError during cell edit
    await page.evaluate(() => {
      window.__failNextWrite = true
    })
    await page.getByTestId("cell-A1").click()
    const input = page.getByTestId("formula-input")
    await input.fill("99")
    await page.keyboard.press("Enter")

    await page.getByTestId("error-banner").waitFor()
    assert.ok((await page.getByTestId("error-message").innerText()).includes("quota"))
    assert.equal(await cellDisplay(page, "A1"), "10", "committed A1 must remain 10 on failed save")
    assert.equal(await cellDisplay(page, "B1"), "30", "committed B1 must remain 30 on failed save")
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 3")
    assert.equal(await input.inputValue(), "99", "unsaved draft '99' must be retained for retry")

    // Clear fault & click Retry Save
    await page.evaluate(() => {
      window.__failNextWrite = false
    })
    await page.getByTestId("retry-save-btn").click()
    assert.equal(await page.getByTestId("error-banner").count(), 0)
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 4")
    assert.equal(await cellDisplay(page, "A1"), "99")
    assert.equal(await cellDisplay(page, "B1"), "119")

    // Fault 2: QuotaExceededError during Undo (history MUST NOT be popped!)
    await page.evaluate(() => {
      window.__failNextWrite = true
    })
    await page.getByTestId("undo-btn").click()
    await page.getByTestId("error-banner").waitFor()
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 4")
    assert.equal(await cellDisplay(page, "A1"), "99")
    assert.equal(await page.getByTestId("undo-btn").isDisabled(), false, "undo stack must stay intact")

    // Clear fault & click Retry Save -> Undo succeeds under fresh rev 5!
    await page.evaluate(() => {
      window.__failNextWrite = false
    })
    await page.getByTestId("retry-save-btn").click()
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 5")
    assert.equal(await cellDisplay(page, "A1"), "10")
    assert.equal(await cellDisplay(page, "B1"), "30")

    // Reload from real localStorage -> rev 5 survives
    await page.reload()
    await page.getByTestId("sheet-grid").waitFor()
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 5")
    assert.equal(await cellDisplay(page, "A1"), "10")
    assert.equal(await cellDisplay(page, "B1"), "30")

    await context.close()
    console.log("ok   browser 5: QuotaExceededError on edit & undo preserves state/draft/history, Retry & reload succeed")
  }

  // ── Test 6: Corrupt localStorage preserves exact raw bytes & enters Recovery ──
  {
    const context = await browser.newContext()
    const page = await context.newPage()
    const corruptRaw = '{"version":1,"corrupt":true,"payload":"KEEP_ME_UNMODIFIED"}'
    await page.addInitScript((raw) => {
      if (localStorage.getItem("test-corrupt") === null) {
        localStorage.setItem("test-corrupt", raw)
      }
    }, corruptRaw)

    await page.goto(`${server.baseUrl}/?key=test-corrupt`)
    await page.getByTestId("recovery-banner").waitFor()
    assert.equal((await page.getByTestId("session-status").innerText()).trim(), "recovery")
    assert.equal(await page.getByTestId("create-new-btn").count(), 0)
    assert.equal((await page.getByTestId("preserved-raw").innerText()).trim(), corruptRaw)
    assert.equal(
      await page.evaluate(() => localStorage.getItem("test-corrupt")),
      corruptRaw,
      "corrupt localStorage bytes must be preserved untouched",
    )

    await page.reload()
    await page.getByTestId("recovery-banner").waitFor()
    assert.equal(await page.evaluate(() => localStorage.getItem("test-corrupt")), corruptRaw)

    await context.close()
    console.log("ok   browser 6: corrupt localStorage enters recovery and preserves stored bytes untouched")
  }

  // ── Test 7: Large TSV paste (200x5 = 1,000 cells + SUM) followed by Undo, Redo & Reload ──
  {
    const context = await browser.newContext()
    const page = await context.newPage()
    await page.goto(`${server.baseUrl}/?key=test-large-paste`)
    await page.getByTestId("create-new-btn").click()
    await page.getByTestId("sheet-grid").waitFor()

    await setCell(page, "F1", "=SUM(A1:E200)")
    assert.equal(await cellDisplay(page, "F1"), "0")
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 1")

    const rows = 200
    const cols = 5
    const lines = []
    let expectedSum = 0
    for (let r = 0; r < rows; r++) {
      const vals = []
      for (let c = 0; c < cols; c++) {
        const v = r * cols + c + 1
        expectedSum += v
        vals.push(String(v))
      }
      lines.push(vals.join("\t"))
    }
    const tsv = lines.join("\n")

    await page.getByTestId("cell-A1").click()
    const tPaste0 = performance.now()
    await page.evaluate((payload) => {
      const el = document.querySelector('[data-testid="formula-input"]')
      const dt = new DataTransfer()
      dt.setData("text/plain", payload)
      el.dispatchEvent(new ClipboardEvent("paste", { clipboardData: dt, bubbles: true, cancelable: true }))
    }, tsv)
    await page.waitForFunction(
      () => document.querySelector('[data-testid="session-revision"]')?.textContent?.trim() === "rev 2",
    )
    metrics.largePasteMs = Math.round(performance.now() - tPaste0)
    metrics.largePasteCells = rows * cols
    metrics.largePasteBytes = await page.evaluate(
      () => (localStorage.getItem("test-large-paste") ?? "").length,
    )

    assert.equal((await page.getByTestId("cell-count").innerText()).trim(), "1001 cells")
    assert.equal(await cellDisplay(page, "F1"), String(expectedSum))
    assert.equal(await cellDisplay(page, "A1"), "1")
    assert.equal(await cellDisplay(page, "E1"), "5")

    // Single Undo must revert all 1,000 pasted cells under fresh rev 3!
    const tUndo0 = performance.now()
    await page.getByTestId("undo-btn").click()
    await page.waitForFunction(
      () => document.querySelector('[data-testid="session-revision"]')?.textContent?.trim() === "rev 3",
    )
    metrics.largeUndoMs = Math.round(performance.now() - tUndo0)
    assert.equal((await page.getByTestId("cell-count").innerText()).trim(), "1 cells")
    assert.equal(await cellDisplay(page, "F1"), "0")
    assert.equal(await cellDisplay(page, "A1"), "")

    // Redo restores all 1,000 cells under rev 4
    const tRedo0 = performance.now()
    await page.getByTestId("redo-btn").click()
    await page.waitForFunction(
      () => document.querySelector('[data-testid="session-revision"]')?.textContent?.trim() === "rev 4",
    )
    metrics.largeRedoMs = Math.round(performance.now() - tRedo0)
    assert.equal((await page.getByTestId("cell-count").innerText()).trim(), "1001 cells")
    assert.equal(await cellDisplay(page, "F1"), String(expectedSum))

    // Reload verifies full 1,001-cell persistence & cold evaluation
    const tReload0 = performance.now()
    await page.reload()
    await page.getByTestId("sheet-grid").waitFor()
    metrics.largeReloadMs = Math.round(performance.now() - tReload0)
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 4")
    assert.equal((await page.getByTestId("cell-count").innerText()).trim(), "1001 cells")
    assert.equal(await cellDisplay(page, "F1"), String(expectedSum))

    await context.close()
    console.log(
      `ok   browser 7: large paste (${metrics.largePasteCells} cells, ${metrics.largePasteBytes} chars stored, paste=${metrics.largePasteMs}ms, undo=${metrics.largeUndoMs}ms, redo=${metrics.largeRedoMs}ms, reload=${metrics.largeReloadMs}ms)`,
    )
  }

  // ── Test 8: Measure actual Chromium real `localStorage` quota limit ──
  {
    const context = await browser.newContext()
    const page = await context.newPage()
    await page.goto(`${server.baseUrl}/?key=test-quota-probe-init`)
    const probe = await page.evaluate(() => {
      const key = "__continuo_quota_probe__"
      localStorage.clear()
      let lo = 0
      let hi = 12_000_000 // 12M UTF-16 code units (~24 MiB)
      let errName = ""
      while (lo + 16_384 < hi) {
        const mid = Math.floor((lo + hi) / 2)
        try {
          localStorage.setItem(key, "x".repeat(mid))
          lo = mid
        } catch (err) {
          errName = err instanceof Error ? `${err.name}: ${err.message}` : String(err)
          hi = mid
        }
      }
      localStorage.removeItem(key)
      return { maxChars: lo, errName }
    })
    metrics.realStorageQuotaChars = probe.maxChars
    metrics.realStorageQuotaError = probe.errName
    assert.ok(probe.maxChars > 1_000_000, "Chromium localStorage should store > 1M chars")
    assert.ok(probe.errName.includes("QuotaExceededError"), "overflow must throw QuotaExceededError")
    await context.close()
    console.log(
      `ok   browser 8: Chromium localStorage real quota probe = ~${metrics.realStorageQuotaChars.toLocaleString()} UTF-16 chars (${metrics.realStorageQuotaError})`,
    )
  }

  // ── Test 9: P1 — Unsaved draft blocks Fill/Delete Row and cannot destroy other cells ──
  {
    const context = await browser.newContext()
    const page = await context.newPage()
    await page.goto(`${server.baseUrl}/?key=test-p1-draft-guard`)
    await page.getByTestId("create-new-btn").click()
    await page.getByTestId("sheet-grid").waitFor()

    // Exact reviewer repro: A2 = 99, select blank A1, type 7 without committing
    await setCell(page, "A2", "99")
    assert.equal(await cellDisplay(page, "A2"), "99")
    await page.getByTestId("cell-A1").click()
    const input = page.getByTestId("formula-input")
    await input.fill("7")

    // Sheet-level commands must be disabled until the draft is committed or discarded
    assert.equal(await page.getByTestId("fill-down-btn").isDisabled(), true)
    assert.equal(await page.getByTestId("fill-btn").isDisabled(), true)
    assert.equal(await page.getByTestId("fill-diag-btn").isDisabled(), true)
    assert.equal(await page.getByTestId("delete-row-btn").isDisabled(), true)
    assert.equal(await page.getByTestId("insert-row-btn").isDisabled(), true)
    assert.equal(await page.getByTestId("delete-col-btn").isDisabled(), true)
    assert.equal(await page.getByTestId("insert-col-btn").isDisabled(), true)
    assert.equal(await page.getByTestId("undo-btn").isDisabled(), true)
    assert.equal(await page.getByTestId("discard-draft-btn").isDisabled(), false)

    // Even direct programmatic controller calls must refuse while draft is dirty
    const bypassed = await page.evaluate(() => {
      const ctrl = window.__continuoController
      const fillOk = ctrl.submitFill({ row: 0, col: 0 }, { row: 1, col: 0 }, { row: 1, col: 0 })
      ctrl.submitDeleteRows(0, 1)
      return fillOk
    })
    assert.equal(bypassed, false)
    assert.equal(await cellDisplay(page, "A2"), "99", "A2 must survive unsaved A1 draft")
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 1")

    // Reload: A2 must still be 99
    await page.reload()
    await page.getByTestId("sheet-grid").waitFor()
    assert.equal(await cellDisplay(page, "A2"), "99")

    // Discard draft -> Delete Row cleanly moves A2 (99) into A1 without stale draft overwrite
    await page.getByTestId("cell-A1").click()
    await input.fill("7")
    await page.getByTestId("discard-draft-btn").click()
    assert.equal(await input.inputValue(), "")
    assert.equal(await page.getByTestId("delete-row-btn").isDisabled(), false)
    await page.getByTestId("delete-row-btn").click()
    assert.equal(await cellDisplay(page, "A1"), "99")
    assert.equal(await input.inputValue(), "99")

    // Commit draft -> Fill Down 1 fills the committed 7 into A2 cleanly
    await setCell(page, "A1", "7")
    await page.getByTestId("cell-A1").click()
    await page.getByTestId("fill-down-btn").click()
    assert.equal(await cellDisplay(page, "A2"), "7")
    await page.reload()
    await page.getByTestId("sheet-grid").waitFor()
    assert.equal(await cellDisplay(page, "A2"), "7")

    await context.close()
    console.log("ok   browser 9: P1 unsaved draft blocks Fill/DeleteRow/Undo; Discard & Commit paths safe")
  }

  // ── Test 10: Viewport jump to populated cell A31 displays value without revision change ──
  {
    const context = await browser.newContext()
    const page = await context.newPage()
    await page.goto(`${server.baseUrl}/?key=test-viewport-jump`)
    await page.getByTestId("create-new-btn").click()
    await page.getByTestId("sheet-grid").waitFor()

    const jump = page.getByTestId("jump-cell-input")
    await jump.fill("A31")
    await jump.press("Enter")
    await setCell(page, "A31", "7")
    assert.equal(await cellDisplay(page, "A31"), "7")

    // Jump away to A1 (viewport shifts to R1-30), then jump back to A31 at the same revision
    await jump.fill("A1")
    await jump.press("Enter")
    await jump.fill("A31")
    await jump.press("Enter")
    assert.equal(await cellDisplay(page, "A31"), "7", "jumping to off-screen A31 must populate grid cell")
    assert.equal(await page.getByTestId("formula-input").inputValue(), "7")

    // Reload (starts at R1-30 with rev 1) and jump straight to A31
    await page.reload()
    await page.getByTestId("sheet-grid").waitFor()
    await jump.fill("A31")
    await jump.press("Enter")
    assert.equal(await cellDisplay(page, "A31"), "7", "post-reload jump to A31 must display 7")
    assert.equal(await page.getByTestId("formula-input").inputValue(), "7")

    await context.close()
    console.log("ok   browser 10: viewport jump to off-screen populated A31 renders value immediately")
  }

  // ── Test 11: Out-of-bounds 2x2 paste at Z1000 rejects atomically (no partial commit) ──
  {
    const context = await browser.newContext()
    const page = await context.newPage()
    await page.goto(`${server.baseUrl}/?key=test-oob-paste`)
    await page.getByTestId("create-new-btn").click()
    await page.getByTestId("sheet-grid").waitFor()

    const jump = page.getByTestId("jump-cell-input")
    await jump.fill("Z1000")
    await jump.press("Enter")
    await setCell(page, "Z1000", "keep")
    assert.equal(await cellDisplay(page, "Z1000"), "keep")
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 1")

    await page.evaluate(() => {
      const el = document.querySelector('[data-testid="formula-input"]')
      const dt = new DataTransfer()
      dt.setData("text/plain", "1\t2\n3\t4")
      el.dispatchEvent(new ClipboardEvent("paste", { clipboardData: dt, bubbles: true, cancelable: true }))
    })

    await page.getByTestId("error-banner").waitFor()
    assert.ok((await page.getByTestId("error-message").innerText()).includes("outside grid bounds"))
    assert.equal((await page.getByTestId("session-revision").innerText()).trim(), "rev 1")
    assert.equal(await cellDisplay(page, "Z1000"), "keep", "Z1000 must not be partially overwritten")

    await page.reload()
    await page.getByTestId("sheet-grid").waitFor()
    await jump.fill("Z1000")
    await jump.press("Enter")
    assert.equal(await cellDisplay(page, "Z1000"), "keep")

    await context.close()
    console.log("ok   browser 11: out-of-bounds 2x2 paste at Z1000 rejects atomically without partial commit")
  }

  // ── Test 12: Denied `window.localStorage` getter enters Recovery Mode without crashing ──
  {
    const context = await browser.newContext()
    const page = await context.newPage()
    const pageErrors = []
    page.on("pageerror", (err) => pageErrors.push(err.message))
    await page.addInitScript(() => {
      Object.defineProperty(window, "localStorage", {
        configurable: true,
        get() {
          throw new DOMException(
            "Failed to read the 'localStorage' property from 'Window': Access is denied for this document.",
            "SecurityError",
          )
        },
      })
    })

    await page.goto(`${server.baseUrl}/?key=test-denied-storage`)
    await page.getByTestId("recovery-banner").waitFor()
    assert.equal(pageErrors.length, 0, `expected zero uncaught page errors, got: ${pageErrors.join("; ")}`)
    assert.equal((await page.getByTestId("session-status").innerText()).trim(), "recovery")
    assert.ok((await page.getByTestId("recovery-reason").innerText()).includes("Access is denied"))
    assert.equal(await page.getByTestId("create-new-btn").count(), 0)

    await context.close()
    console.log("ok   browser 12: denied window.localStorage getter enters Recovery Mode cleanly without crashing")
  }

  // ── Test 13: Boundary fill guards at bottom row (A1000) and right edge (Z1) ──
  {
    const context = await browser.newContext()
    const page = await context.newPage()
    await page.goto(`${server.baseUrl}/?key=test-fill-boundary`)
    await page.getByTestId("create-new-btn").click()
    await page.getByTestId("sheet-grid").waitFor()

    const jump = page.getByTestId("jump-cell-input")
    await jump.fill("B1000")
    await jump.press("Enter")
    await setCell(page, "B1000", "99")
    await jump.fill("A1000")
    await jump.press("Enter")
    await setCell(page, "A1000", "7")

    // At the bottom row (A1000), both Fill Down 1 and Fill +1R,+1C must be disabled (never overwrite B1000!)
    assert.equal(await page.getByTestId("fill-down-btn").isDisabled(), true)
    assert.equal(await page.getByTestId("fill-diag-btn").isDisabled(), true)
    assert.equal(await cellDisplay(page, "B1000"), "99")

    // At the right edge (Z1), Fill +1R,+1C must be disabled while Fill Down 1 remains enabled
    await jump.fill("Z2")
    await jump.press("Enter")
    await setCell(page, "Z2", "88")
    await jump.fill("Z1")
    await jump.press("Enter")
    await setCell(page, "Z1", "5")
    assert.equal(await page.getByTestId("fill-diag-btn").isDisabled(), true)
    assert.equal(await page.getByTestId("fill-down-btn").isDisabled(), false)
    assert.equal(await cellDisplay(page, "Z2"), "88")

    await context.close()
    console.log("ok   browser 13: boundary fill guards disable Fill Down / +1R,+1C at A1000 and Z1 without clobbering neighbors")
  }

  // ── Test 14: Sample workbook, point-and-click formulas (`=` + click), and Arrow navigation ──
  {
    const context = await browser.newContext()
    const page = await context.newPage()

    // Part A: Open Sample Workbook from welcome screen
    await page.goto(`${server.baseUrl}/?key=test-sample-ux`)
    await page.getByTestId("load-sample-btn").click()
    await page.getByTestId("sheet-grid").waitFor()
    assert.equal(await cellDisplay(page, "D2"), "95")
    assert.equal(await cellDisplay(page, "E2"), "105")
    assert.equal(await cellDisplay(page, "F2"), "High")
    assert.equal(await cellDisplay(page, "E5"), "290")

    // Part B: Exact user flow — type 1, ArrowDown, type 2, ArrowDown, type =, click A1, +, click A2, Enter
    await page.goto(`${server.baseUrl}/?key=test-formula-click-arrows`)
    await page.getByTestId("create-new-btn").click()
    await page.getByTestId("sheet-grid").waitFor()

    await page.getByTestId("cell-A1").click()
    const input = page.getByTestId("formula-input")
    await page.keyboard.type("1")
    await page.keyboard.press("ArrowDown")
    assert.equal((await page.getByTestId("active-cell-label").innerText()).trim(), "A2")
    assert.equal(await cellDisplay(page, "A1"), "1")

    await page.keyboard.type("2")
    await page.keyboard.press("ArrowDown")
    assert.equal((await page.getByTestId("active-cell-label").innerText()).trim(), "A3")
    assert.equal(await cellDisplay(page, "A2"), "2")

    // Click-to-reference formula building (`=` -> click A1 -> `+` -> click A2 -> Enter)
    await page.keyboard.type("=")
    await page.getByTestId("cell-A1").click()
    assert.equal(await page.getByTestId("error-banner").count(), 0, "clicking A1 after '=' must not error")
    assert.equal((await page.getByTestId("active-cell-label").innerText()).trim(), "A3")
    assert.equal(await input.inputValue(), "=A1")

    await page.keyboard.type("+")
    await page.getByTestId("cell-A2").click()
    assert.equal(await input.inputValue(), "=A1+A2")
    await page.keyboard.press("Enter")
    assert.equal(await cellDisplay(page, "A3"), "3")
    assert.equal(await cellFormula(page, "A3"), "=A1 + A2")

    // ArrowUp / ArrowRight / ArrowLeft grid navigation from A4
    assert.equal((await page.getByTestId("active-cell-label").innerText()).trim(), "A4")
    await page.keyboard.press("ArrowUp")
    assert.equal((await page.getByTestId("active-cell-label").innerText()).trim(), "A3")
    await page.keyboard.press("ArrowUp")
    assert.equal((await page.getByTestId("active-cell-label").innerText()).trim(), "A2")
    await page.keyboard.press("ArrowRight")
    assert.equal((await page.getByTestId("active-cell-label").innerText()).trim(), "B2")
    await page.keyboard.press("ArrowLeft")
    assert.equal((await page.getByTestId("active-cell-label").innerText()).trim(), "A2")

    // Formula range via click + Shift+click (`=SUM(A1:A2)`) in B3
    await page.getByTestId("cell-B3").click()
    await page.keyboard.type("=SUM(")
    await page.getByTestId("cell-A1").click()
    await page.getByTestId("cell-A2").click({ modifiers: ["Shift"] })
    assert.equal(await input.inputValue(), "=SUM(A1:A2")
    await page.keyboard.type(")")
    await page.keyboard.press("Enter")
    assert.equal(await cellDisplay(page, "B3"), "3")

    // Keyboard arrow formula picking (`=` + ArrowUp in B4 picks B3!)
    assert.equal((await page.getByTestId("active-cell-label").innerText()).trim(), "B4")
    await page.keyboard.type("=")
    await page.keyboard.press("ArrowUp")
    assert.equal(await input.inputValue(), "=B3")
    await page.keyboard.press("Enter")
    assert.equal(await cellDisplay(page, "B4"), "3")

    await context.close()
    console.log("ok   browser 14: sample workbook, click/Shift+click formula refs, and full Arrow navigation")
  }

  console.log("\n=== Tested Chromium Environment Summary ===")
  console.log(JSON.stringify(metrics, null, 2))
} finally {
  await browser.close()
  await server.stop()
}
