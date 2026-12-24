// browsers.mjs MODULE BROWSER... runs the checks in Playwright's browsers (chromium, webkit).
import { createServer } from 'node:http'
import { readFileSync } from 'node:fs'
import { join } from 'node:path'
import * as playwright from 'playwright'
const [module, ...names] = process.argv.slice(2)
const files = {
  '/host.mjs': join(import.meta.dirname, '../../std/rt/stask/host.mjs'),
  '/checks.mjs': join(import.meta.dirname, 'checks.mjs'),
  '/module.wasm': module,
}
const server = createServer((req, res) => {
  const file = files[req.url]
  const type = !file ? 'text/html' : file.endsWith('.wasm') ? 'application/wasm' : 'text/javascript'
  res.writeHead(200, { 'content-type': type }).end(file ? readFileSync(file) : '<!doctype html>')
}).listen(0, '127.0.0.1')
await new Promise((r) => server.once('listening', r))
for (const name of names) {
  const browser = await playwright[name].launch()
  const page = await browser.newPage()
  page.on('console', (m) => console.log(`${name}: ${m.text()}`))
  await page.goto(`http://127.0.0.1:${server.address().port}/`)
  await page.evaluate(async () => {
    const [{ bloodTasks }, { check }] = await Promise.all([import('/host.mjs'), import('/checks.mjs')])
    const bytes = await (await fetch('/module.wasm')).arrayBuffer()
    await check(bloodTasks, (imports) => WebAssembly.instantiate(bytes, imports), (line) => console.log(line))
  })
  await browser.close()
}
server.close()
