#!/usr/bin/env node
// Headless Chromium and Firefox browser + accessibility test suite for site-dist/ (RFC-0014).
// Run after `node site/build.mjs`: `node site/browser.spec.mjs` (or `npm --prefix site run test:browser`).

import assert from 'node:assert/strict'
import { createServer } from 'node:http'
import { existsSync, readFileSync } from 'node:fs'
import { dirname, join, posix } from 'node:path'
import { fileURLToPath } from 'node:url'
import { chromium, firefox } from 'playwright'
import { PROTOCOL, makeProfile } from './play/config.js'
import { formatShareLink, parseShareLink } from './play/url.js'

const siteDir = dirname(fileURLToPath(import.meta.url))
const root = join(siteDir, '..')
const dist = join(root, 'site-dist')

const MIME_TYPES = {
  html: 'text/html; charset=utf-8',
  css: 'text/css; charset=utf-8',
  js: 'text/javascript; charset=utf-8',
  mjs: 'text/javascript; charset=utf-8',
  json: 'application/json; charset=utf-8',
  svg: 'image/svg+xml',
  png: 'image/png',
  woff2: 'font/woff2',
  wasm: 'application/wasm',
  ico: 'image/x-icon',
  log: 'application/octet-stream',
  xml: 'application/xml; charset=utf-8',
}

function startStaticServer() {
  assert.ok(existsSync(join(dist, 'index.html')), `missing ${dist}/index.html; run node site/build.mjs first`)
  const server = createServer((req, res) => {
    let pathname = posix.normalize(decodeURIComponent(new URL(req.url, 'http://127.0.0.1').pathname))
    if (pathname.startsWith('/bloodline/')) pathname = pathname.slice('/bloodline'.length)
    if (pathname.endsWith('/')) pathname += 'index.html'
    const file = join(dist, pathname)
    const found = existsSync(file) && /\.\w+$/.test(pathname)
    const ext = pathname.split('.').pop()
    res.writeHead(found ? 200 : 404, {
      'content-type': MIME_TYPES[ext] ?? 'application/octet-stream',
    })
    res.end(readFileSync(found ? file : join(dist, '404.html')))
  })
  return new Promise((resolve) => {
    server.listen(0, '127.0.0.1', () => {
      const { port } = server.address()
      resolve({ server, baseUrl: `http://127.0.0.1:${port}/bloodline` })
    })
  })
}

async function checkAccessibility(page, routeName) {
  const issues = await page.evaluate(() => {
    const problems = []
    if (document.documentElement.lang !== 'en') problems.push('missing <html lang="en">')
    if (document.querySelectorAll('main').length !== 1) problems.push('expected exactly one <main>')
    if (document.querySelectorAll('h1').length !== 1) problems.push('expected exactly one <h1>')
    if (!document.querySelector('a.skip[href="#main"]')) problems.push('missing skip-to-content link')

    for (const img of document.querySelectorAll('img')) {
      if (!img.hasAttribute('alt')) problems.push(`<img> missing alt: ${img.src}`)
    }
    for (const svg of document.querySelectorAll('svg[role="img"]')) {
      if (!svg.getAttribute('aria-label')?.trim()) problems.push('<svg role="img"> missing aria-label')
    }
    for (const ctrl of document.querySelectorAll('input, select, textarea')) {
      if (ctrl.type === 'hidden') continue
      const id = ctrl.id
      const hasForLabel = id ? Boolean(document.querySelector(`label[for="${CSS.escape(id)}"]`)) : false
      const hasParentLabel = Boolean(ctrl.closest('label'))
      const hasAria = Boolean(ctrl.getAttribute('aria-label')?.trim() || ctrl.getAttribute('aria-labelledby')?.trim())
      if (!hasForLabel && !hasParentLabel && !hasAria) {
        problems.push(`unlabelled control: <${ctrl.tagName.toLowerCase()} id="${id}">`)
      }
    }
    return problems
  })
  assert.deepEqual(issues, [], `accessibility issues on ${routeName}: ${issues.join('; ')}`)
}

async function runBrowserSuite(name, browserType, baseUrl) {
  const browser = await browserType.launch({ headless: true })
  try {
    const context = await browser.newContext({ reducedMotion: 'no-preference' })
    const page = await context.newPage()

    const consoleErrors = []
    const pageErrors = []
    const thirdPartyRequests = []

    page.on('console', (msg) => {
      if (msg.type() === 'error') consoleErrors.push(msg.text())
    })
    page.on('pageerror', (err) => pageErrors.push(err.message))
    page.on('request', (req) => {
      const url = req.url()
      if (!url.startsWith('http://127.0.0.1:') && !url.startsWith('data:') && !url.startsWith('blob:')) {
        thirdPartyRequests.push(url)
      }
    })

    // 1. Primary routes load cleanly with accessibility checks.
    for (const route of ['/', '/docs/', '/benchmarks/', '/play/']) {
      await page.goto(`${baseUrl}${route}`, { waitUntil: 'networkidle' })
      if (route === '/play/') {
        await page.waitForFunction(
          () => document.getElementById('play-verdict')?.textContent !== 'Pending',
          { timeout: 15_000 },
        )
      }
      await checkAccessibility(page, `${name}:${route}`)
    }

    // 2. Golden link verification for every planted bug mode against conformance/golden.tsv.
    const goldenCases = [
      {
        label: 'Raft VoteAmnesia seed 274',
        seed: 274n,
        cfg: { ...makeProfile(PROTOCOL.RAFT, 'storm'), bug: 1, max_events: 5000 },
        expectedHash: 'e135fa216fd46be8',
        expectedViolation: 'TwoLeaders',
      },
      {
        label: 'Raft AckBeforeFsync seed 5',
        seed: 5n,
        cfg: { ...makeProfile(PROTOCOL.RAFT, 'storm'), bug: 2, max_events: 5000 },
        expectedHash: 'e5c68968031df7b4',
        expectedViolation: 'CommittedEntryLost',
      },
      {
        label: 'Vein IssueBeforeSync seed 1',
        seed: 1n,
        cfg: { ...makeProfile(PROTOCOL.VEIN, 'storm'), bug: 1, max_events: 5000 },
        expectedHash: '8cf02ebcc431eea1',
        expectedViolation: 'IndexReused',
      },
    ]

    for (const tc of goldenCases) {
      const query = formatShareLink({ seed: tc.seed, config: tc.cfg })
      await page.goto(`${baseUrl}/play/${query}`, { waitUntil: 'networkidle' })
      await page.waitForFunction(
        (expected) => document.getElementById('play-hash')?.textContent?.startsWith(expected),
        tc.expectedHash,
        { timeout: 15_000 },
      )
      const verdict = await page.locator('#play-verdict').textContent()
      assert.ok(
        verdict.includes(tc.expectedViolation),
        `${name} ${tc.label}: expected ${tc.expectedViolation} in verdict, got ${verdict}`,
      )
      assert.ok(
        /event #\d+/.test(verdict),
        `${name} ${tc.label}: expected event index in verdict, got ${verdict}`,
      )
      assert.ok((await page.locator('#play-topology svg').count()) === 1, `${name}: missing topology SVG`)
      assert.ok((await page.locator('#play-timeline svg').count()) === 1, `${name}: missing timeline SVG`)
      assert.ok((await page.locator('#play-records tr').count()) > 0, `${name}: empty record table`)
    }

    // 3. Slider change updates URL via history.replaceState and round-trips cleanly on reload.
    await page.locator('#ctrl-drop_ppm').fill('250000')
    await page.locator('#ctrl-drop_ppm').dispatchEvent('input')
    await page.waitForFunction(
      () => new URL(window.location.href).searchParams.has('chaos'),
      { timeout: 5_000 },
    )
    const updatedUrl = page.url()
    const parsedAfterSlider = parseShareLink(updatedUrl)
    assert.equal(parsedAfterSlider.config.drop_ppm, 250_000, `${name}: URL did not reflect slider change`)

    await page.reload({ waitUntil: 'networkidle' })
    await page.waitForFunction(
      () => document.getElementById('play-verdict')?.textContent !== 'Pending',
      { timeout: 15_000 },
    )
    assert.equal(await page.locator('#ctrl-drop_ppm').inputValue(), '250000', `${name}: slider value did not round-trip`)

    // 4. Keyboard scrubbing (ArrowLeft / ArrowRight) updates cursor cleanly.
    const beforeCursor = await page.locator('#play-cursor-label').textContent()
    await page.locator('h1').click() // blur form controls so keyboard shortcuts apply
    await page.keyboard.press('ArrowLeft')
    const afterLeft = await page.locator('#play-cursor-label').textContent()
    assert.notEqual(afterLeft, beforeCursor, `${name}: ArrowLeft did not move cursor`)

    // 5. Hostile link shows error and runs nothing.
    await page.goto(`${baseUrl}/play/?seed=<script>alert(1)</script>&chaos=bad`, { waitUntil: 'networkidle' })
    const statusState = await page.locator('#play-status').getAttribute('data-state')
    assert.equal(statusState, 'error', `${name}: hostile link did not set error state`)
    assert.equal(await page.locator('#play-verdict').textContent(), 'Pending', `${name}: hostile link must not run simulation`)

    // 6. Emulate prefers-reduced-motion: reduce cleanly.
    await page.emulateMedia({ reducedMotion: 'reduce' })
    await page.goto(`${baseUrl}/play/`, { waitUntil: 'networkidle' })
    await page.waitForFunction(
      () => document.getElementById('play-verdict')?.textContent !== 'Pending',
      { timeout: 15_000 },
    )

    assert.deepEqual(consoleErrors, [], `${name} console errors: ${consoleErrors.join('; ')}`)
    assert.deepEqual(pageErrors, [], `${name} page errors: ${pageErrors.join('; ')}`)
    assert.deepEqual(thirdPartyRequests, [], `${name} third-party requests: ${thirdPartyRequests.join('; ')}`)
    console.log(`ok: ${name} browser + accessibility tests passed`)
  } finally {
    await browser.close()
  }
}

async function main() {
  const { server, baseUrl } = await startStaticServer()
  try {
    await runBrowserSuite('chromium', chromium, baseUrl)
    await runBrowserSuite('firefox', firefox, baseUrl)
  } finally {
    server.close()
  }
}

main().catch((err) => {
  console.error(err)
  process.exit(1)
})
