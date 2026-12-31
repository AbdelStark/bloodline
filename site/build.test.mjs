import test from 'node:test'
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { existsSync, mkdtempSync, readdirSync, readFileSync, rmSync, statSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { dirname, join, relative } from 'node:path'
import { fileURLToPath } from 'node:url'
import { buildSite, CSP_POLICY } from './build.mjs'
import { parseAuditTheorems, parseBenchDocument } from './charts.mjs'
import siteConfig from './site.mjs'

const root = join(dirname(fileURLToPath(import.meta.url)), '..')

function walkFiles(dir, base = dir) {
  const out = []
  for (const entry of readdirSync(dir).sort()) {
    const full = join(dir, entry)
    const st = statSync(full)
    if (st.isDirectory()) out.push(...walkFiles(full, base))
    else out.push(relative(base, full))
  }
  return out
}

function hashFile(path) {
  return createHash('sha256').update(readFileSync(path)).digest('hex')
}

test('two consecutive builds produce byte-identical site-dist outputs', () => {
  const dirA = mkdtempSync(join(tmpdir(), 'bloodline-site-a-'))
  const dirB = mkdtempSync(join(tmpdir(), 'bloodline-site-b-'))
  try {
    const resA = buildSite({ root, dist: dirA, quiet: true })
    const resB = buildSite({ root, dist: dirB, quiet: true })
    assert.equal(resA.pages, resB.pages)
    assert.ok(resA.pages > 10, `expected >10 HTML pages, got ${resA.pages}`)

    const filesA = walkFiles(dirA)
    const filesB = walkFiles(dirB)
    assert.deepEqual(filesA, filesB)

    for (const rel of filesA) {
      assert.equal(
        hashFile(join(dirA, rel)),
        hashFile(join(dirB, rel)),
        `non-deterministic output in ${rel}`,
      )
    }
  } finally {
    rmSync(dirA, { recursive: true, force: true })
    rmSync(dirB, { recursive: true, force: true })
  }
})

test('build fails when a required artifact is missing', () => {
  const dir = mkdtempSync(join(tmpdir(), 'bloodline-site-missing-'))
  try {
    const brokenSite = {
      ...siteConfig,
      copy: [...(siteConfig.copy ?? []), ['bench/does-not-exist.json', 'data/missing.json']],
    }
    assert.throws(
      () => buildSite({ root, dist: dir, site: brokenSite, quiet: true }),
      /bench\/does-not-exist\.json is missing/,
    )
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
})

test('every generated HTML page enforces strict CSP with zero inline code or third-party subresources', () => {
  const dir = mkdtempSync(join(tmpdir(), 'bloodline-site-csp-'))
  try {
    buildSite({ root, dist: dir, quiet: true })
    const htmlFiles = walkFiles(dir).filter((f) => f.endsWith('.html'))
    assert.ok(htmlFiles.length > 10, `expected >10 HTML files, got ${htmlFiles.length}`)

    const expectedMeta = `<meta http-equiv="Content-Security-Policy" content="${CSP_POLICY}">`
    for (const rel of htmlFiles) {
      const html = readFileSync(join(dir, rel), 'utf8')
      assert.ok(html.includes(expectedMeta), `${rel} is missing the strict CSP meta tag`)

      const stripped = html.replace(/<pre[\s\S]*?<\/pre>|<code[\s\S]*?<\/code>/g, '')
      assert.equal(
        /<style|\sstyle="|\son[a-z]+="|<script(?![^>]*\ssrc=)/.test(stripped),
        false,
        `${rel} contains inline script, inline style, or inline event handler`,
      )

      for (const [, tag, attrs] of html.matchAll(/<(link|script|img|iframe|audio|video|source)\b([^>]*)>/gi)) {
        const relAttr = attrs.match(/\srel="([^"]*)"/i)?.[1] ?? ''
        if (tag.toLowerCase() === 'link' && relAttr === 'canonical') continue
        for (const [, attr, raw] of attrs.matchAll(/\s(href|src)="([^"]*)"/gi)) {
          const url = raw.replaceAll('&amp;', '&')
          assert.equal(
            /^https?:/i.test(url) || url.startsWith('//'),
            false,
            `${rel} loads third-party subresource ${attr}="${url}"`,
          )
        }
      }
    }
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
})

test('required routes and live benchmark figures from bench/baseline.json are rendered', () => {
  const dir = mkdtempSync(join(tmpdir(), 'bloodline-site-routes-'))
  try {
    buildSite({ root, dist: dir, quiet: true })
    for (const rel of [
      'index.html',
      'play/index.html',
      'docs/index.html',
      'benchmarks/index.html',
      '404.html',
      'sitemap.xml',
      'data/build.json',
      'data/baseline.json',
      'play/engine/manifest.json',
    ]) {
      assert.ok(existsSync(join(dir, rel)), `missing expected output ${rel}`)
    }

    const manifest = JSON.parse(readFileSync(join(dir, 'play/engine/manifest.json'), 'utf8'))
    const buildMeta = JSON.parse(readFileSync(join(dir, 'data/build.json'), 'utf8'))
    assert.equal(manifest.schema, 'bloodline.engine-manifest/1')
    assert.equal(manifest.versions['1'].path, './v1/bloodline.wasm')
    assert.equal(manifest.versions['1'].sha256, buildMeta.modules['play/engine/v1/bloodline.wasm'].sha256)

    const baseline = JSON.parse(readFileSync(join(root, 'bench/baseline.json'), 'utf8'))
    const raft3Default = baseline.results.find(
      (r) => r.workload === 'raft3-default' && r.target === 'native' && r.metric === 'events_per_sec',
    )
    const formatted = Math.round(raft3Default.median).toLocaleString('en-US')

    const indexHtml = readFileSync(join(dir, 'index.html'), 'utf8')
    const benchHtml = readFileSync(join(dir, 'benchmarks/index.html'), 'utf8')
    assert.ok(indexHtml.includes(formatted), `index.html missing live benchmark figure ${formatted}`)
    assert.ok(benchHtml.includes(formatted), `benchmarks/index.html missing live benchmark figure ${formatted}`)
    assert.ok(indexHtml.includes('Do not use it in production clusters'), 'index.html missing non-production notice')

    // Charts have accessible SVG role="img" + aria-label and audited theorem list matches spec/Bloodline/Audit.lean.
    assert.ok(benchHtml.includes('<svg class="bench-chart"'), 'benchmarks/index.html missing SVG charts')
    assert.ok(benchHtml.includes('role="img" aria-label="Native versus WebAssembly throughput'), 'throughput chart missing accessible label')
    const theorems = parseAuditTheorems(readFileSync(join(root, 'spec/Bloodline/Audit.lean'), 'utf8'))
    assert.ok(benchHtml.includes(`<strong>${theorems.length} audited theorems</strong>`), 'benchmarks/index.html theorem count mismatch')
    for (const t of theorems) {
      assert.ok(benchHtml.includes(t.fullName), `benchmarks/index.html missing audited theorem ${t.fullName}`)
    }
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
})

test('benchmark parser and build reject documents with wrong schema version', () => {
  const baseline = JSON.parse(readFileSync(join(root, 'bench/baseline.json'), 'utf8'))
  assert.throws(
    () => parseBenchDocument({ ...baseline, schema: 'bloodline.bench/2' }),
    /unsupported benchmark schema/,
  )
  assert.throws(
    () => parseBenchDocument({ ...baseline, schema: undefined }),
    /unsupported benchmark schema/,
  )

  const dir = mkdtempSync(join(tmpdir(), 'bloodline-site-bad-schema-'))
  try {
    const badSchemaSite = {
      ...siteConfig,
      values: (read, fail) => siteConfig.values(
        (p) => (p === 'bench/baseline.json' ? JSON.stringify({ ...baseline, schema: 'bloodline.bench/99' }) : read(p)),
        fail,
      ),
    }
    assert.throws(
      () => buildSite({ root, dist: dir, site: badSchemaSite, quiet: true }),
      /unsupported benchmark schema/,
    )
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
})

const STALE_RELEASE_COPY = [
  'unreleased',
  'v0.1 in development',
  'There is no release',
  'Specified, not built',
  'Protocol author guide and v0.1.0 release',
]

function staleReleaseHits(text) {
  return STALE_RELEASE_COPY.filter((phrase) => text.includes(phrase))
}

test('built site names v0.1.0 and does not keep unreleased status copy', () => {
  const dir = mkdtempSync(join(tmpdir(), 'bloodline-site-release-copy-'))
  try {
    buildSite({ root, dist: dir, quiet: true })
    const indexHtml = readFileSync(join(dir, 'index.html'), 'utf8')
    const statusHtml = readFileSync(join(dir, 'docs/status.html'), 'utf8')
    const startHtml = readFileSync(join(dir, 'docs/start.html'), 'utf8')
    const playHtml = readFileSync(join(dir, 'play/index.html'), 'utf8')

    assert.deepEqual(staleReleaseHits(indexHtml), [])
    assert.deepEqual(staleReleaseHits(statusHtml), [])
    assert.deepEqual(staleReleaseHits(startHtml), [])
    assert.deepEqual(staleReleaseHits(playHtml), [])

    assert.ok(indexHtml.includes('bloodline 0.1.0'), 'index.html footer missing package version')
    assert.ok(indexHtml.includes('pre-alpha, v0.1.0'), 'index.html missing v0.1.0 status')
    assert.ok(indexHtml.includes('Interactive visualizer on'), 'index.html missing shipped visualizer')
    assert.ok(statusHtml.includes('v0.1.0 is released'), 'status page missing release statement')
    assert.ok(startHtml.includes('v0.1.0 is the current version'), 'start page missing current version')
    assert.ok(indexHtml.includes('Do not use it in production clusters'), 'index.html missing non-production notice')
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
})

test('stale release copy check detects planted unreleased strings', () => {
  const planted = 'Specimen bloodline, unreleased. Status: pre-alpha, v0.1 in development. There is no release yet.'
  assert.deepEqual(staleReleaseHits(planted), [
    'unreleased',
    'v0.1 in development',
    'There is no release',
  ])
})

const SITE_COPY_CHANGELOG =
  'The site status copy names v0.1.0. The landing page, footer, status page, and start page no longer describe the project as unreleased or list the visualizer, benchmark charts, and guides as future work.'

function changelogSection(text, heading) {
  const start = text.indexOf(`## [${heading}]`)
  if (start < 0) return ''
  const rest = text.slice(start)
  const next = rest.search(/\n## \[/)
  return next < 0 ? rest : rest.slice(0, next)
}

test('changelog records the v0.1.0 site-copy change under 0.1.0', () => {
  const text = readFileSync(join(root, 'CHANGELOG.md'), 'utf8')
  const unreleased = changelogSection(text, 'Unreleased')
  const released = changelogSection(text, '0.1.0')
  assert.equal(unreleased.includes(SITE_COPY_CHANGELOG), false)
  assert.equal(released.includes(SITE_COPY_CHANGELOG), true)
  assert.match(text, /^## \[0\.1\.0\] - 2026-12-31$/m)
})

test('changelog check detects a site-copy entry left under Unreleased', () => {
  const planted = [
    '## [Unreleased]',
    '',
    '### Changed',
    '',
    `- ${SITE_COPY_CHANGELOG}`,
    '',
    '## [0.1.0] - 2026-12-31',
    '',
  ].join('\n')
  assert.equal(changelogSection(planted, 'Unreleased').includes(SITE_COPY_CHANGELOG), true)
  assert.equal(changelogSection(planted, '0.1.0').includes(SITE_COPY_CHANGELOG), false)
})
