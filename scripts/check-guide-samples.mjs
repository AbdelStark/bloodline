#!/usr/bin/env node
// Extracts fenced `blood check` code blocks from docs/guide/*.md and compiles them
// against core/ with `blood check` so guide samples never drift from Blood 0.0.28.
// Zero external dependencies; Node.js 24 built-ins only.

import { execFileSync } from 'node:child_process'
import { cpSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { resolveBloodBin } from '../conformance/compile_fail.mjs'

const root = join(dirname(fileURLToPath(import.meta.url)), '..')
const guideDir = join(root, 'docs/guide')

export function extractBloodSamples(dir = guideDir) {
  if (!existsSync(dir)) return []
  const samples = []
  for (const file of readdirSync(dir).filter((f) => f.endsWith('.md')).sort()) {
    const full = join(dir, file)
    const text = readFileSync(full, 'utf8')
    let idx = 0
    for (const match of text.matchAll(/```blood\s+check\r?\n([\s\S]*?)```/g)) {
      idx += 1
      samples.push({
        source: `docs/guide/${file}`,
        index: idx,
        code: match[1],
      })
    }
  }
  return samples
}

export function checkGuideSamples({ repoRoot = root } = {}) {
  const samples = extractBloodSamples(join(repoRoot, 'docs/guide'))
  if (samples.length === 0) {
    throw new Error('no ```blood check samples found in docs/guide/*.md')
  }

  const bloodBin = resolveBloodBin()
  const toolchainMatch = readFileSync(join(repoRoot, 'workspace.blood'), 'utf8').match(/toolchain:\s*"([^"]+)"/)
  const toolchain = toolchainMatch ? toolchainMatch[1] : '0.0.28'

  const workDir = mkdtempSync(join(tmpdir(), 'bloodline-guide-samples-'))
  try {
    cpSync(join(repoRoot, 'core'), join(workDir, 'core'), { recursive: true })
    if (existsSync(join(repoRoot, 'package.lock'))) {
      cpSync(join(repoRoot, 'package.lock'), join(workDir, 'package.lock'))
    }

    const members = ['"core"']
    for (let i = 0; i < samples.length; i++) {
      const sample = samples[i]
      const pkgDir = join(workDir, `sample_${i + 1}`)
      mkdirSync(pkgDir, { recursive: true })
      const nsMatch = sample.code.match(/^\s*namespace\s+([A-Za-z0-9_]+)/m)
      const pkgName = nsMatch ? nsMatch[1] : `guide_sample_${i + 1}`
      writeFileSync(
        join(pkgDir, 'package.blood'),
        `Package {\n    name: "${pkgName}"\n    caps: []\n    test_caps: []\n    deps: [\n        Dep { name: "bloodline", caps: [] }\n    ]\n}\n`,
      )
      writeFileSync(join(pkgDir, 'lib.blood'), sample.code)
      members.push(`"sample_${i + 1}"`)
    }

    writeFileSync(
      join(workDir, 'workspace.blood'),
      `Workspace {\n    toolchain: "${toolchain}"\n    members: [\n        ${members.join(',\n        ')},\n    ]\n}\n`,
    )

    execFileSync(bloodBin, ['check'], { cwd: workDir, stdio: 'inherit' })
    return samples
  } finally {
    rmSync(workDir, { recursive: true, force: true })
  }
}

export function checkConfigFieldsDocumented({ repoRoot = root } = {}) {
  const configSrc = readFileSync(join(repoRoot, 'core/sim/config.blood'), 'utf8')
  const structMatch = configSrc.match(/pub\s+struct\s+Config\s*\{([\s\S]*?)\}/)
  if (!structMatch) {
    throw new Error('could not locate pub struct Config in core/sim/config.blood')
  }
  const fields = [...structMatch[1].matchAll(/^\s*([a-z][a-z0-9_]*)\s*:/gm)].map((m) => m[1])
  if (fields.length !== 23) {
    throw new Error(`expected 23 Config fields in core/sim/config.blood, found ${fields.length}`)
  }

  const guidePath = join(repoRoot, 'docs/guide/faults-and-profiles.md')
  const guideText = readFileSync(guidePath, 'utf8')
  const missing = fields.filter((f) => !guideText.includes(`\`${f}\``))
  if (missing.length > 0) {
    throw new Error(`docs/guide/faults-and-profiles.md is missing Config field(s): ${missing.join(', ')}`)
  }
  return fields
}

const isMain = process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]
if (isMain) {
  try {
    const samples = checkGuideSamples()
    const fields = checkConfigFieldsDocumented()
    console.log(`ok: ${samples.length} guide Blood sample(s) compiled cleanly; all ${fields.length} Config fields documented`)
  } catch (err) {
    console.error(`FAIL: ${err.message}`)
    process.exit(1)
  }
}
