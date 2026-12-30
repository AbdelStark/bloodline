#!/usr/bin/env node
// Compile-fail test harness for Blood 0.0.28 (RFC-0012#compile-fail-harness).
// Runs every `*.blood` case (excluding `*.ok.blood` twins) in a temporary
// capability-restricted package (`caps: []`) depending on `core/`, verifies
// the expected diagnostic code and definition name, and verifies that each
// paired `*.ok.blood` twin compiles cleanly.
// Zero external dependencies; Node.js 24 built-ins only.

import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

/**
 * Resolve the Blood 0.0.28 compiler binary.
 */
export function resolveBloodBin() {
  if (process.env.BLOOD_BIN && fs.existsSync(process.env.BLOOD_BIN)) {
    return process.env.BLOOD_BIN;
  }
  const pinned = path.join(os.homedir(), '.blood', 'toolchains', 'v0.0.28', 'blood');
  if (fs.existsSync(pinned)) {
    return pinned;
  }
  return 'blood';
}

/**
 * Parse `// expect: <code>` and `// at: <def>` directives from the top of a compile-fail case.
 */
export function parseDirectives(source, filePath = '<input>') {
  const lines = source.split(/\r?\n/);
  let expect = null;
  let at = null;

  for (const rawLine of lines) {
    const line = rawLine.trim();
    if (!line) continue;
    if (!line.startsWith('//')) break;

    const expMatch = line.match(/^\/\/\s*expect:\s*([A-Za-z0-9_]+)\s*$/);
    if (expMatch) {
      if (expect !== null) {
        throw new Error(`${filePath}: duplicate '// expect:' directive`);
      }
      expect = expMatch[1];
      continue;
    }

    const atMatch = line.match(/^\/\/\s*at:\s*([A-Za-z0-9_.]+)\s*$/);
    if (atMatch) {
      if (at !== null) {
        throw new Error(`${filePath}: duplicate '// at:' directive`);
      }
      at = atMatch[1];
      continue;
    }
  }

  if (!expect) {
    throw new Error(`${filePath}: missing '// expect: <code>' directive`);
  }
  if (!at) {
    throw new Error(`${filePath}: missing '// at: <def>' directive`);
  }
  return { expect, at };
}

/**
 * Single isolated matcher for Blood 0.0.28 JSON check diagnostics (RFC-0012#compile-fail-harness).
 * Requires: `ok === false`, exactly 1 refused definition, message contains `rejected <code>`
 * and the expected definition name `at`.
 */
export function matchDiagnostic(jsonResult, expectCode, expectAt) {
  if (!jsonResult || typeof jsonResult !== 'object') {
    return { ok: false, reason: 'invalid JSON output from blood check' };
  }
  if (jsonResult.ok !== false) {
    return { ok: false, reason: `expected refusal '${expectCode}' at '${expectAt}', but check succeeded (ok=true)` };
  }
  const diags = Array.isArray(jsonResult.diagnostics) ? jsonResult.diagnostics : [];
  if (diags.length !== 1) {
    return {
      ok: false,
      reason: `expected exactly 1 refused definition, got ${diags.length}: ${diags.join(' | ')}`,
    };
  }
  const msg = String(diags[0]);
  const expectedToken = `rejected ${expectCode}`;
  if (!msg.includes(expectedToken)) {
    return {
      ok: false,
      reason: `diagnostic missing '${expectedToken}': ${msg.split('\n')[0]}`,
    };
  }
  if (!msg.includes(expectAt)) {
    return {
      ok: false,
      reason: `diagnostic missing definition '${expectAt}': ${msg.split('\n')[0]}`,
    };
  }
  return { ok: true, reason: '' };
}

/**
 * Parse JSON stdout/stderr returned by `blood --json check --all-errors`.
 */
function runBloodJsonCheck(bloodBin, workspaceDir) {
  let raw = '';
  try {
    raw = execFileSync(bloodBin, ['--json', 'check', '--all-errors'], {
      cwd: workspaceDir,
      encoding: 'utf8',
      stdio: ['ignore', 'pipe', 'pipe'],
    });
  } catch (err) {
    raw = String(err.stdout || err.stderr || '');
    if (!raw.trim()) {
      throw new Error(`blood check failed with no JSON output: ${err.message}`);
    }
  }

  // Extract the last JSON object line in case any non-JSON notice precedes it.
  const lines = raw.trim().split(/\r?\n/).filter((l) => l.trim().startsWith('{'));
  if (lines.length === 0) {
    throw new Error(`blood check did not emit JSON: ${raw.slice(0, 200)}`);
  }
  return JSON.parse(lines[lines.length - 1]);
}

/**
 * Discover all compile-fail cases (`*.blood` excluding `*.ok.blood`) in `casesDir`.
 */
export function discoverCases(casesDir) {
  if (!fs.existsSync(casesDir)) {
    return [];
  }
  const entries = fs.readdirSync(casesDir, { withFileTypes: true });
  const cases = [];
  for (const e of entries) {
    if (!e.isFile()) continue;
    if (!e.name.endsWith('.blood') || e.name.endsWith('.ok.blood')) continue;
    const casePath = path.join(casesDir, e.name);
    const twinName = e.name.replace(/\.blood$/, '.ok.blood');
    const twinPath = path.join(casesDir, twinName);
    cases.push({ name: e.name, casePath, twinPath });
  }
  cases.sort((a, b) => a.name.localeCompare(b.name));
  return cases;
}

/**
 * Run all compile-fail cases and their `.ok.blood` twins against `coreDir`.
 */
export function runCompileFailSuite({
  casesDir,
  coreDir,
  bloodBin = resolveBloodBin(),
  caseRunner = runBloodJsonCheck,
}) {
  const cases = discoverCases(casesDir);
  if (cases.length === 0) {
    return {
      ok: false,
      checked: 0,
      failures: [{ caseName: '<none>', reason: `no compile-fail cases found in '${casesDir}'` }],
    };
  }

  const tmpRoot = fs.mkdtempSync(path.join(os.tmpdir(), 'bloodline-cf-'));
  const failures = [];

  try {
    fs.cpSync(coreDir, path.join(tmpRoot, 'core'), { recursive: true });
    const rootLock = path.join(path.dirname(coreDir), 'package.lock');
    if (fs.existsSync(rootLock)) {
      fs.copyFileSync(rootLock, path.join(tmpRoot, 'package.lock'));
    }
    const pkgDir = path.join(tmpRoot, 'cf_case');
    fs.mkdirSync(pkgDir, { recursive: true });

    fs.writeFileSync(
      path.join(tmpRoot, 'workspace.blood'),
      'Workspace {\n    members: ["core", "cf_case"]\n    toolchain: "0.0.28"\n}\n',
      'utf8',
    );
    fs.writeFileSync(
      path.join(pkgDir, 'package.blood'),
      'Package {\n    name: "cf_case"\n    caps: []\n    test_caps: []\n    deps: [Dep { name: "bloodline", caps: [] }]\n}\n',
      'utf8',
    );

    const libFile = path.join(pkgDir, 'lib.blood');

    for (const c of cases) {
      let directives;
      try {
        const src = fs.readFileSync(c.casePath, 'utf8');
        directives = parseDirectives(src, c.name);
        fs.writeFileSync(libFile, src, 'utf8');
      } catch (err) {
        failures.push({ caseName: c.name, reason: err.message });
        continue;
      }

      if (!fs.existsSync(c.twinPath)) {
        failures.push({
          caseName: c.name,
          reason: `missing passing twin '${path.basename(c.twinPath)}'`,
        });
        continue;
      }

      let failRes;
      try {
        failRes = caseRunner(bloodBin, tmpRoot);
      } catch (err) {
        failures.push({ caseName: c.name, reason: err.message });
        continue;
      }

      const match = matchDiagnostic(failRes, directives.expect, directives.at);
      if (!match.ok) {
        failures.push({ caseName: c.name, reason: match.reason });
        continue;
      }

      // Check passing twin compiles cleanly.
      const twinSrc = fs.readFileSync(c.twinPath, 'utf8');
      fs.writeFileSync(libFile, twinSrc, 'utf8');
      let twinRes;
      try {
        twinRes = caseRunner(bloodBin, tmpRoot);
      } catch (err) {
        failures.push({ caseName: path.basename(c.twinPath), reason: err.message });
        continue;
      }

      if (!twinRes || twinRes.ok !== true) {
        const diags = Array.isArray(twinRes?.diagnostics) ? twinRes.diagnostics : [];
        failures.push({
          caseName: path.basename(c.twinPath),
          reason: `passing twin was refused: ${diags[0]?.split('\n')[0] ?? 'ok !== true'}`,
        });
      }
    }
  } finally {
    fs.rmSync(tmpRoot, { recursive: true, force: true });
  }

  return {
    ok: failures.length === 0,
    checked: cases.length,
    failures,
  };
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const rootDir = process.argv[2] ? path.resolve(process.argv[2]) : process.cwd();
  const casesDir = path.join(rootDir, 'conformance', 'compile_fail');
  const coreDir = path.join(rootDir, 'core');

  const result = runCompileFailSuite({ casesDir, coreDir });
  if (!result.ok) {
    for (const f of result.failures) {
      console.error(`compile-fail failure [${f.caseName}]: ${f.reason}`);
    }
    process.exit(1);
  }
  console.log(`ok: compile-fail suite passed (${result.checked} case(s) + passing twins)`);
}
