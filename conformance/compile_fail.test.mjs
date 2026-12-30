import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';

import {
  matchDiagnostic,
  parseDirectives,
  runCompileFailSuite,
} from './compile_fail.mjs';

test('parseDirectives parses expect and at directives and rejects missing ones', () => {
  const src = [
    '// expect: linear_not_consumed',
    '// at: cf.drops_batch',
    'namespace cf',
  ].join('\n');
  assert.deepEqual(parseDirectives(src), {
    expect: 'linear_not_consumed',
    at: 'cf.drops_batch',
  });

  assert.throws(() => parseDirectives('// at: cf.foo\nnamespace cf\n'), /missing '\/\/ expect:/);
  assert.throws(() => parseDirectives('// expect: use_after_move\nnamespace cf\n'), /missing '\/\/ at:/);
});

test('matchDiagnostic requires ok=false, exactly one refused def, code, and def name', () => {
  const okDiag = {
    ok: false,
    diagnostics: [
      '[access] rejected linear_not_consumed: linear value `b` must be consumed (cf_case:cf.drops_batch)',
    ],
  };
  assert.equal(matchDiagnostic(okDiag, 'linear_not_consumed', 'cf.drops_batch').ok, true);

  // Fails when case compiles (ok=true)
  assert.equal(matchDiagnostic({ ok: true, diagnostics: [] }, 'linear_not_consumed', 'cf.drops_batch').ok, false);

  // Fails when diagnostic code differs
  assert.equal(matchDiagnostic(okDiag, 'use_after_move', 'cf.drops_batch').ok, false);

  // Fails when definition name differs
  assert.equal(matchDiagnostic(okDiag, 'linear_not_consumed', 'cf.other_fn').ok, false);

  // Fails when more than one definition is refused
  assert.equal(
    matchDiagnostic(
      { ok: false, diagnostics: [okDiag.diagnostics[0], okDiag.diagnostics[0]] },
      'linear_not_consumed',
      'cf.drops_batch',
    ).ok,
    false,
  );
});

function withSyntheticSuite(caseSrc, twinSrc, runner) {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'cf-test-'));
  try {
    const coreDir = path.join(tmp, 'core');
    const casesDir = path.join(tmp, 'cases');
    fs.mkdirSync(coreDir, { recursive: true });
    fs.mkdirSync(casesDir, { recursive: true });
    fs.writeFileSync(path.join(coreDir, 'package.blood'), 'Package { name: "bloodline" caps: [] }\n');
    fs.writeFileSync(path.join(casesDir, 'sample.blood'), caseSrc);
    if (twinSrc !== null) {
      fs.writeFileSync(path.join(casesDir, 'sample.ok.blood'), twinSrc);
    }
    return runCompileFailSuite({ casesDir, coreDir, caseRunner: runner });
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

test('runCompileFailSuite fails when a case compiles, when code differs, and when twin fails', () => {
  const caseSrc = '// expect: linear_not_consumed\n// at: cf.bad\nnamespace cf\n';
  const twinSrc = 'namespace cf\n';

  // 1. Case compiles unexpectedly -> suite fails
  const rCompile = withSyntheticSuite(caseSrc, twinSrc, () => ({ ok: true, diagnostics: [] }));
  assert.equal(rCompile.ok, false);
  assert.match(rCompile.failures[0].reason, /but check succeeded/);

  // 2. Diagnostic code differs -> suite fails
  const rWrongCode = withSyntheticSuite(caseSrc, twinSrc, () => ({
    ok: false,
    diagnostics: ['[access] rejected use_after_move: ... (cf.bad)'],
  }));
  assert.equal(rWrongCode.ok, false);
  assert.match(rWrongCode.failures[0].reason, /rejected linear_not_consumed/);

  // 3. Case fails as expected, but passing twin is refused -> suite fails
  let call = 0;
  const rTwinFail = withSyntheticSuite(caseSrc, twinSrc, () => {
    call += 1;
    if (call === 1) {
      return { ok: false, diagnostics: ['[access] rejected linear_not_consumed: ... (cf.bad)'] };
    }
    return { ok: false, diagnostics: ['[check] rejected syntax_error: bad twin'] };
  });
  assert.equal(rTwinFail.ok, false);
  assert.match(rTwinFail.failures[0].reason, /passing twin was refused/);

  // 4. Both case and twin behave as expected -> suite passes
  let call2 = 0;
  const rOk = withSyntheticSuite(caseSrc, twinSrc, () => {
    call2 += 1;
    if (call2 === 1) {
      return { ok: false, diagnostics: ['[access] rejected linear_not_consumed: ... (cf.bad)'] };
    }
    return { ok: true, diagnostics: [] };
  });
  assert.equal(rOk.ok, true);
  assert.equal(rOk.checked, 1);
});
