import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';

import {
  runGates,
  stripBloodCommentsAndStrings,
  stripLeanCommentsAndStrings,
} from './gates.mjs';

const CLEAN_REPO = {
  'core/package.blood': 'Package {\n    name: "bloodline"\n    caps: []\n    test_caps: []\n}\n',
  'core/lib.blood': [
    'namespace bloodline',
    '// Comments may mention std.Unsafe, std.sys.Clock, f64, 3.14, @export, keys()',
    '/* Block comment with std.os.SyncMode and f32 */',
    'pub fn ok_fn() -> u64 {',
    '    let msg = "std.Unsafe std.sys.Fs f64 1.25 @c_fn"',
    '    let r = 0..10u64',
    '    1u64',
    '}',
    'priv fn helper() -> u64 { 0u64 }',
  ].join('\n'),
  'core/lib_tests.blood': [
    'namespace bloodline',
    'test "uses std.r#test cleanly" {',
    '    let _ = "std.r#test.TempDir"',
    '    assert 1u64 == 1u64',
    '}',
  ].join('\n'),
  'core/sim/sched.blood': [
    'namespace bloodline.sim',
    'pub struct Sched { keys: u64 }',
    'pub fn step(s: Sched) -> u64 { s.keys }',
  ].join('\n'),
  'examples/package.blood': 'Package {\n    name: "bloodline_examples"\n    caps: []\n    test_caps: []\n}\n',
  'examples/lib.blood': 'namespace bloodline_examples\nfn internal_ok() -> u64 { 0u64 }\n',
  'spec/Bloodline/Clean.lean': [
    '-- Comment mentioning sorry, admit, native_decide, axiom, unsafe, implemented_by, extern',
    '/- Nested /- sorry -/ comment -/',
    'def msg : String := "sorry native_decide axiom"',
    'theorem ok : 1 + 1 = 2 := rfl',
  ].join('\n'),
  '.github/workflows/ci.yml': [
    'name: CI',
    'on: [push, pull_request]',
    'permissions:',
    '  contents: read',
    'jobs:',
    '  test:',
    '    runs-on: ubuntu-24.04',
    '    steps:',
    '      - uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1',
  ].join('\n'),
};

function withTempRepo(overrides, fn) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'bloodline-gates-'));
  try {
    const files = { ...CLEAN_REPO, ...overrides };
    for (const [relPath, content] of Object.entries(files)) {
      if (content === null) continue;
      const full = path.join(dir, relPath);
      fs.mkdirSync(path.dirname(full), { recursive: true });
      fs.writeFileSync(full, content, 'utf8');
    }
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test('clean fixture passes all gates and ignores forbidden words in comments/strings', () => {
  const result = withTempRepo({}, (dir) => runGates(dir));
  assert.deepEqual(result.violations, []);
});

test('comment and string strippers preserve line count', () => {
  const blood = 'a\n/* b\nc */\n"d\\"\ne"\n// f\ng';
  assert.equal(stripBloodCommentsAndStrings(blood).split('\n').length, blood.split('\n').length);

  const lean = 'a\n/- b\n/- c -/\nd -/\n"e\nf"\n-- g\nh';
  assert.equal(stripLeanCommentsAndStrings(lean).split('\n').length, lean.split('\n').length);
});

test('G-UNSAFE catches std.Unsafe, extern service, @c_fn, @export, and manifest ffi', () => {
  const result = withTempRepo(
    {
      'core/bad.blood': [
        'namespace bloodline',
        'pub extern service Bad {}',
        '@c_fn pub fn a() {}',
        '@export pub fn b() { let _ = std.Unsafe }',
      ].join('\n'),
      'examples/package.blood': 'Package {\n    name: "bloodline_examples"\n    caps: []\n    ffi: Ffi { symbols: ["bl_*"] }\n}\n',
    },
    (dir) => runGates(dir),
  );
  const unsafeViolations = result.violations.filter((v) => v.gate === 'G-UNSAFE');
  assert.equal(unsafeViolations.length, 5);
});

test('G-AMBIENT catches std.sys, std.os, std.perf, std.tasks while allowing std.r#test', () => {
  const result = withTempRepo(
    {
      'examples/bad.blood': [
        'namespace bloodline_examples',
        'fn f() {',
        '    let _ = std.sys.Clock',
        '    let _ = std.os.SyncMode',
        '    let _ = std.perf.now()',
        '    let _ = std.tasks.spawn()',
        '}',
      ].join('\n'),
      'core/ok_tests.blood': 'namespace bloodline\ntest "ok" { let _ = std.r#test.TempDir }\n',
    },
    (dir) => runGates(dir),
  );
  const ambientViolations = result.violations.filter((v) => v.gate === 'G-AMBIENT');
  assert.equal(ambientViolations.length, 4);
});

test('G-FLOAT catches f32, f64, and decimal literals without flagging ranges', () => {
  const result = withTempRepo(
    {
      'core/bad.blood': [
        'namespace bloodline',
        'pub fn a(x: f32, y: f64) -> u64 {',
        '    let z = 3.14',
        '    let r = 0..10u64',
        '    0u64',
        '}',
      ].join('\n'),
    },
    (dir) => runGates(dir),
  );
  const floatViolations = result.violations.filter((v) => v.gate === 'G-FLOAT');
  assert.equal(floatViolations.length, 3);
});

test('G-CAPS catches non-empty caps, test_caps, reordered deps, and non-empty dep caps', () => {
  const result = withTempRepo(
    {
      'core/package.blood': 'Package {\n    name: "bloodline"\n    caps: [.Clock]\n    test_caps: [.Fs]\n}\n',
      'examples/package.blood': [
        'Package {',
        '    name: "bloodline_examples"',
        '    deps: [Dep { name: "bloodline", caps: [] }, Dep { name: "other", caps: [.Random] }]',
        '    caps: [.Clock]',
        '}',
      ].join('\n'),
    },
    (dir) => runGates(dir),
  );
  const capsViolations = result.violations.filter((v) => v.gate === 'G-CAPS');
  assert.equal(capsViolations.length, 4);

  const missingResult = withTempRepo(
    { 'examples/package.blood': 'Package {\n    name: "bloodline_examples"\n}\n' },
    (dir) => runGates(dir),
  );
  assert.equal(missingResult.violations.filter((v) => v.gate === 'G-CAPS').length, 1);
});

test('G-MAPITER catches map iteration calls in core/sim, core/check, and single-file modules', () => {
  const result = withTempRepo(
    {
      'core/sim/bad.blood': 'namespace bloodline.sim\npub fn f(m: Map) { m.for_each(); m.keys() }\n',
      'core/check/bad.blood': 'namespace bloodline.check\npub fn g(m: Map) { m.entries(); m.items_view() }\n',
      'core/sim.blood': 'namespace bloodline.sim\npub fn s(m: Map) { m.values() }\n',
      'core/check.blood': 'namespace bloodline.check\npub fn c(m: Map) { m.retain() }\n',
      'examples/ok.blood': 'namespace bloodline_examples\nfn h(m: Map) { m.keys() }\n',
    },
    (dir) => runGates(dir),
  );
  const mapViolations = result.violations.filter((v) => v.gate === 'G-MAPITER');
  assert.equal(mapViolations.length, 4);
});

test('G-VIS catches unannotated top-level items in core/ but allows pub, priv, and *_tests.blood', () => {
  const result = withTempRepo(
    {
      'core/vis.blood': [
        'namespace bloodline',
        'fn missing_vis() -> u64 { 0u64 }',
        '@derive(Copy) struct AlsoMissing { x: u64 }',
        'pub struct Good { x: u64 }',
        'priv fn AlsoGood() -> u64 {',
        '    fn nested_fn() -> u64 { 0u64 }',
        '    nested_fn()',
        '}',
      ].join('\n'),
      'core/vis_tests.blood': 'namespace bloodline\nfn helper_in_test() -> u64 { 0u64 }\n',
    },
    (dir) => runGates(dir),
  );
  const visViolations = result.violations.filter((v) => v.gate === 'G-VIS');
  assert.equal(visViolations.length, 2);
  assert.equal(visViolations[0].line, 2);
  assert.equal(visViolations[1].line, 3);
});

test('G-SPEC-TOKEN catches Lean forbidden tokens in spec/**/*.lean', () => {
  const result = withTempRepo(
    {
      'spec/Bloodline/Bad.lean': [
        'theorem t1 : True := by sorry',
        'theorem t2 : True := by admit',
        'theorem t3 : 1 = 1 := by native_decide',
        'axiom bad : False',
      ].join('\n'),
    },
    (dir) => runGates(dir),
  );
  const specViolations = result.violations.filter((v) => v.gate === 'G-SPEC-TOKEN');
  assert.equal(specViolations.length, 4);
});

test('G-WORKFLOW catches pull_request_target, unpinned actions, and missing read permissions', () => {
  const result = withTempRepo(
    {
      '.github/workflows/ci.yml': [
        'name: Bad',
        'on: [pull_request_target]',
        'jobs:',
        '  test:',
        '    runs-on: ubuntu-24.04',
        '    steps:',
        '      - uses: actions/checkout@v4',
      ].join('\n'),
    },
    (dir) => runGates(dir),
  );
  const wfViolations = result.violations.filter((v) => v.gate === 'G-WORKFLOW');
  assert.equal(wfViolations.length, 3);
});

test('real ci.yml deploy job gates on all 8 required jobs, scopes write permissions, and never runs on PRs', () => {
  const ciPath = path.resolve(path.dirname(new URL(import.meta.url).pathname), '..', '.github/workflows/ci.yml');
  const ci = fs.readFileSync(ciPath, 'utf8');

  const deployIdx = ci.indexOf('\n  deploy:\n');
  assert.ok(deployIdx > 0, 'ci.yml must define a deploy job');
  const beforeDeploy = ci.slice(0, deployIdx);
  const deployBlock = ci.slice(deployIdx);

  // Write permissions must be scoped strictly to deploy.
  assert.equal(/pages:\s*write/.test(beforeDeploy), false, 'pages: write must not appear outside deploy');
  assert.equal(/id-token:\s*write/.test(beforeDeploy), false, 'id-token: write must not appear outside deploy');
  assert.match(deployBlock, /pages:\s*write/);
  assert.match(deployBlock, /id-token:\s*write/);

  // deploy must only run on refs/heads/main (push or workflow_dispatch), never on pull_request or feature branches.
  const ifLine = deployBlock.match(/^\s+if:\s*(.+)$/m)?.[1] ?? '';
  assert.equal(
    ifLine,
    "(github.event_name == 'push' || github.event_name == 'workflow_dispatch') && github.ref == 'refs/heads/main'",
    `unexpected deploy if: ${ifLine}`,
  );
  assert.equal(ifLine.includes('pull_request'), false, 'deploy must never run on pull_request');

  // deploy.needs must contain all 8 required gate jobs.
  const needsMatch = deployBlock.match(/^\s+needs:\n((?:\s+-\s+\S+\n)+)/m);
  assert.ok(needsMatch, 'deploy must declare needs list');
  const needs = [...needsMatch[1].matchAll(/-\s+(\S+)/g)].map((m) => m[1]);
  for (const required of ['spec', 'build-test', 'gates', 'wasm', 'conformance', 'safety', 'site', 'docs']) {
    assert.ok(needs.includes(required), `deploy.needs is missing required gate job: ${required}`);
  }

  // Concurrency and SHA-pinned deploy action.
  assert.match(deployBlock, /group:\s*pages/);
  assert.match(deployBlock, /cancel-in-progress:\s*false/);
  assert.match(deployBlock, /actions\/deploy-pages@[0-9a-f]{40}/);

  // site job must run build, unit tests, and Chromium/Firefox browser tests before uploading site-dist.
  const siteIdx = ci.indexOf('\n  site:\n');
  const benchIdx = ci.indexOf('\n  bench:\n');
  assert.ok(siteIdx > 0 && benchIdx > siteIdx, 'ci.yml must define site job before bench');
  const siteBlock = ci.slice(siteIdx, benchIdx);
  const buildPos = siteBlock.indexOf('node site/build.mjs');
  const unitPos = siteBlock.indexOf("node --test 'site/*.test.mjs'");
  const browserPos = siteBlock.indexOf('node site/browser.spec.mjs');
  const uploadPos = siteBlock.indexOf('actions/upload-pages-artifact@');
  assert.ok(buildPos > 0 && unitPos > buildPos && browserPos > unitPos && uploadPos > browserPos, 'site job steps out of order');
  assert.match(siteBlock, /path:\s*site-dist/);
});

const BENCH_TIMEOUT_MINUTES = 90;

function benchJobTimeoutMinutes(ciText) {
  const benchIdx = ciText.indexOf('\n  bench:\n');
  assert.ok(benchIdx > 0, 'ci.yml must define a bench job');
  const afterBench = ciText.slice(benchIdx + 1);
  const nextJob = afterBench.search(/\n  [A-Za-z0-9_-]+:\n/);
  const benchBlock = nextJob === -1 ? afterBench : afterBench.slice(0, nextJob);
  const match = benchBlock.match(/^\s+timeout-minutes:\s*(\d+)\s*$/m);
  assert.ok(match, 'bench job must declare timeout-minutes');
  return Number(match[1]);
}

test('real ci.yml bench job timeout covers RFC-0015 native and wasm sample counts', () => {
  const ciPath = path.resolve(path.dirname(new URL(import.meta.url).pathname), '..', '.github/workflows/ci.yml');
  const ci = fs.readFileSync(ciPath, 'utf8');
  const timeout = benchJobTimeoutMinutes(ci);
  assert.ok(
    timeout >= BENCH_TIMEOUT_MINUTES,
    `bench timeout-minutes is ${timeout}, need at least ${BENCH_TIMEOUT_MINUTES}`,
  );
});

test('real release.yml publish job checks out before gh release create --generate-notes', () => {
  const releasePath = path.resolve(path.dirname(new URL(import.meta.url).pathname), '..', '.github/workflows/release.yml');
  const release = fs.readFileSync(releasePath, 'utf8');
  const publishIdx = release.indexOf('\n  publish:\n');
  assert.ok(publishIdx > 0, 'release.yml must define a publish job');
  const publishBlock = release.slice(publishIdx);
  const checkoutPos = publishBlock.search(/uses:\s*actions\/checkout@[0-9a-f]{40}/);
  const notesPos = publishBlock.indexOf('--generate-notes');
  assert.ok(notesPos > 0, 'publish job must pass --generate-notes');
  assert.ok(checkoutPos >= 0 && checkoutPos < notesPos, 'publish job must check out before --generate-notes');
  assert.match(publishBlock, /fetch-depth:\s*0/);
});

test('release publish checkout gate catches a publish job with no checkout', () => {
  const result = withTempRepo(
    {
      '.github/workflows/release.yml': [
        'name: Release',
        'on:',
        '  push:',
        '    tags:',
        "      - 'v*'",
        'permissions:',
        '  contents: read',
        'jobs:',
        '  publish:',
        '    runs-on: ubuntu-24.04',
        '    steps:',
        '      - name: Publish GitHub Release',
        '        run: gh release create "$TAG" --generate-notes',
      ].join('\n'),
    },
    (dir) => runGates(dir),
  );
  const wfViolations = result.violations.filter((v) =>
    v.reason.includes('publish job must check out the repository before'),
  );
  assert.equal(wfViolations.length, 1);
});

test('bench timeout check rejects the 30 minute cap that cancelled main CI', () => {
  const stale = [
    'jobs:',
    '  bench:',
    '    name: bench',
    '    timeout-minutes: 30',
    '    runs-on: ubuntu-24.04',
    '  deploy:',
    '    name: deploy',
    '',
  ].join('\n');
  assert.throws(
    () => {
      const timeout = benchJobTimeoutMinutes(stale);
      assert.ok(
        timeout >= BENCH_TIMEOUT_MINUTES,
        `bench timeout-minutes is ${timeout}, need at least ${BENCH_TIMEOUT_MINUTES}`,
      );
    },
    /bench timeout-minutes is 30/,
  );
});
