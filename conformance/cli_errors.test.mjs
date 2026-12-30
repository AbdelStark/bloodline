// End-to-end CLI error taxonomy tests (docs/spec/04-error-model.md, RFC-0013).
// Builds `bloodline_cli.main` once and verifies every taxonomy row that reaches
// the CLI: exit codes (0, 2, 3, 10, 11, 12 - never 1 or 101), stdout vs stderr
// channel separation, ERR-3 field/bounds and path/cause messages, and ERR-6
// budget-limited output and atomic write cleanup.

import assert from 'node:assert/strict';
import { execFile, execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { promisify } from 'node:util';
import { resolveBloodBin } from './compile_fail.mjs';

const execFileAsync = promisify(execFile);
const REPO_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

let cliDir = '';
let cliBin = '';

async function runCli(args) {
  try {
    const { stdout, stderr } = await execFileAsync(cliBin, args, {
      env: { ...process.env, NO_COLOR: '1' },
      maxBuffer: 16 * 1024 * 1024,
    });
    return { code: 0, stdout, stderr };
  } catch (err) {
    return {
      code: typeof err.code === 'number' ? err.code : 1,
      stdout: err.stdout || '',
      stderr: err.stderr || '',
    };
  }
}

test.before(() => {
  cliDir = fs.mkdtempSync(path.join(os.tmpdir(), 'bloodline-cli-err-'));
  cliBin = path.join(cliDir, 'bloodline');
  const bloodBin = resolveBloodBin();
  execFileSync(bloodBin, ['build', 'bloodline_cli.main', '-o', cliBin], {
    cwd: REPO_ROOT,
    stdio: 'pipe',
  });
});

test.after(() => {
  if (cliDir) fs.rmSync(cliDir, { recursive: true, force: true });
});

test('04-error-model: clean run exits 0 with result on stdout and no error on stderr', async () => {
  const res = await runCli([
    'run', '--protocol', 'echo', '--profile', 'calm', '--set', 'max_events=20', '--seeds', '1:2', '--json',
  ]);
  assert.equal(res.code, 0);
  assert.ok(res.stdout.includes('"schema":"bloodline.run/1"'));
  assert.ok(!res.stderr.includes('error:'));
});

test('04-error-model: safety violation exits 10 on stdout with no error on stderr', async () => {
  const res = await runCli([
    'replay', '--protocol', 'raft', '--profile', 'storm', '--set', 'max_events=5000',
    '--bug', 'ack-before-fsync', '--seed', '5', '--json',
  ]);
  assert.equal(res.code, 10);
  assert.ok(res.stdout.includes('"CommittedEntryLost"'));
  assert.ok(!res.stderr.includes('error:'));
});

test('04-error-model ERR-3: invalid args and out-of-range config exit 2 with field, value, bounds on stderr and empty stdout', async () => {
  const badFlag = await runCli(['run', '--not-a-real-flag']);
  assert.equal(badFlag.code, 2);
  assert.equal(badFlag.stdout, '');
  assert.ok(badFlag.stderr.startsWith('error:'));

  const badDrift = await runCli(['run', '--protocol', 'raft', '--set', 'clock_drift_ppm=999999']);
  assert.equal(badDrift.code, 2);
  assert.equal(badDrift.stdout, '');
  assert.ok(badDrift.stderr.includes('clock_drift_ppm'));
  assert.ok(badDrift.stderr.includes('999999'));
  assert.ok(badDrift.stderr.includes('100000'));

  const badNodes = await runCli(['run', '--protocol', 'raft', '--nodes', '4']);
  assert.equal(badNodes.code, 2);
  assert.equal(badNodes.stdout, '');
  assert.ok(badNodes.stderr.includes('nodes'));
  assert.ok(badNodes.stderr.includes('4'));

  const badChaos = await runCli(['replay', '--chaos', 'not-valid-base64!!!', '--seed', '1']);
  assert.equal(badChaos.code, 2);
  assert.equal(badChaos.stdout, '');
  assert.ok(badChaos.stderr.startsWith('error:'));
});

test('04-error-model ERR-3: invalid plan file (numeric seed / malformed JSON) exits 2 with empty stdout', async () => {
  const numericSeedPlan = path.join(cliDir, 'numeric-seed.plan.json');
  fs.writeFileSync(
    numericSeedPlan,
    JSON.stringify({
      schema: 'bloodline.plan/1',
      seed: 5,
      config: 'AA',
      faults: ['1'],
      violation: { kind: 4, name: 'CommittedEntryLost', event_index: 10 },
      minimal: true,
      runs: 1,
      trace_hash: '0000000000000000',
    })
  );
  const res = await runCli(['replay', '--plan', numericSeedPlan]);
  assert.equal(res.code, 2);
  assert.equal(res.stdout, '');
  assert.ok(res.stderr.startsWith('error:'));
});

test('04-error-model: shrink on a passing seed exits 12 (NoViolation) with empty stdout', async () => {
  const res = await runCli([
    'shrink', '--protocol', 'echo', '--profile', 'calm', '--set', 'max_events=20', '--seed', '1',
  ]);
  assert.equal(res.code, 12);
  assert.equal(res.stdout, '');
  assert.ok(res.stderr.startsWith('error:'));
});

test('04-error-model: plan trace_hash mismatch exits 11 (Nondeterminism) with empty stdout', async () => {
  const planPath = path.join(cliDir, 'valid.plan.json');
  const shrunk = await runCli([
    'shrink', '--protocol', 'raft', '--profile', 'storm', '--set', 'max_events=5000',
    '--bug', 'ack-before-fsync', '--seed', '5', '--max-runs', '1', '--out', planPath, '--json',
  ]);
  assert.equal(shrunk.code, 10);

  const plan = JSON.parse(fs.readFileSync(planPath, 'utf8'));
  plan.trace_hash = '0000000000000000';
  const tamperedPath = path.join(cliDir, 'tampered.plan.json');
  fs.writeFileSync(tamperedPath, JSON.stringify(plan));

  const res = await runCli(['replay', '--plan', tamperedPath]);
  assert.equal(res.code, 11);
  assert.equal(res.stdout, '');
  assert.ok(res.stderr.startsWith('error:'));
});

test('04-error-model ERR-3 & ERR-6: host I/O error exits 3 naming path and cause and leaves no partial file', async () => {
  const missingPlan = path.join(cliDir, 'does-not-exist.plan.json');
  const readRes = await runCli(['replay', '--plan', missingPlan]);
  assert.equal(readRes.code, 3);
  assert.equal(readRes.stdout, '');
  assert.ok(readRes.stderr.includes(missingPlan));

  const badOut = path.join(cliDir, 'missing-subdir', 'out.log');
  const writeRes = await runCli([
    'replay', '--protocol', 'echo', '--profile', 'calm', '--set', 'max_events=10',
    '--seed', '1', '--log', badOut,
  ]);
  assert.equal(writeRes.code, 3);
  assert.equal(writeRes.stdout, '');
  assert.ok(writeRes.stderr.includes(badOut));
  assert.equal(fs.existsSync(badOut), false);
});

test('04-error-model ERR-6: budget-limited shrink reports budget-limited in text and minimal=false in JSON', async () => {
  const planPath = path.join(cliDir, 'budget1.plan.json');
  const textRes = await runCli([
    'shrink', '--protocol', 'raft', '--profile', 'storm', '--set', 'max_events=5000',
    '--bug', 'ack-before-fsync', '--seed', '5', '--max-runs', '1', '--out', planPath,
  ]);
  assert.equal(textRes.code, 10);
  assert.ok(textRes.stdout.includes('budget-limited'));
  assert.ok(!textRes.stderr.includes('error:'));

  const plan = JSON.parse(fs.readFileSync(planPath, 'utf8'));
  assert.equal(plan.minimal, false);

  const jsonRes = await runCli([
    'shrink', '--protocol', 'raft', '--profile', 'storm', '--set', 'max_events=5000',
    '--bug', 'ack-before-fsync', '--seed', '5', '--max-runs', '1', '--json',
  ]);
  assert.equal(jsonRes.code, 10);
  const parsed = JSON.parse(jsonRes.stdout.trim());
  assert.equal(parsed.minimal, false);
});
