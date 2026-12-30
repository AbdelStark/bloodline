// OBS-LOG-1: verify that binary event logs are byte-identical across differing
// host environment variables (TZ, HOSTNAME, LANG), working directories, and wall-clock time.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { resolveBloodBin } from './compile_fail.mjs';

test('OBS-LOG-1: binary log is byte-identical across differing TZ, HOSTNAME, LANG, and cwd', () => {
  const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'bloodline-obs-log-1-'));
  try {
    const binPath = path.join(tmpDir, 'bloodline');
    const bloodBin = resolveBloodBin();
    execFileSync(bloodBin, ['build', 'bloodline_cli.main', '-o', binPath], {
      cwd: repoRoot,
      stdio: 'pipe',
    });

    const dirA = path.join(tmpDir, 'dir-alpha');
    const dirB = path.join(tmpDir, 'dir-beta');
    fs.mkdirSync(dirA);
    fs.mkdirSync(dirB);
    const logA = path.join(dirA, 'run.log');
    const logB = path.join(dirB, 'run.log');

    const argsA = ['replay', '--protocol', 'echo', '--profile', 'storm', '--set', 'max_events=500', '--seed', '7', '--log', logA];
    const argsB = ['replay', '--protocol', 'echo', '--profile', 'storm', '--set', 'max_events=500', '--seed', '7', '--log', logB];

    execFileSync(binPath, argsA, {
      cwd: dirA,
      env: { ...process.env, TZ: 'UTC', HOSTNAME: 'alpha-host', LANG: 'C' },
      stdio: 'pipe',
    });
    execFileSync(binPath, argsB, {
      cwd: dirB,
      env: { ...process.env, TZ: 'America/Los_Angeles', HOSTNAME: 'beta-host', LANG: 'en_US.UTF-8' },
      stdio: 'pipe',
    });

    const bytesA = fs.readFileSync(logA);
    const bytesB = fs.readFileSync(logB);
    assert.ok(bytesA.length > 96, 'expected non-empty event log');
    assert.ok(bytesA.equals(bytesB), 'event logs must be byte-identical across differing host environments');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
