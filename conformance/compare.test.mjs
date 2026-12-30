import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import {
  compareRuns,
  diffLogs,
  fnv1a64Hex,
  formatDivergenceReport,
  formatMarkdownSummary,
  generateRandomRuns,
  parseCliArgs,
  validateConfigBytes,
  writeFailureArtifacts,
} from './compare.mjs';

function makeSyntheticLog(recordCount, seed = 42n) {
  const buf = Buffer.alloc(96 + recordCount * 32);
  buf.write('BLDL', 0, 'ascii');
  buf.writeUInt16LE(1, 4);
  buf.writeUInt16LE(0, 6);
  buf.writeBigUInt64LE(seed, 8);
  buf.writeUInt8(1, 16); // version = 1
  buf.writeUInt8(3, 17); // protocol = Echo

  for (let i = 0; i < recordCount; i++) {
    const off = 96 + i * 32;
    buf.writeBigUInt64LE(BigInt((i + 1) * 1000), off); // time_us
    buf.writeUInt8(i === recordCount - 1 ? 16 : 4, off + 8); // End or Send
    buf.writeUInt8(i % 3, off + 9); // node
    buf.writeUInt8((i + 1) % 3, off + 10); // peer
    buf.writeUInt8(0, off + 11); // tag
    buf.writeUInt32LE(100 + i, off + 12); // aux
    buf.writeBigUInt64LE(BigInt(i), off + 16); // a
    buf.writeBigUInt64LE(BigInt(i * 17), off + 24); // b
  }
  return buf;
}

test('diffLogs passes on identical logs', () => {
  const logA = makeSyntheticLog(12);
  const logB = Buffer.from(logA);
  const res = diffLogs(logA, logB);
  assert.equal(res.equal, true);
});

test('diffLogs reports exact 0-based event index, field name, and 5 preceding records on 1-byte flip', () => {
  const logA = makeSyntheticLog(12);
  const logB = Buffer.from(logA);

  // Flip 1 byte in record index 7, field `aux` (offset 12..15 within record).
  const targetEvent = 7;
  const byteOff = 96 + targetEvent * 32 + 13;
  logB[byteOff] ^= 0x01;

  const diff = diffLogs(logA, logB);
  assert.equal(diff.equal, false);
  assert.equal(diff.location, 'record');
  assert.equal(diff.eventIndex, targetEvent);
  assert.equal(diff.field, 'aux');
  assert.deepEqual(diff.differingFields, ['aux']);
  assert.equal(diff.preceding.length, 5);
  assert.deepEqual(
    diff.preceding.map((r) => r.index),
    [2, 3, 4, 5, 6],
  );
  assert.equal(diff.recA.index, 7);
  assert.equal(diff.recB.index, 7);
  assert.notEqual(diff.recA.aux, diff.recB.aux);

  const report = formatDivergenceReport('default echo 3 none 42', diff);
  assert.match(report, /event_index=7/);
  assert.match(report, /field: aux/);
  assert.match(report, /preceding 5 record\(s\)/);
  assert.match(report, /lean\s*:/);
  assert.match(report, /native\s*:/);
});

test('diffLogs reports exact field for header mutation and other record fields', () => {
  const logA = makeSyntheticLog(4);
  const logB = Buffer.from(logA);
  logB[10] ^= 0x80; // header seed byte
  const headerDiff = diffLogs(logA, logB);
  assert.equal(headerDiff.equal, false);
  assert.equal(headerDiff.location, 'header');
  assert.equal(headerDiff.field, 'seed');

  const logC = Buffer.from(logA);
  logC[96 + 2 * 32 + 24] ^= 0x04; // record 2, field b
  const recDiff = diffLogs(logA, logC);
  assert.equal(recDiff.equal, false);
  assert.equal(recDiff.eventIndex, 2);
  assert.equal(recDiff.field, 'b');
  assert.equal(recDiff.preceding.length, 2);
});

test('compareRuns treats a crashed engine as a hard failure, never a skip', async () => {
  const log = makeSyntheticLog(6);
  const runs = [{ profile: 'default', protocol: 'echo', nodes: 3, bug: 'none', seed: '1' }];

  const result = await compareRuns(runs, {
    engines: ['lean', 'native'],
    runEngineFn: async (eng) => {
      if (eng === 'native') {
        throw new Error('native engine crashed (exit 101): trap');
      }
      return log;
    },
  });

  assert.equal(result.total, 1);
  assert.equal(result.passed, 0);
  assert.equal(result.failures.length, 1);
  assert.equal(result.failures[0].kind, 'crash');
  assert.equal(result.failures[0].engine, 'native');
  assert.match(result.failures[0].message, /CRASH/);
});

test('compareRuns passes identical logs and catches golden hash mismatch', async () => {
  const log = makeSyntheticLog(6);
  const hash = fnv1a64Hex(log);
  const runs = [{ profile: 'default', protocol: 'echo', nodes: 3, bug: 'none', seed: '1' }];
  const key = 'default\techo\t3\tnone\t1';

  const okRes = await compareRuns(runs, {
    engines: ['lean', 'native'],
    goldenMap: new Map([[key, { traceHash: hash }]]),
    runEngineFn: async () => Buffer.from(log),
  });
  assert.equal(okRes.passed, 1);
  assert.equal(okRes.failures.length, 0);

  const badRes = await compareRuns(runs, {
    engines: ['lean', 'native'],
    goldenMap: new Map([[key, { traceHash: '0000000000000000' }]]),
    runEngineFn: async () => Buffer.from(log),
  });
  assert.equal(badRes.passed, 0);
  assert.equal(badRes.failures.length, 1);
  assert.equal(badRes.failures[0].kind, 'golden_mismatch');
});

test('compareRuns detects a modified wasm engine log and supports single-engine golden check', async () => {
  const log = makeSyntheticLog(10);
  const hash = fnv1a64Hex(log);
  const runs = [{ profile: 'default', protocol: 'echo', nodes: 3, bug: 'none', seed: '1' }];
  const key = 'default\techo\t3\tnone\t1';

  // 3-engine pass when lean, native, and wasm produce identical logs.
  const ok3 = await compareRuns(runs, {
    engines: ['lean', 'native', 'wasm'],
    goldenMap: new Map([[key, { traceHash: hash }]]),
    runEngineFn: async () => Buffer.from(log),
  });
  assert.equal(ok3.passed, 1);
  assert.equal(ok3.failures.length, 0);

  // Modified wasm engine (1-byte flip in record 6, field `a`) is reported as divergent.
  const modifiedWasm = Buffer.from(log);
  modifiedWasm[96 + 6 * 32 + 16] ^= 0x01;
  const badWasm = await compareRuns(runs, {
    engines: ['lean', 'native', 'wasm'],
    goldenMap: new Map([[key, { traceHash: hash }]]),
    runEngineFn: async (eng) => (eng === 'wasm' ? modifiedWasm : Buffer.from(log)),
  });
  assert.equal(badWasm.passed, 0);
  assert.equal(badWasm.failures.length, 1);
  assert.equal(badWasm.failures[0].kind, 'divergence');
  assert.equal(badWasm.failures[0].diff.eventIndex, 6);
  assert.equal(badWasm.failures[0].diff.field, 'a');
  assert.match(badWasm.failures[0].message, /wasm\s*:/);

  // Single-engine native golden check fails if key is missing from golden.tsv.
  const missingGolden = await compareRuns(runs, {
    engines: ['native'],
    goldenMap: new Map(),
    runEngineFn: async () => Buffer.from(log),
  });
  assert.equal(missingGolden.passed, 0);
  assert.equal(missingGolden.failures.length, 1);
  assert.equal(missingGolden.failures[0].kind, 'golden_missing');
});

test('generateRandomRuns is deterministic, validates all configs, and hits boundary ppm rates', () => {
  const runsA = generateRandomRuns(200, 12345n, { protocol: 'echo', maxEvents: 500 });
  const runsB = generateRandomRuns(200, 12345n, { protocol: 'echo', maxEvents: 500 });
  assert.deepEqual(runsA, runsB);

  let zeroCount = 0;
  let maxCount = 0;
  let midCount = 0;
  for (const r of runsA) {
    const buf = Buffer.from(r.configB64, 'base64url');
    validateConfigBytes(buf);
    const drop = buf.readUInt32LE(20);
    if (drop === 0) zeroCount++;
    else if (drop === 1_000_000) maxCount++;
    else midCount++;
  }
  assert.ok(zeroCount > 20, `expected boundary 0 ppm draws, got ${zeroCount}`);
  assert.ok(maxCount > 20, `expected boundary 1_000_000 ppm draws, got ${maxCount}`);
  assert.ok(midCount > 50, `expected uniform interior ppm draws, got ${midCount}`);

  // Also validates raft and vein generated configs.
  for (const proto of ['raft', 'vein']) {
    for (const r of generateRandomRuns(50, 99n, { protocol: proto })) {
      validateConfigBytes(Buffer.from(r.configB64, 'base64url'));
    }
  }
});

test('formatMarkdownSummary and writeFailureArtifacts capture reproducible divergence artifacts', async () => {
  const logA = makeSyntheticLog(10);
  const logB = Buffer.from(logA);
  logB[96 + 5 * 32 + 12] ^= 0x02; // record 5, field aux

  const runs = [{ profile: 'default', protocol: 'echo', nodes: 3, bug: 'none', seed: '7' }];
  const summary = await compareRuns(runs, {
    engines: ['lean', 'native'],
    runEngineFn: async (eng) => (eng === 'lean' ? logA : logB),
  });
  assert.equal(summary.failures.length, 1);

  const md = formatMarkdownSummary(summary, {
    engines: ['lean', 'native'],
    modeLabel: 'protocol=echo',
    elapsedMs: 42,
  });
  assert.match(md, /\*\*FAIL\*\*/);
  assert.match(md, /0 \/ 1/);
  assert.match(md, /event_index=5/);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'bloodline-fail-art-'));
  try {
    writeFailureArtifacts(tmpDir, summary.failures[0], ['lean', 'native']);
    const meta = JSON.parse(fs.readFileSync(path.join(tmpDir, 'input.json'), 'utf8'));
    assert.equal(meta.seed, '7');
    assert.ok(meta.config_b64url && meta.config_b64url.length === 107);
    assert.match(meta.reproduce, /bloodline replay --chaos /);

    const reportText = fs.readFileSync(path.join(tmpDir, 'report.txt'), 'utf8');
    assert.match(reportText, /event_index=5/);

    const savedLean = fs.readFileSync(path.join(tmpDir, 'lean.log'));
    const savedNative = fs.readFileSync(path.join(tmpDir, 'native.log'));
    const reproDiff = diffLogs(savedLean, savedNative);
    assert.equal(reproDiff.equal, false);
    assert.equal(reproDiff.eventIndex, 5);
    assert.equal(reproDiff.field, 'aux');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test('parseCliArgs validates engines, protocol, and flags', () => {
  const opts = parseCliArgs([
    '--engines',
    'lean,native,wasm',
    '--random',
    '500',
    '--seed',
    '1',
    '--protocol',
    'echo',
    '--jobs',
    '4',
    '--wasm-bin',
    '/tmp/bloodline.wasm',
  ]);
  assert.deepEqual(opts.engines, ['lean', 'native', 'wasm']);
  assert.equal(opts.random, 500);
  assert.equal(opts.seed, '1');
  assert.equal(opts.protocol, 'echo');
  assert.equal(opts.jobs, 4);
  assert.ok(opts.wasmBin.endsWith('bloodline.wasm'));

  assert.throws(() => parseCliArgs(['--engines', 'bogus']), /unsupported engine/);
  assert.throws(() => parseCliArgs(['--protocol', 'bogus']), /unsupported protocol/);
  assert.throws(() => parseCliArgs(['--random', '0']), /--random/);
  assert.throws(() => parseCliArgs(['--seed', 'abc']), /invalid --seed/);
  assert.throws(() => parseCliArgs(['--unknown']), /unknown argument/);
});
