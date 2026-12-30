import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import test from 'node:test';

import {
  parseManifestVersion,
  parseReleaseTag,
  verifyReleaseTag,
} from './check-release-tag.mjs';

const SAMPLE_MANIFEST = `
Package {
    name: "bloodline"
    // version: "9.9.9"
    version: "0.1.0"
    caps: []
    test_caps: []
}
`;

test('parseManifestVersion reads core/package.blood version and ignores comments', () => {
  assert.equal(parseManifestVersion(SAMPLE_MANIFEST), '0.1.0');

  const realManifest = fs.readFileSync(
    path.resolve(process.cwd(), 'core/package.blood'),
    'utf8',
  );
  assert.match(parseManifestVersion(realManifest), /^\d+\.\d+\.\d+$/);
});

test('parseManifestVersion rejects missing, duplicate, or non-semver versions', () => {
  assert.throws(() => parseManifestVersion('Package { name: "bloodline" }'), /missing/);
  assert.throws(
    () => parseManifestVersion('Package { version: "0.1.0" version: "0.1.0" }'),
    /multiple/,
  );
  assert.throws(
    () => parseManifestVersion('Package { version: "0.1" }'),
    /not a valid X\.Y\.Z/,
  );
});

test('parseReleaseTag accepts final releases, milestone pre-releases, and rc tags', () => {
  assert.deepEqual(parseReleaseTag('v0.1.0'), {
    tag: 'v0.1.0',
    version: '0.1.0',
    prerelease: false,
    prereleaseSuffix: null,
  });
  assert.deepEqual(parseReleaseTag('refs/tags/v0.1.0-m1'), {
    tag: 'v0.1.0-m1',
    version: '0.1.0',
    prerelease: true,
    prereleaseSuffix: 'm1',
  });
  assert.deepEqual(parseReleaseTag('v0.1.0-rc2'), {
    tag: 'v0.1.0-rc2',
    version: '0.1.0',
    prerelease: true,
    prereleaseSuffix: 'rc2',
  });
});

test('parseReleaseTag rejects malformed tags', () => {
  for (const bad of ['0.1.0', 'v0.1', 'v0.1.0-m0', 'v0.1.0-alpha', 'v0.1.0+build', '']) {
    assert.throws(() => parseReleaseTag(bad), /invalid release tag/, `expected '${bad}' to fail`);
  }
});

test('verifyReleaseTag succeeds on matching version and fails on mismatch', () => {
  const ok = verifyReleaseTag('v0.1.0-m1', SAMPLE_MANIFEST);
  assert.equal(ok.tag, 'v0.1.0-m1');
  assert.equal(ok.manifestVersion, '0.1.0');
  assert.equal(ok.prerelease, true);

  assert.throws(
    () => verifyReleaseTag('v0.2.0-m1', SAMPLE_MANIFEST),
    /does not match manifest version '0\.1\.0'/,
  );
  assert.throws(
    () => verifyReleaseTag('v0.1.1', SAMPLE_MANIFEST),
    /does not match manifest version '0\.1\.0'/,
  );
});
