#!/usr/bin/env node
// Release tag vs package manifest verifier (RFC-0016#release).
// Verifies that a release tag (vX.Y.Z, vX.Y.Z-mN, or vX.Y.Z-rcN) matches the
// version declared in `core/package.blood`, and classifies pre-releases.
// Zero external dependencies; Node.js 24 built-ins only.

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const SEMVER_CORE_RE = /^(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)$/;
const RELEASE_TAG_RE =
  /^v((?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*))(?:-(m[1-9][0-9]*|rc[1-9][0-9]*))?$/;

/**
 * Strip Blood line (`//`) and block (`/* ... *\/`) comments while keeping string literals intact.
 */
function stripComments(source) {
  let out = '';
  let i = 0;
  let inString = false;
  let escaped = false;

  while (i < source.length) {
    const ch = source[i];
    const next = source[i + 1];

    if (inString) {
      out += ch;
      if (escaped) {
        escaped = false;
      } else if (ch === '\\') {
        escaped = true;
      } else if (ch === '"') {
        inString = false;
      }
      i += 1;
      continue;
    }

    if (ch === '"') {
      inString = true;
      out += ch;
      i += 1;
      continue;
    }

    if (ch === '/' && next === '/') {
      while (i < source.length && source[i] !== '\n') i += 1;
      continue;
    }

    if (ch === '/' && next === '*') {
      i += 2;
      while (i < source.length && !(source[i] === '*' && source[i + 1] === '/')) {
        if (source[i] === '\n') out += '\n';
        i += 1;
      }
      i += 2;
      continue;
    }

    out += ch;
    i += 1;
  }

  return out;
}

/**
 * Extract the `version` field from a Blood `Package { ... }` manifest.
 */
export function parseManifestVersion(manifestText) {
  const stripped = stripComments(manifestText);
  const matches = [...stripped.matchAll(/\bversion\s*:\s*"([^"]*)"/g)];
  if (matches.length === 0) {
    throw new Error('manifest is missing a `version: "X.Y.Z"` field');
  }
  if (matches.length > 1) {
    throw new Error('manifest declares multiple `version` fields');
  }
  const version = matches[0][1];
  if (!SEMVER_CORE_RE.test(version)) {
    throw new Error(`manifest version '${version}' is not a valid X.Y.Z semantic version`);
  }
  return version;
}

/**
 * Parse a Git tag (or `refs/tags/<tag>`) per RFC-0016#release.
 */
export function parseReleaseTag(rawTag) {
  const tag = String(rawTag ?? '').trim().replace(/^refs\/tags\//, '');
  const match = tag.match(RELEASE_TAG_RE);
  if (!match) {
    throw new Error(
      `invalid release tag '${tag}' (expected vX.Y.Z, vX.Y.Z-mN, or vX.Y.Z-rcN)`,
    );
  }
  const [, version, prereleaseSuffix] = match;
  return {
    tag,
    version,
    prerelease: Boolean(prereleaseSuffix),
    prereleaseSuffix: prereleaseSuffix ?? null,
  };
}

/**
 * Verify that `rawTag` matches the `version` in `manifestText`.
 */
export function verifyReleaseTag(rawTag, manifestText) {
  const parsed = parseReleaseTag(rawTag);
  const manifestVersion = parseManifestVersion(manifestText);
  if (parsed.version !== manifestVersion) {
    throw new Error(
      `release tag '${parsed.tag}' (version ${parsed.version}) does not match manifest version '${manifestVersion}'`,
    );
  }
  return {
    ...parsed,
    manifestVersion,
  };
}

function parseCliArgs(argv) {
  const opts = {
    tag: '',
    manifestPath: path.resolve(process.cwd(), 'core/package.blood'),
    githubOutput: false,
  };

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === '--manifest') {
      opts.manifestPath = path.resolve(argv[++i] ?? '');
    } else if (arg === '--github-output') {
      opts.githubOutput = true;
    } else if (arg.startsWith('-')) {
      throw new Error(`unknown flag: '${arg}'`);
    } else if (!opts.tag) {
      opts.tag = arg;
    } else {
      throw new Error(`unexpected extra argument: '${arg}'`);
    }
  }

  if (!opts.tag) {
    throw new Error('usage: check-release-tag.mjs <tag> [--manifest FILE] [--github-output]');
  }
  return opts;
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  let opts;
  try {
    opts = parseCliArgs(process.argv.slice(2));
  } catch (err) {
    console.error(`error: ${err.message}`);
    process.exit(2);
  }

  try {
    const manifestText = fs.readFileSync(opts.manifestPath, 'utf8');
    const result = verifyReleaseTag(opts.tag, manifestText);

    if (opts.githubOutput && process.env.GITHUB_OUTPUT) {
      const lines = [
        `tag=${result.tag}`,
        `version=${result.version}`,
        `prerelease=${result.prerelease}`,
      ].join('\n');
      fs.appendFileSync(process.env.GITHUB_OUTPUT, `${lines}\n`, 'utf8');
    }

    const kind = result.prerelease ? 'pre-release' : 'release';
    console.log(
      `ok: tag '${result.tag}' matches ${path.relative(process.cwd(), opts.manifestPath)} version '${result.manifestVersion}' (${kind})`,
    );
  } catch (err) {
    console.error(`error: ${err.message}`);
    process.exit(1);
  }
}
