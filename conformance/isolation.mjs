#!/usr/bin/env node
// Change isolation check (RFC-0012):
// Prevents a single pull request from modifying both oracle paths and
// implementation paths unless it carries the `spec-change` label.
// Zero external dependencies; Node.js 24 built-ins only.

import { execFileSync } from 'node:child_process';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

function normalizeRepoPath(p) {
  return p.replace(/\\/g, '/').replace(/^\.\//, '');
}

/**
 * Oracle paths per RFC-0012#change-isolation:
 * spec/**, conformance/golden.tsv, conformance/seeds.tsv,
 * conformance/fixtures/**, docs/rfcs/**
 */
export function isOraclePath(filePath) {
  const p = normalizeRepoPath(filePath);
  return (
    p.startsWith('spec/') ||
    p === 'conformance/golden.tsv' ||
    p === 'conformance/seeds.tsv' ||
    p.startsWith('conformance/fixtures/') ||
    p.startsWith('docs/rfcs/')
  );
}

/**
 * Implementation paths per RFC-0012#change-isolation:
 * core/**, examples/**, wasm/**
 */
export function isImplementationPath(filePath) {
  const p = normalizeRepoPath(filePath);
  return (
    p.startsWith('core/') ||
    p.startsWith('examples/') ||
    p.startsWith('wasm/')
  );
}

/**
 * Evaluate RFC-0012 change isolation on a list of changed paths and PR labels.
 */
export function checkIsolation(changedPaths, labels = []) {
  const oracleSet = new Set();
  const implSet = new Set();

  for (const raw of changedPaths) {
    const p = normalizeRepoPath(raw.trim());
    if (!p) continue;
    if (isOraclePath(p)) oracleSet.add(p);
    if (isImplementationPath(p)) implSet.add(p);
  }

  const oracle = [...oracleSet].sort();
  const implementation = [...implSet].sort();
  const hasSpecChangeLabel = labels.includes('spec-change');
  const ok = oracle.length === 0 || implementation.length === 0 || hasSpecChangeLabel;

  return { ok, oracle, implementation, hasSpecChangeLabel };
}

/**
 * Format a clear failure message listing changed paths on each side.
 */
export function formatIsolationFailure(result) {
  const lines = [
    'change isolation failed: pull request modifies both oracle and implementation paths without the `spec-change` label.',
    '',
    'Oracle paths:',
    ...result.oracle.map((p) => `  - ${p}`),
    '',
    'Implementation paths:',
    ...result.implementation.map((p) => `  - ${p}`),
    '',
    'Split the change into separate pull requests, or have a maintainer apply the `spec-change` label and state which RFC sentence changed.',
  ];
  return lines.join('\n');
}

function getChangedPathsFromGit(baseSha, headSha) {
  const out = execFileSync(
    'git',
    ['diff', '--name-only', '--no-renames', `${baseSha}...${headSha}`],
    { encoding: 'utf8' },
  );
  return out.split(/\r?\n/).filter((line) => line.trim().length > 0);
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const baseSha = process.env.BASE_SHA ?? '';
  const headSha = process.env.HEAD_SHA ?? 'HEAD';
  const rawLabels = process.env.PR_LABELS ?? '[]';

  if (!baseSha) {
    console.error('isolation check requires BASE_SHA environment variable');
    process.exit(2);
  }

  let labels;
  try {
    labels = JSON.parse(rawLabels);
    if (!Array.isArray(labels)) throw new Error('PR_LABELS must be a JSON array');
  } catch (err) {
    console.error(`invalid PR_LABELS: ${err.message}`);
    process.exit(2);
  }

  const changedPaths = getChangedPathsFromGit(baseSha, headSha);
  const result = checkIsolation(changedPaths, labels);

  if (!result.ok) {
    console.error(formatIsolationFailure(result));
    process.exit(1);
  }

  const note = result.hasSpecChangeLabel ? ' (spec-change label present)' : '';
  console.log(
    `ok: change isolation passed (${result.oracle.length} oracle, ${result.implementation.length} implementation path(s))${note}`,
  );
}
