#!/usr/bin/env node
// Lean 4 axiom audit verifier (RFC-0011#discipline).
// Runs `lake env lean Bloodline/Audit.lean` in `spec/` and rejects any axiom
// outside {propext, Classical.choice, Quot.sound} (including `sorryAx`).
// Zero external dependencies; Node.js 24 built-ins only.

import { execFileSync } from 'node:child_process';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

export const ALLOWED_AXIOMS = new Set([
  'propext',
  'Classical.choice',
  'Quot.sound',
]);

/**
 * Parse `#print axioms` output produced by `lean`.
 */
export function parseAuditOutput(stdout) {
  const lines = stdout.split(/\r?\n/);
  const checked = [];
  const violations = [];

  for (const rawLine of lines) {
    const line = rawLine.trim();
    if (!line) continue;

    const noneMatch = line.match(/^'([^']+)'\s+does not depend on any axioms$/);
    if (noneMatch) {
      checked.push({ theorem: noneMatch[1], axioms: [] });
      continue;
    }

    const depMatch = line.match(/^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]$/);
    if (depMatch) {
      const theorem = depMatch[1];
      const axioms = depMatch[2]
        .split(',')
        .map((s) => s.trim())
        .filter((s) => s.length > 0);
      checked.push({ theorem, axioms });

      const disallowed = axioms.filter((ax) => !ALLOWED_AXIOMS.has(ax));
      if (disallowed.length > 0) {
        violations.push({
          theorem,
          disallowed,
          reason: `theorem '${theorem}' depends on disallowed axiom(s): ${disallowed.join(', ')}`,
        });
      }
    }
  }

  if (checked.length === 0) {
    violations.push({
      theorem: '<none>',
      disallowed: [],
      reason: 'no `#print axioms` entries found in Bloodline/Audit.lean output',
    });
  }

  return {
    ok: violations.length === 0,
    checked,
    violations,
  };
}

/**
 * Run `lake env lean Bloodline/Audit.lean` in specDir and audit its output.
 */
export function runLeanAudit(specDir) {
  const stdout = execFileSync('lake', ['env', 'lean', 'Bloodline/Audit.lean'], {
    cwd: specDir,
    encoding: 'utf8',
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  return parseAuditOutput(stdout);
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const specDir = process.argv[2]
    ? path.resolve(process.argv[2])
    : path.resolve(process.cwd(), 'spec');

  let result;
  try {
    result = runLeanAudit(specDir);
  } catch (err) {
    const stderr = err.stderr ? String(err.stderr).trim() : err.message;
    console.error(`lean axiom audit failed to execute: ${stderr}`);
    process.exit(1);
  }

  if (!result.ok) {
    for (const v of result.violations) {
      console.error(`axiom audit violation: ${v.reason}`);
    }
    process.exit(1);
  }

  console.log(`ok: axiom audit passed (${result.checked.length} theorem(s) checked, standard axioms only)`);
}
