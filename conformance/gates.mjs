#!/usr/bin/env node
// Source gates (RFC-0012), Lean forbidden-token check (RFC-0011),
// and GitHub Actions workflow linter (RFC-0016).
// Zero external dependencies; Node.js 24 built-ins only.

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

/**
 * Strip Blood comments (// and nested /* *\/) and string/char literals
 * while preserving line count so line numbers remain exact.
 */
export function stripBloodCommentsAndStrings(src) {
  let out = '';
  let i = 0;
  const n = src.length;

  while (i < n) {
    const ch = src[i];
    const next = i + 1 < n ? src[i + 1] : '';

    // Line comment
    if (ch === '/' && next === '/') {
      out += '  ';
      i += 2;
      while (i < n && src[i] !== '\n') {
        out += ' ';
        i++;
      }
      continue;
    }

    // Block comment (supports nesting)
    if (ch === '/' && next === '*') {
      let depth = 1;
      out += '  ';
      i += 2;
      while (i < n && depth > 0) {
        if (src[i] === '/' && i + 1 < n && src[i + 1] === '*') {
          depth++;
          out += '  ';
          i += 2;
        } else if (src[i] === '*' && i + 1 < n && src[i + 1] === '/') {
          depth--;
          out += '  ';
          i += 2;
        } else {
          out += src[i] === '\n' ? '\n' : ' ';
          i++;
        }
      }
      continue;
    }

    // Double-quoted string literal
    if (ch === '"') {
      out += ' ';
      i++;
      while (i < n) {
        if (src[i] === '\\' && i + 1 < n) {
          out += src[i + 1] === '\n' ? ' \n' : '  ';
          i += 2;
          continue;
        }
        if (src[i] === '"') {
          out += ' ';
          i++;
          break;
        }
        out += src[i] === '\n' ? '\n' : ' ';
        i++;
      }
      continue;
    }

    // Single-quoted char literal ('a', '\n', '\x41', '\u{...}')
    if (ch === "'") {
      let j = i + 1;
      if (j < n && src[j] === '\\') {
        j += 2;
        while (j < n && src[j] !== "'" && src[j] !== '\n' && j - i <= 12) j++;
      } else if (j < n && src[j] !== "'" && src[j] !== '\n') {
        j++;
      }
      if (j < n && src[j] === "'") {
        out += ' '.repeat(j - i + 1);
        i = j + 1;
        continue;
      }
    }

    out += ch;
    i++;
  }

  return out;
}

/**
 * Strip Lean 4 comments (-- and nested /- -/) and string literals
 * while preserving line numbers.
 */
export function stripLeanCommentsAndStrings(src) {
  let out = '';
  let i = 0;
  const n = src.length;

  while (i < n) {
    const ch = src[i];
    const next = i + 1 < n ? src[i + 1] : '';

    // Line comment
    if (ch === '-' && next === '-') {
      out += '  ';
      i += 2;
      while (i < n && src[i] !== '\n') {
        out += ' ';
        i++;
      }
      continue;
    }

    // Nested block comment
    if (ch === '/' && next === '-') {
      let depth = 1;
      out += '  ';
      i += 2;
      while (i < n && depth > 0) {
        if (src[i] === '/' && i + 1 < n && src[i + 1] === '-') {
          depth++;
          out += '  ';
          i += 2;
        } else if (src[i] === '-' && i + 1 < n && src[i + 1] === '/') {
          depth--;
          out += '  ';
          i += 2;
        } else {
          out += src[i] === '\n' ? '\n' : ' ';
          i++;
        }
      }
      continue;
    }

    // String literal
    if (ch === '"') {
      out += ' ';
      i++;
      while (i < n) {
        if (src[i] === '\\' && i + 1 < n) {
          out += src[i + 1] === '\n' ? ' \n' : '  ';
          i += 2;
          continue;
        }
        if (src[i] === '"') {
          out += ' ';
          i++;
          break;
        }
        out += src[i] === '\n' ? '\n' : ' ';
        i++;
      }
      continue;
    }

    out += ch;
    i++;
  }

  return out;
}

function walkFiles(dir, predicate) {
  const out = [];
  if (!fs.existsSync(dir) || !fs.statSync(dir).isDirectory()) return out;
  const visit = (cur) => {
    for (const entry of fs.readdirSync(cur, { withFileTypes: true })) {
      const full = path.join(cur, entry.name);
      if (entry.isDirectory()) {
        visit(full);
      } else if (entry.isFile() && predicate(entry.name, full)) {
        out.push(full);
      }
    }
  };
  visit(dir);
  out.sort();
  return out;
}

function checkLinePatterns(lines, relFile, gate, patterns, violations) {
  for (let idx = 0; idx < lines.length; idx++) {
    const line = lines[idx];
    for (const { re, label } of patterns) {
      if (re.test(line)) {
        violations.push({
          gate,
          file: relFile,
          line: idx + 1,
          reason: `forbidden ${label}`,
        });
      }
    }
  }
}

const UNSAFE_PATTERNS = [
  { re: /\bstd\.Unsafe\b/, label: 'std.Unsafe' },
  { re: /\bextern\s+service\b/, label: 'extern service' },
  { re: /@c_fn\b/, label: '@c_fn' },
  { re: /@export\b/, label: '@export' },
];

const AMBIENT_PATTERNS = [
  { re: /\bstd\.sys\./, label: 'std.sys.' },
  { re: /\bstd\.os\./, label: 'std.os.' },
  { re: /\bstd\.perf\./, label: 'std.perf.' },
  { re: /\bstd\.tasks\./, label: 'std.tasks.' },
];

const FLOAT_PATTERNS = [
  { re: /\bf32\b/, label: 'f32' },
  { re: /\bf64\b/, label: 'f64' },
  // Decimal literal (e.g. 1.5, 0.0, 1_000.25) without matching 0..n ranges or tuple.0.1
  { re: /(?<![\w.])\d[\d_]*\.(?!\.)\d[\d_]*/, label: 'decimal float literal' },
];

const MAPITER_PATTERNS = [
  {
    re: /\.\s*(for_each|keys|values|entries|into_entries|retain|keys_view|values_view|items_view)\s*\(/,
    label: 'unordered map iteration method',
  },
];

const SPEC_FORBIDDEN_PATTERNS = [
  { re: /\bsorry\b/, label: 'sorry' },
  { re: /\badmit\b/, label: 'admit' },
  { re: /\bnative_decide\b/, label: 'native_decide' },
  { re: /\baxiom\b/, label: 'axiom' },
  { re: /\bunsafe\b/, label: 'unsafe' },
  { re: /\bimplemented_by\b/, label: 'implemented_by' },
  { re: /\bextern\b/, label: 'extern' },
];

/**
 * G-VIS: Every top-level item in core/ (excluding *_tests.blood and package.blood)
 * must be explicitly marked `pub` or `priv`.
 */
function checkVisibility(stripped, relFile, violations) {
  const lines = stripped.split(/\r?\n/);
  let depth = 0;

  for (let idx = 0; idx < lines.length; idx++) {
    const line = lines[idx];
    const trimmed = line.trim();

    if (depth === 0 && trimmed.length > 0) {
      // Remove leading attributes on the same line (e.g. `@derive(Copy, Eq) struct Foo`)
      let rest = trimmed;
      while (rest.startsWith('@')) {
        const attrMatch = rest.match(/^@[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s*/);
        if (!attrMatch) break;
        rest = rest.slice(attrMatch[0].length);
      }

      const itemMatch = rest.match(/^(fn|struct|enum|type|service|layer|trait|const|linear)\b/);
      if (itemMatch) {
        violations.push({
          gate: 'G-VIS',
          file: relFile,
          line: idx + 1,
          reason: `top-level \`${itemMatch[1]}\` in core/ missing explicit \`pub\` or \`priv\``,
        });
      }
    }

    for (const ch of line) {
      if (ch === '{') depth++;
      else if (ch === '}') depth = Math.max(0, depth - 1);
    }
  }
}

/**
 * Check `package.blood` manifests in core/ and examples/ for G-CAPS and G-UNSAFE (`ffi`).
 */
function checkManifest(filePath, relFile, violations) {
  const raw = fs.readFileSync(filePath, 'utf8');
  const stripped = stripBloodCommentsAndStrings(raw);
  const lines = stripped.split(/\r?\n/);

  // G-UNSAFE: no `ffi` field in core/ or examples/ manifests
  for (let idx = 0; idx < lines.length; idx++) {
    if (/\bffi\s*:/.test(lines[idx])) {
      violations.push({
        gate: 'G-UNSAFE',
        file: relFile,
        line: idx + 1,
        reason: 'manifest declares `ffi` field in capability-restricted package',
      });
    }
  }

  // G-CAPS: every `caps` field in core/ and examples/ manifests must be strictly `[]`
  const capsMatches = [...stripped.matchAll(/\bcaps\s*:\s*\[([^\]]*)\]/g)];
  if (capsMatches.length === 0) {
    violations.push({
      gate: 'G-CAPS',
      file: relFile,
      line: 1,
      reason: 'manifest missing `caps: []` declaration',
    });
  } else {
    for (const m of capsMatches) {
      if (m[1].trim().length > 0) {
        const lineNum = stripped.slice(0, m.index).split(/\r?\n/).length;
        violations.push({
          gate: 'G-CAPS',
          file: relFile,
          line: lineNum,
          reason: `manifest \`caps\` must be \`[]\`, found \`[${m[1].trim()}]\``,
        });
      }
    }
  }

  for (const m of stripped.matchAll(/\btest_caps\s*:\s*\[([^\]]*)\]/g)) {
    if (m[1].trim().length > 0) {
      const lineNum = stripped.slice(0, m.index).split(/\r?\n/).length;
      violations.push({
        gate: 'G-CAPS',
        file: relFile,
        line: lineNum,
        reason: `manifest \`test_caps\` must be \`[]\`, found \`[${m[1].trim()}]\``,
      });
    }
  }
}

/**
 * Lint GitHub Actions workflow files (RFC-0016):
 * - No `pull_request_target`
 * - Top-level `permissions:` with `contents: read` (no `write-all`)
 * - All non-local `uses:` pinned by 40-hex-char commit SHA
 */
function checkWorkflows(absRoot, violations) {
  const wfDir = path.join(absRoot, '.github', 'workflows');
  const files = walkFiles(wfDir, (name) => name.endsWith('.yml') || name.endsWith('.yaml'));

  for (const filePath of files) {
    const relFile = path.relative(absRoot, filePath);
    const raw = fs.readFileSync(filePath, 'utf8');
    const lines = raw.split(/\r?\n/);

    let hasTopPermissions = false;
    let hasContentsRead = false;
    let inTopPermissions = false;

    for (let idx = 0; idx < lines.length; idx++) {
      const code = lines[idx].replace(/#.*$/, '');
      const lineNum = idx + 1;

      if (/\bpull_request_target\b/.test(code)) {
        violations.push({
          gate: 'G-WORKFLOW',
          file: relFile,
          line: lineNum,
          reason: '`pull_request_target` is forbidden',
        });
      }

      if (/^permissions\s*:/.test(code)) {
        hasTopPermissions = true;
        if (/\bwrite-all\b/.test(code)) {
          violations.push({
            gate: 'G-WORKFLOW',
            file: relFile,
            line: lineNum,
            reason: '`permissions: write-all` is forbidden',
          });
        }
        inTopPermissions = true;
      } else if (inTopPermissions) {
        if (/^\S/.test(code)) {
          inTopPermissions = false;
        } else if (/^\s+contents\s*:\s*read\b/.test(code)) {
          hasContentsRead = true;
        }
      }

      const usesMatch = code.match(/^\s*(?:-\s*)?uses\s*:\s*["']?([^\s"']+)["']?/);
      if (usesMatch) {
        const ref = usesMatch[1];
        if (!ref.startsWith('./') && !/@[0-9a-f]{40}$/.test(ref)) {
          violations.push({
            gate: 'G-WORKFLOW',
            file: relFile,
            line: lineNum,
            reason: `action \`${ref}\` is not pinned to a 40-character commit SHA`,
          });
        }
      }
    }

    if (!hasTopPermissions || !hasContentsRead) {
      violations.push({
        gate: 'G-WORKFLOW',
        file: relFile,
        line: 1,
        reason: 'workflow must declare top-level `permissions:` with `contents: read`',
      });
    }
  }

  return files.length + checkReleasePublishCheckout(absRoot, violations);
}

function checkReleasePublishCheckout(absRoot, violations) {
  const relFile = '.github/workflows/release.yml';
  const filePath = path.join(absRoot, relFile);
  if (!fs.existsSync(filePath)) {
    return 0;
  }

  const raw = fs.readFileSync(filePath, 'utf8');
  const publishIdx = raw.indexOf('\n  publish:\n');
  if (publishIdx < 0) {
    violations.push({
      gate: 'G-WORKFLOW',
      file: relFile,
      line: 1,
      reason: 'release.yml must define a publish job',
    });
    return 1;
  }

  const publishBlock = raw.slice(publishIdx);
  const notesPos = publishBlock.indexOf('--generate-notes');
  if (notesPos < 0) {
    return 1;
  }

  const checkoutMatch = publishBlock.match(/uses:\s*actions\/checkout@[0-9a-f]{40}/);
  const checkoutPos = checkoutMatch ? checkoutMatch.index : -1;
  if (checkoutPos < 0 || checkoutPos > notesPos) {
    const line = raw.slice(0, publishIdx + notesPos).split(/\r?\n/).length;
    violations.push({
      gate: 'G-WORKFLOW',
      file: relFile,
      line,
      reason: 'publish job must check out the repository before `gh release create --generate-notes`',
    });
  }

  return 1;
}

/**
 * Run all source gates across rootDir.
 */
export function runGates(rootDir) {
  const absRoot = path.resolve(rootDir);
  const violations = [];
  let filesChecked = 0;

  // 1. Blood packages under core/ and examples/
  for (const pkgDir of ['core', 'examples']) {
    const absPkgDir = path.join(absRoot, pkgDir);
    const bloodFiles = walkFiles(absPkgDir, (name) => name.endsWith('.blood'));

    for (const filePath of bloodFiles) {
      filesChecked++;
      const relFile = path.relative(absRoot, filePath);
      const baseName = path.basename(filePath);

      if (baseName === 'package.blood') {
        checkManifest(filePath, relFile, violations);
        continue;
      }

      const raw = fs.readFileSync(filePath, 'utf8');
      const stripped = stripBloodCommentsAndStrings(raw);
      const lines = stripped.split(/\r?\n/);

      checkLinePatterns(lines, relFile, 'G-UNSAFE', UNSAFE_PATTERNS, violations);
      checkLinePatterns(lines, relFile, 'G-AMBIENT', AMBIENT_PATTERNS, violations);
      checkLinePatterns(lines, relFile, 'G-FLOAT', FLOAT_PATTERNS, violations);

      const posixRel = relFile.split(path.sep).join('/');
      if (
        posixRel === 'core/sim.blood' ||
        posixRel === 'core/check.blood' ||
        posixRel.startsWith('core/sim/') ||
        posixRel.startsWith('core/check/')
      ) {
        checkLinePatterns(lines, relFile, 'G-MAPITER', MAPITER_PATTERNS, violations);
      }

      if (pkgDir === 'core' && !baseName.endsWith('_tests.blood')) {
        checkVisibility(stripped, relFile, violations);
      }
    }
  }

  // 2. Lean forbidden tokens under spec/
  const specFiles = walkFiles(path.join(absRoot, 'spec'), (name) => name.endsWith('.lean'));
  for (const filePath of specFiles) {
    filesChecked++;
    const relFile = path.relative(absRoot, filePath);
    const raw = fs.readFileSync(filePath, 'utf8');
    const stripped = stripLeanCommentsAndStrings(raw);
    const lines = stripped.split(/\r?\n/);
    checkLinePatterns(lines, relFile, 'G-SPEC-TOKEN', SPEC_FORBIDDEN_PATTERNS, violations);
  }

  // 3. Workflow linter under .github/workflows/
  filesChecked += checkWorkflows(absRoot, violations);

  return { filesChecked, violations };
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const rootDir = process.argv[2] ? path.resolve(process.argv[2]) : process.cwd();
  const result = runGates(rootDir);
  if (result.violations.length > 0) {
    for (const v of result.violations) {
      console.error(`${v.file}:${v.line}: [${v.gate}] ${v.reason}`);
    }
    console.error(`source gates failed: ${result.violations.length} violation(s) across ${result.filesChecked} file(s)`);
    process.exit(1);
  }
  console.log(`ok: source gates passed (${result.filesChecked} file(s) checked)`);
}
