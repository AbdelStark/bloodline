#!/usr/bin/env node
// Offline Markdown relative link and heading-anchor verifier.
// Scans root *.md files and docs/**/*.md without external dependencies.

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

/**
 * Compute GitHub-compatible heading slug from raw heading text.
 */
export function slugifyHeading(raw) {
  let text = raw.trim();
  // Remove trailing ATX closing hashes (e.g., "## Title ##").
  text = text.replace(/\s+#+\s*$/, '');
  // Replace inline links/images with their visible label: ![alt](url) or [label](url).
  text = text.replace(/!?\[([^\]]*)\]\([^)]*\)/g, '$1');
  // Strip inline code backticks while keeping code text.
  text = text.replace(/`([^`]*)`/g, '$1');
  // Strip HTML tags if any.
  text = text.replace(/<[^>]+>/g, '');
  // Strip emphasis/strikethrough markers (* and ~), preserving underscores.
  text = text.replace(/[*~]/g, '');
  // GitHub slugger: lowercase, keep Unicode letters/numbers/spaces/hyphens/underscores, spaces -> '-'.
  return text
    .toLowerCase()
    .replace(/[^\p{L}\p{N}\s_-]/gu, '')
    .replace(/\s/g, '-');
}

/**
 * Remove inline code spans from a single line so links inside backticks are ignored.
 */
function stripInlineCode(line) {
  let out = '';
  let i = 0;
  while (i < line.length) {
    if (line[i] === '`') {
      let ticks = 0;
      while (i + ticks < line.length && line[i + ticks] === '`') {
        ticks++;
      }
      const closeIdx = line.indexOf('`'.repeat(ticks), i + ticks);
      if (closeIdx !== -1) {
        out += ' '.repeat(closeIdx + ticks - i);
        i = closeIdx + ticks;
        continue;
      }
    }
    out += line[i];
    i++;
  }
  return out;
}

/**
 * Extract all heading slugs (including GitHub -1, -2 duplicate suffixes) from Markdown content.
 */
export function extractAnchors(markdown) {
  const anchors = new Set();
  const counts = new Map();
  const lines = markdown.split(/\r?\n/);
  let inFence = false;
  let fenceChar = '';
  let fenceLen = 0;

  for (const line of lines) {
    const fenceMatch = line.match(/^\s*(`{3,}|~{3,})/);
    if (fenceMatch) {
      const marker = fenceMatch[1];
      if (!inFence) {
        inFence = true;
        fenceChar = marker[0];
        fenceLen = marker.length;
      } else if (marker[0] === fenceChar && marker.length >= fenceLen && /^\s*(`+|~+)\s*$/.test(line)) {
        inFence = false;
      }
      continue;
    }
    if (inFence) continue;

    const headingMatch = line.match(/^\s{0,3}#{1,6}\s+(.+)$/);
    if (headingMatch) {
      const base = slugifyHeading(headingMatch[1]);
      if (base.length === 0) continue;
      const seen = counts.get(base) ?? 0;
      counts.set(base, seen + 1);
      anchors.add(seen === 0 ? base : `${base}-${seen}`);
    }
  }

  return anchors;
}

/**
 * Parse a Markdown link destination, handling optional angle brackets and titles.
 */
function parseDestination(raw) {
  const trimmed = raw.trim();
  if (!trimmed) return '';
  if (trimmed.startsWith('<')) {
    const end = trimmed.indexOf('>');
    return end === -1 ? trimmed.slice(1) : trimmed.slice(1, end);
  }
  // Stop at first unescaped whitespace (before optional title).
  const spaceIdx = trimmed.search(/\s/);
  return spaceIdx === -1 ? trimmed : trimmed.slice(0, spaceIdx);
}

/**
 * Extract inline and reference-definition links from Markdown content, skipping fenced and inline code.
 */
export function extractLinks(markdown) {
  const links = [];
  const lines = markdown.split(/\r?\n/);
  let inFence = false;
  let fenceChar = '';
  let fenceLen = 0;

  for (let idx = 0; idx < lines.length; idx++) {
    const rawLine = lines[idx];
    const lineNum = idx + 1;

    const fenceMatch = rawLine.match(/^\s*(`{3,}|~{3,})/);
    if (fenceMatch) {
      const marker = fenceMatch[1];
      if (!inFence) {
        inFence = true;
        fenceChar = marker[0];
        fenceLen = marker.length;
      } else if (marker[0] === fenceChar && marker.length >= fenceLen && /^\s*(`+|~+)\s*$/.test(rawLine)) {
        inFence = false;
      }
      continue;
    }
    if (inFence) continue;

    // Reference link definition: [id]: target "optional title"
    const refMatch = rawLine.match(/^\s{0,3}\[[^\]]+\]:\s*(\S.+)$/);
    if (refMatch) {
      const target = parseDestination(refMatch[1]);
      if (target) links.push({ line: lineNum, target });
      continue;
    }

    const line = stripInlineCode(rawLine);
    // Inline links and images: [text](target)
    const inlineRe = /!?\[(?:[^\]\\]|\\.)*\]\(([^)]*)\)/g;
    let match;
    while ((match = inlineRe.exec(line)) !== null) {
      const target = parseDestination(match[1]);
      if (target) links.push({ line: lineNum, target });
    }
  }

  return links;
}

function collectMarkdownFiles(rootDir) {
  const files = [];

  // Root-level *.md files (SPEC.md, PRD.md, README.md, CONTRIBUTING.md, etc.)
  for (const entry of fs.readdirSync(rootDir, { withFileTypes: true })) {
    if (entry.isFile() && entry.name.endsWith('.md')) {
      files.push(path.join(rootDir, entry.name));
    }
  }

  // Recursive docs/**/*.md
  const docsDir = path.join(rootDir, 'docs');
  if (fs.existsSync(docsDir) && fs.statSync(docsDir).isDirectory()) {
    const walk = (dir) => {
      for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
        const full = path.join(dir, entry.name);
        if (entry.isDirectory()) {
          walk(full);
        } else if (entry.isFile() && entry.name.endsWith('.md')) {
          files.push(full);
        }
      }
    };
    walk(docsDir);
  }

  files.sort();
  return files;
}

function isExternalTarget(target) {
  return /^(?:[a-zA-Z][a-zA-Z0-9+.-]*:|\/\/)/.test(target);
}

/**
 * Verify all relative file links and heading anchors across Markdown files in rootDir.
 */
export function checkLinks(rootDir) {
  const absRoot = path.resolve(rootDir);
  const files = collectMarkdownFiles(absRoot);
  const anchorCache = new Map();
  const errors = [];
  let linksChecked = 0;

  const getAnchors = (filePath) => {
    if (!anchorCache.has(filePath)) {
      const content = fs.readFileSync(filePath, 'utf8');
      anchorCache.set(filePath, extractAnchors(content));
    }
    return anchorCache.get(filePath);
  };

  for (const sourceFile of files) {
    const content = fs.readFileSync(sourceFile, 'utf8');
    const relSource = path.relative(absRoot, sourceFile);
    const links = extractLinks(content);

    for (const { line, target } of links) {
      if (isExternalTarget(target)) continue;
      linksChecked++;

      const hashIdx = target.indexOf('#');
      const rawPathPart = hashIdx === -1 ? target : target.slice(0, hashIdx);
      const anchorPart = hashIdx === -1 ? '' : target.slice(hashIdx + 1);
      const pathWithoutQuery = rawPathPart.split('?')[0];

      let decodedPath;
      try {
        decodedPath = decodeURIComponent(pathWithoutQuery);
      } catch {
        errors.push({ file: relSource, line, target, reason: 'malformed URI encoding' });
        continue;
      }

      const targetFile = decodedPath === ''
        ? sourceFile
        : path.resolve(path.dirname(sourceFile), decodedPath);

      const relToRoot = path.relative(absRoot, targetFile);
      if (relToRoot.startsWith('..') || path.isAbsolute(relToRoot)) {
        errors.push({ file: relSource, line, target, reason: 'link escapes repository root' });
        continue;
      }

      if (!fs.existsSync(targetFile)) {
        errors.push({ file: relSource, line, target, reason: `target not found: ${relToRoot}` });
        continue;
      }

      if (anchorPart !== '') {
        let decodedAnchor;
        try {
          decodedAnchor = decodeURIComponent(anchorPart).toLowerCase();
        } catch {
          errors.push({ file: relSource, line, target, reason: 'malformed anchor encoding' });
          continue;
        }

        const stat = fs.statSync(targetFile);
        if (!stat.isFile()) {
          errors.push({
            file: relSource,
            line,
            target,
            reason: `anchor #${decodedAnchor} targets non-file path ${relToRoot}`,
          });
        } else if (targetFile.endsWith('.md')) {
          const anchors = getAnchors(targetFile);
          if (!anchors.has(decodedAnchor)) {
            errors.push({
              file: relSource,
              line,
              target,
              reason: `anchor #${decodedAnchor} not found in ${relToRoot}`,
            });
          }
        }
      }
    }
  }

  return { filesChecked: files.length, linksChecked, errors };
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const rootDir = process.argv[2] ? path.resolve(process.argv[2]) : process.cwd();
  const result = checkLinks(rootDir);
  if (result.errors.length > 0) {
    for (const err of result.errors) {
      console.error(`${err.file}:${err.line}: broken link "${err.target}" (${err.reason})`);
    }
    console.error(`link check failed: ${result.errors.length} error(s) in ${result.filesChecked} file(s)`);
    process.exit(1);
  }
  console.log(`ok: ${result.linksChecked} relative link(s) across ${result.filesChecked} file(s)`);
}
