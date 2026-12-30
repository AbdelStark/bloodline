import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';

import { checkLinks, extractAnchors, slugifyHeading } from './check-links.mjs';

function withTempRepo(files, fn) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'bloodline-links-'));
  try {
    for (const [relPath, content] of Object.entries(files)) {
      const full = path.join(dir, relPath);
      fs.mkdirSync(path.dirname(full), { recursive: true });
      fs.writeFileSync(full, content, 'utf8');
    }
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test('slugifyHeading handles inline code, links, punctuation, and duplicates', () => {
  assert.equal(slugifyHeading('Packages and capabilities'), 'packages-and-capabilities');
  assert.equal(slugifyHeading('`Config.validate` & `RunResult`'), 'configvalidate--runresult');
  assert.equal(slugifyHeading('See [RFC-0001](a.md) now'), 'see-rfc-0001-now');

  const anchors = extractAnchors('# Intro\n## Notes\n## Notes\n```md\n## Ignored\n```\n');
  assert.ok(anchors.has('intro'));
  assert.ok(anchors.has('notes'));
  assert.ok(anchors.has('notes-1'));
  assert.ok(!anchors.has('ignored'));
});

test('passes valid relative links, cross-file anchors, and ignores code blocks', () => {
  const result = withTempRepo(
    {
      'SPEC.md': [
        '# Spec',
        'See [arch](docs/arch.md#core-modules) and [self](#spec).',
        'External [web](https://example.com) and inline `[bad](missing.md)`.',
        '```markdown',
        '[ignored](does-not-exist.md#nope)',
        '```',
      ].join('\n'),
      'docs/arch.md': '# Architecture\n\n## Core modules\n\nBack to [spec](../SPEC.md#spec).\n',
    },
    (dir) => checkLinks(dir),
  );

  assert.equal(result.errors.length, 0);
  assert.equal(result.filesChecked, 2);
  assert.equal(result.linksChecked, 3);
});

test('reports broken relative file link', () => {
  const result = withTempRepo(
    {
      'SPEC.md': '# Spec\nSee [missing](docs/missing.md).\n',
    },
    (dir) => checkLinks(dir),
  );

  assert.equal(result.errors.length, 1);
  assert.equal(result.errors[0].file, 'SPEC.md');
  assert.equal(result.errors[0].line, 2);
  assert.match(result.errors[0].reason, /target not found/);
});

test('reports broken same-file and cross-file anchors', () => {
  const result = withTempRepo(
    {
      'SPEC.md': '# Spec\nBad [local](#no-such-heading) and [remote](docs/guide.md#missing-anchor).\n',
      'docs/guide.md': '# Guide\n## Real Heading\n',
    },
    (dir) => checkLinks(dir),
  );

  assert.equal(result.errors.length, 2);
  assert.match(result.errors[0].reason, /#no-such-heading/);
  assert.match(result.errors[1].reason, /#missing-anchor/);
});

test('rejects links escaping repository root and anchors on directories', () => {
  const result = withTempRepo(
    {
      'SPEC.md': '# Spec\nEscape [up](../outside.md) and [dir](docs/#section).\n',
      'docs/guide.md': '# Guide\n',
    },
    (dir) => checkLinks(dir),
  );

  assert.equal(result.errors.length, 2);
  assert.match(result.errors[0].reason, /escapes repository root/);
  assert.match(result.errors[1].reason, /non-file path/);
});
