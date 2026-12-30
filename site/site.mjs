// What build.mjs needs to know about this project.
const summary = 'Deterministic simulation testing for distributed protocols, in Blood and Lean 4. One seed holds the whole run, including the crash. Look at real recorded runs.'

export default {
  name: 'bloodline',
  description: summary,
  ground: 'ink',
  warning: ['Pre-alpha.', 'A development and testing tool. Do not use it in production clusters, and do not use its reference protocols to protect real data or keys.'],
  status: 'pre-alpha, v0.1 in development',
  nav: [['Recorder', 'index.html#recorder'], ['Docs', 'docs/index.html'], ['Status', 'docs/status.html']],
  copy: [['site/emit/out', 'recordings']],
  pages: [
    { file: 'index.html', out: 'index.html', title: 'bloodline: one seed, the whole history', className: 'landing', description: summary,
      css: ['theme.css', 'landing.css'], scripts: ['recorder.mjs'] },
  ],
  docs: [
    { title: 'Guides', pages: [
      ['site/docs/index.md', 'index'], ['site/docs/start.md', 'start'], ['site/docs/reading-a-recording.md', 'reading-a-recording'],
      ['site/docs/faults-and-monitors.md', 'faults-and-monitors'], ['site/docs/lean-specification.md', 'lean-specification'],
      ['site/docs/status.md', 'status'], ['CONTRIBUTING.md', 'contributing'], ['SECURITY.md', 'security'],
    ] },
    { title: 'Specification', folder: 'docs/spec', out: 'spec' },
    { title: 'Design records', folder: 'docs/rfcs', out: 'rfcs' },
    { title: 'Reference', pages: [['CHANGELOG.md', 'changelog']] },
  ],
}
