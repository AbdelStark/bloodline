// Draws an event log. The format is in docs/rfcs/RFC-0006-event-log-and-config-codec.md.
const $ = (id) => document.getElementById(id)
const EPOCH = 1, BOOT = 2, CRASH = 3, SEND = 4, BLOCKED = 5, DELIVER = 6, DISCARD = 7, TIMER = 8, REQUEST = 9, WRITE = 10, FSYNC = 11, FAULT = 12, OBSERVE = 13, VIOLATION = 14, IMAGE = 15, END = 16
const faults = {
  1: ['Drop', 'A message disappears'],
  2: ['Duplicate', 'A message arrives twice'],
  3: ['Reorder', 'A message is held back, and later ones overtake it'],
  4: ['Partition', 'Some links stop working for a while'],
  5: ['Crash', 'A node loses power, also in the middle of a write'],
  6: ['Clock jump', 'The wall clock of a node jumps'],
  7: ['Sector lost', 'A sector that was not synced is gone after a crash'],
  8: ['Sector torn', 'Only the first part of a sector reaches the disk'],
  9: ['Rollback', 'A disk returns an older state. Off in this profile'],
  10: ['Drift', 'The clock of a node runs fast or slow'],
}
const violations = { 1: 'TwoLeaders', 2: 'LogMismatch', 3: 'CommitDivergence', 4: 'CommittedEntryLost', 5: 'StaleRead', 6: 'OrderViolation', 7: 'IndexReused', 15: 'MalformedObservation' }
const bugs = { 118: 'that answers before fsync', 99: 'that answers before fsync', 274: 'that forgets its vote' }

function parse(buffer) {
  const view = new DataView(buffer)
  const records = []
  for (let at = 96; at < view.byteLength; at += 32) {
    records.push({
      time: Number(view.getBigUint64(at, true)), kind: view.getUint8(at + 8), node: view.getUint8(at + 9), peer: view.getUint8(at + 10),
      tag: view.getUint8(at + 11), aux: view.getUint32(at + 12, true), a: view.getBigUint64(at + 16, true), b: view.getBigUint64(at + 24, true),
    })
  }
  return records
}
function fnv1a(buffer) {
  let hash = 14695981039346656037n
  for (const byte of new Uint8Array(buffer)) hash = BigInt.asUintN(64, (hash ^ BigInt(byte)) * 1099511628211n)
  return hash
}
function describe(r) {
  const observed = () => ({
    1: `becomes leader in term ${r.aux}`, 2: `steps down, term ${r.aux}`, 3: `appends entry ${r.a}, term ${r.aux}`, 4: `truncates its log from entry ${r.a}`,
    5: `learns that entry ${r.a} is committed`, 6: `confirms request ${r.aux} to the client`, 7: `serves read ${r.aux}`,
  }[r.tag] ?? `observation ${r.tag}`)
  const found = () => (r.tag === 4 ? `CommittedEntryLost: leader in term ${r.aux} without committed entry ${r.a}` : r.tag === 1 ? `TwoLeaders: node ${r.b} was already elected in term ${r.aux}` : violations[r.tag])
  return {
    [EPOCH]: () => `fault period ${r.a} begins`, [BOOT]: () => (r.aux ? 'starts again' : 'starts'), [CRASH]: () => 'crashes',
    [SEND]: () => `sends ${r.aux} bytes to node ${r.peer}`, [BLOCKED]: () => `cannot reach node ${r.peer}`, [DELIVER]: () => `receives ${r.aux} bytes from node ${r.peer}`,
    [DISCARD]: () => `is down, message from node ${r.peer} is lost`, [TIMER]: () => `timer ${r.tag} fires`, [REQUEST]: () => `gets client request ${r.a}`,
    [WRITE]: () => `writes ${r.aux} bytes at ${r.a}`, [FSYNC]: () => `syncs its file, ${r.a} bytes`,
    [FAULT]: () => `fault: ${(faults[r.tag] ?? ['unknown'])[0].toLowerCase()}`, [OBSERVE]: observed, [VIOLATION]: found,
    [IMAGE]: () => `final disk image, ${r.a} durable bytes`, [END]: () => `the run ends after ${r.a} steps`,
  }[r.kind]?.() ?? `record of kind ${r.kind}`
}

const svg = (name, attributes, content) => {
  const node = document.createElementNS('http://www.w3.org/2000/svg', name)
  for (const [key, value] of Object.entries(attributes)) node.setAttribute(key, value)
  if (content !== undefined) node.textContent = content
  return node
}
const text = (tag, content, className) => {
  const node = document.createElement(tag)
  node.textContent = content
  if (className) node.className = className
  return node
}
const lane = (node) => 122 + node * 132
const height = 440
const left = 118
let run
let x

function draw() {
  const { records, seed } = run
  const speed = Number(document.querySelector('[name=speed]:checked').value)
  const width = Math.round(Math.max(760, $('paper').clientWidth) * speed)
  const end = records.at(-1).time
  x = (time) => left + time / end * (width - left - 28)
  const root = svg('svg', { width, height, viewBox: `0 0 ${width} ${height}`, role: 'img', 'aria-label': `Seed ${seed}. ${$('verdict').textContent}` })

  // The paper: a line for each 100 ms of simulated time.
  const grid = svg('g', { class: 'grid' })
  const labelled = (width - left) / (end / 100000) > 64 ? 1 : 2
  for (let t = 0; t <= end; t += 100000) {
    grid.append(svg('path', { d: `M${x(t).toFixed(1)} 18V${height - 26}`, class: t % 500000 ? '' : 'strong' }))
    if (t && (t / 100000) % labelled === 0) grid.append(svg('text', { x: x(t).toFixed(1), y: height - 8, 'text-anchor': 'middle' }, `${t / 1000} ms`))
  }
  root.append(grid)

  // The descent: from the seed to the three nodes.
  root.append(svg('path', { class: 'descent', d: `M34 ${lane(1)}H70M70 ${lane(0)}V${lane(2)}M70 ${lane(0)}H${left}M70 ${lane(1)}H${left}M70 ${lane(2)}H${left}` }))

  const sent = new Map()
  const messages = svg('g', { class: 'messages' })
  for (const r of records) {
    if (r.kind === SEND) sent.set(r.a, r)
    if (r.kind === DELIVER && sent.has(r.a)) {
      const s = sent.get(r.a)
      messages.append(svg('path', { d: `M${x(s.time).toFixed(1)} ${lane(s.node)}L${x(r.time).toFixed(1)} ${lane(r.node)}` }))
    }
    if (r.kind === BLOCKED) messages.append(svg('path', { class: 'blocked', d: `M${x(r.time).toFixed(1)} ${lane(r.node)}v${r.peer > r.node ? 9 : -9}` }))
  }
  root.append(messages)

  const longest = Math.max(8, ...records.filter((r) => r.kind === OBSERVE && r.tag === 3).map((r) => Number(r.a)))
  for (const node of [0, 1, 2]) {
    const own = records.filter((r) => r.node === node)
    const base = lane(node)
    const y = (length) => (base - 6 - length / longest * 82).toFixed(1)
    let pen = ''
    let length = 0
    let up = false
    let leader = null
    const group = svg('g', { class: 'lane' })
    const spans = []
    let since = 0
    const stopLeading = (time) => { if (leader !== null) spans.push(svg('path', { class: 'leader', d: `M${x(leader).toFixed(1)} ${base}H${x(time).toFixed(1)}` })); leader = null }
    for (const r of own) {
      const at = x(r.time).toFixed(1)
      if (r.kind === BOOT) {
        since = r.time
        up = true
        length = 0
        pen += `M${at} ${y(0)}`
        if (r.aux) spans.push(svg('circle', { class: 'boot', cx: at, cy: base, r: 6 }))
      } else if (r.kind === CRASH) {
        pen += `H${at}`
        group.append(svg('path', { class: 'base', d: `M${x(since).toFixed(1)} ${base}H${at}` }))
        spans.push(svg('path', { class: 'crash', d: `M${at} ${base - 15}V${base + 15}` }))
        stopLeading(r.time)
        up = false
      } else if (r.kind === OBSERVE && up && (r.tag === 3 || r.tag === 4)) {
        length = r.tag === 3 ? Number(r.a) : Number(r.a) - 1
        pen += `H${at}V${y(length)}`
      } else if (r.kind === OBSERVE && r.tag === 1) leader = r.time
      else if (r.kind === OBSERVE && r.tag === 2) stopLeading(r.time)
    }
    if (up) {
      pen += `H${x(end).toFixed(1)}`
      group.append(svg('path', { class: 'base', d: `M${x(since).toFixed(1)} ${base}H${x(end).toFixed(1)}` }))
      stopLeading(end)
    }
    group.append(...spans, svg('path', { class: 'pen', d: pen }), svg('text', { class: 'name', x: 78, y: base - 9 }, `n${node}`))
    root.append(group)
  }

  root.append(svg('path', { class: 'at', id: 'line', d: `M0 18V${height - 26}` }))
  const violation = records.find((r) => r.kind === VIOLATION)
  if (violation) {
    const name = violations[violation.tag]
    const w = name.length * 8.6 + 22
    const right = x(violation.time)
    const top = lane(violation.node) + 14
    root.append(svg('path', { class: 'pointer', d: `M${right.toFixed(1)} ${lane(violation.node)}v16` }),
      svg('rect', { class: 'flag', x: (right - w + 8).toFixed(1), y: top, width: w, height: 28 }),
      svg('text', { class: 'flag-text', x: (right - w + 19).toFixed(1), y: top + 19 }, name))
  }
  root.append(svg('circle', { class: 'seed', cx: 24, cy: lane(1), r: 12 }), svg('text', { class: 'name', x: 12, y: lane(1) + 34 }, `${seed}`))
  $('paper').replaceChildren(root)
}

function show(index, follow = true) {
  const { records } = run
  const at = x(records[index].time)
  $('line').setAttribute('transform', `translate(${at.toFixed(1)} 0)`)
  const paper = $('paper')
  if (follow && paper.scrollWidth > paper.clientWidth) paper.scrollLeft = at - paper.clientWidth * .6
  const first = Math.max(0, Math.min(index - 3, records.length - 7))
  $('log').replaceChildren(...records.slice(first, first + 7).map((r, i) => {
    const row = document.createElement('tr')
    if (first + i === index) row.setAttribute('aria-current', 'true')
    if (r.kind === VIOLATION) row.className = 'found'
    row.append(text('td', first + i), text('td', `${(r.time / 1000).toFixed(1)} ms`), text('td', r.node === 255 ? '' : `n${r.node}`), text('td', describe(r)))
    return row
  }))
  $('at').value = index
  $('at').setAttribute('aria-valuetext', `Record ${index}, ${describe(records[index])}`)
}

const recordings = await (await fetch('recordings/index.json')).json()
let latest = 0
async function load() {
  const seed = Number(document.querySelector('[name=seed]:checked').value)
  const planted = document.querySelector('[name=bug]:checked').value === 'yes'
  const entry = recordings.find((r) => r.seed === seed && (r.bug !== 0) === planted)
  const mine = ++latest
  const buffer = await (await fetch(`recordings/${entry.file}`)).arrayBuffer()
  if (mine !== latest) return
  const records = parse(buffer)
  run = { records, seed }
  const violation = records.find((r) => r.kind === VIOLATION)
  $('bug-name').textContent = planted ? bugs[seed] : 'as specified'
  $('verdict').textContent = violation ? `Node ${violation.node}, record ${records.indexOf(violation)}. ${describe(violation)}.` : `No violation in ${entry.steps} steps.`
  const hash = fnv1a(buffer)
  const same = hash === BigInt(entry.hash)
  $('proof').textContent = `${records.length} records. Trace hash ${hash.toString(16).padStart(16, '0')}, ${same ? 'the same as in the engine' : 'which differs from the engine. Please report this'}.`
  const counts = new Map()
  for (const r of records) if (r.kind === FAULT) counts.set(r.tag, (counts.get(r.tag) ?? 0) + 1)
  $('faults').replaceChildren(...Object.entries(faults).map(([tag, [name, meaning]]) => {
    const row = document.createElement('div')
    const n = counts.get(Number(tag)) ?? 0
    const marks = svg('svg', { class: 'marks', viewBox: '0 0 200 16', 'aria-hidden': 'true' })
    for (let i = 0; i < Math.min(n, 50); i++) marks.append(svg('path', { d: `M${2 + i * 4} 1V15` }))
    row.append(text('dt', name), text('dd', String(n), 'count'), text('dd', meaning))
    row.children[1].append(marks)
    return row
  }))
  $('at').max = records.length - 1
  draw()
  show(violation ? records.indexOf(violation) : records.length - 1)
}
$('panel').addEventListener('submit', (e) => e.preventDefault())
$('panel').addEventListener('change', (e) => { if (e.target.name === 'speed') { draw(); show(Number($('at').value)) } else load() })
const move = (by) => run && show(Math.max(0, Math.min(run.records.length - 1, Number($('at').value) + by)))
$('at').addEventListener('input', () => move(0))
$('back').addEventListener('click', () => move(-1))
$('forward').addEventListener('click', () => move(1))
$('paper').addEventListener('click', (e) => {
  if (!run) return
  const place = e.clientX - $('paper').getBoundingClientRect().left + $('paper').scrollLeft
  let best = 0
  run.records.forEach((r, i) => { if (Math.abs(x(r.time) - place) < Math.abs(x(run.records[best].time) - place)) best = i })
  show(best, false)
})
let resizing
addEventListener('resize', () => { clearTimeout(resizing); resizing = setTimeout(() => { if (run) { draw(); show(Number($('at').value)) } }, 150) })
load()
