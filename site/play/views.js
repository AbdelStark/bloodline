// Pure layout helpers and zero-innerHTML SVG/DOM renderers for /play/ (RFC-0014#page).
// Zero external dependencies; layout/windowing helpers run in Node.js without a DOM.

import { NO_NODE, RECORD_KIND, formatRecordOneLine } from './log.js'
import { FAULT_NAME, blockedLinks } from './reducer.js'

const SVG_NS = 'http://www.w3.org/2000/svg'

export const MARKER_GLYPH = Object.freeze({
  boot: 'B',
  crash: 'X',
  leader: 'L',
  fault: 'F',
  violation: '!',
})

export const ROLE_BADGE = Object.freeze({
  Leader: 'LDR',
  Follower: 'FLW',
  Candidate: 'CND',
  Down: 'DOWN',
})

export function computeTopologyLayout(nodeCount, width = 560, height = 340) {
  const count = Math.max(1, Math.min(8, nodeCount))
  const cx = width / 2
  const cy = height / 2
  const radius = count === 1 ? 0 : Math.min(width, height) * 0.34
  const nodes = new Array(count)
  for (let i = 0; i < count; i++) {
    const angle = -Math.PI / 2 + (2 * Math.PI * i) / count
    nodes[i] = {
      id: i,
      x: Math.round((cx + radius * Math.cos(angle)) * 10) / 10,
      y: Math.round((cy + radius * Math.sin(angle)) * 10) / 10,
    }
  }
  return { width, height, nodes }
}

export function computeRecordWindow(records, cursor, { radius = 12, kindFilter = 'all', nodeFilter = 'all' } = {}) {
  if (!records || records.length === 0) {
    return { rows: [], total: 0, start: 0, end: 0 }
  }
  const hasKind = kindFilter !== 'all'
  const hasNode = nodeFilter !== 'all'
  const targetNode = hasNode ? Number(nodeFilter) : -1

  if (!hasKind && !hasNode) {
    const clamped = Math.max(0, Math.min(records.length - 1, cursor))
    const start = Math.max(0, clamped - radius)
    const end = Math.min(records.length, clamped + radius + 1)
    return { rows: records.slice(start, end), total: records.length, start, end }
  }

  const filtered = []
  let nearestPos = 0
  let bestDist = Infinity
  for (let i = 0; i < records.length; i++) {
    const r = records[i]
    if (hasKind && r.kindName !== kindFilter) continue
    if (hasNode && r.node !== targetNode && r.peer !== targetNode) continue
    const dist = Math.abs(r.index - cursor)
    if (dist < bestDist) {
      bestDist = dist
      nearestPos = filtered.length
    }
    filtered.push(r)
  }

  if (filtered.length === 0) {
    return { rows: [], total: 0, start: 0, end: 0 }
  }
  const start = Math.max(0, nearestPos - radius)
  const end = Math.min(filtered.length, nearestPos + radius + 1)
  return { rows: filtered.slice(start, end), total: filtered.length, start, end }
}

export function extractTimelineMarkers(records, nodeCount, width = 900, leftPad = 64, rightPad = 24) {
  const usableWidth = Math.max(1, width - leftPad - rightPad)
  const maxIndex = Math.max(1, records.length - 1)
  const xFor = (idx) => Math.round((leftPad + (idx / maxIndex) * usableWidth) * 10) / 10

  const markers = []
  const seenBucket = new Set()

  for (let i = 0; i < records.length; i++) {
    const r = records[i]
    let type = null
    let lane = r.node !== NO_NODE && r.node < nodeCount ? r.node : 0
    let label = ''

    if (r.kind === RECORD_KIND.Violation) {
      type = 'violation'
      label = `Violation at #${r.index}`
    } else if (r.kind === RECORD_KIND.Crash) {
      type = 'crash'
      label = `n${lane} crash at #${r.index}`
    } else if (r.kind === RECORD_KIND.Boot) {
      type = 'boot'
      label = `n${lane} boot at #${r.index}`
    } else if (r.kind === RECORD_KIND.Observe && r.tag === 1) {
      type = 'leader'
      label = `n${lane} leader T${r.aux} at #${r.index}`
    } else if (r.kind === RECORD_KIND.Fault) {
      type = 'fault'
      label = `${FAULT_NAME[r.tag] ?? 'Fault'} at #${r.index}`
    }

    if (!type) continue

    const x = xFor(r.index)
    // Always preserve violations; downsample dense marks to at most 1 per 4px bucket per lane & type.
    if (type !== 'violation') {
      const bucket = `${type}:${lane}:${Math.floor(x / 4)}`
      if (seenBucket.has(bucket)) continue
      seenBucket.add(bucket)
    }

    markers.push({
      type,
      glyph: MARKER_GLYPH[type],
      lane,
      index: r.index,
      x,
      label,
    })
  }

  return { width, leftPad, rightPad, markers }
}

function el(doc, tag, attrs = {}, text) {
  const node = doc.createElement(tag)
  for (const [k, v] of Object.entries(attrs)) {
    if (v !== undefined && v !== null) node.setAttribute(k, String(v))
  }
  if (text !== undefined) node.textContent = String(text)
  return node
}

function svgEl(doc, tag, attrs = {}, text) {
  const node = doc.createElementNS(SVG_NS, tag)
  for (const [k, v] of Object.entries(attrs)) {
    if (v !== undefined && v !== null) node.setAttribute(k, String(v))
  }
  if (text !== undefined) node.textContent = String(text)
  return node
}

export function renderTopologySvg(doc, state) {
  const layout = computeTopologyLayout(state.nodes.length)
  const blocked = blockedLinks(state.blockedMask, state.nodes.length)
  const blockedSet = new Set(blocked.map((l) => `${l.from}:${l.to}`))

  const summary = state.nodes
    .map((n) => `node ${n.id} ${ROLE_BADGE[n.role] ?? n.role} term ${n.term} log ${n.logLen}`)
    .join(', ')
  const svg = svgEl(doc, 'svg', {
    class: 'topology-svg',
    viewBox: `0 0 ${layout.width} ${layout.height}`,
    role: 'img',
    'aria-label': `Cluster topology at record ${state.cursor}: ${summary}`,
  })

  // 1. Links between nodes (dashed + X glyph for partitioned links).
  const linksGroup = svgEl(doc, 'g', { class: 'topo-links' })
  for (let i = 0; i < layout.nodes.length; i++) {
    for (let j = i + 1; j < layout.nodes.length; j++) {
      const a = layout.nodes[i]
      const b = layout.nodes[j]
      const isBlocked = blockedSet.has(`${i}:${j}`) || blockedSet.has(`${j}:${i}`)
      linksGroup.append(
        svgEl(doc, 'line', {
          x1: a.x,
          y1: a.y,
          x2: b.x,
          y2: b.y,
          class: isBlocked ? 'link blocked' : 'link',
        }),
      )
      if (isBlocked) {
        const mx = (a.x + b.x) / 2
        const my = (a.y + b.y) / 2
        linksGroup.append(svgEl(doc, 'circle', { cx: mx, cy: my, r: 9, class: 'blocked-badge' }))
        linksGroup.append(svgEl(doc, 'text', { x: mx, y: my + 4, 'text-anchor': 'middle', class: 'blocked-glyph' }, 'X'))
      }
    }
  }
  svg.append(linksGroup)

  // 2. Active in-flight messages.
  const msgGroup = svgEl(doc, 'g', { class: 'topo-messages' })
  let drawnMsgs = 0
  for (const msg of state.inFlight.values()) {
    if (drawnMsgs >= 24) break
    const src = layout.nodes[msg.from]
    const dst = layout.nodes[msg.to]
    if (!src || !dst) continue
    const t = 0.58 + (drawnMsgs % 3) * 0.08
    const mx = src.x + (dst.x - src.x) * t
    const my = src.y + (dst.y - src.y) * t
    msgGroup.append(svgEl(doc, 'line', { x1: src.x, y1: src.y, x2: mx, y2: my, class: 'inflight-line' }))
    msgGroup.append(svgEl(doc, 'circle', { cx: mx, cy: my, r: 4, class: 'inflight-dot' }))
    drawnMsgs += 1
  }
  svg.append(msgGroup)

  // 3. Nodes with distinct shapes/text badges per role (Leader, Follower, Down).
  const nodesGroup = svgEl(doc, 'g', { class: 'topo-nodes' })
  for (let i = 0; i < state.nodes.length; i++) {
    const n = state.nodes[i]
    const pos = layout.nodes[i]
    const roleClass = n.role.toLowerCase()
    const g = svgEl(doc, 'g', { class: `topo-node role-${roleClass}` })

    if (n.role === 'Leader') {
      g.append(svgEl(doc, 'circle', { cx: pos.x, cy: pos.y, r: 42, class: 'leader-halo' }))
    }
    g.append(svgEl(doc, 'circle', { cx: pos.x, cy: pos.y, r: 35, class: 'node-body' }))
    g.append(svgEl(doc, 'text', { x: pos.x, y: pos.y - 11, 'text-anchor': 'middle', class: 'node-id' }, `n${n.id} ${ROLE_BADGE[n.role] ?? n.role}`))
    g.append(svgEl(doc, 'text', { x: pos.x, y: pos.y + 6, 'text-anchor': 'middle', class: 'node-meta' }, `T${n.term} log ${n.logLen}`))
    g.append(svgEl(doc, 'text', { x: pos.x, y: pos.y + 21, 'text-anchor': 'middle', class: 'node-meta' }, `c${n.commit} ${n.diskBytes}B`))
    nodesGroup.append(g)
  }
  svg.append(nodesGroup)
  return svg
}

export function renderTimelineSvg(doc, timeline, cursor, onSeek) {
  const nodeCount = timeline.header.config.nodes
  const laneHeight = 42
  const topPad = 24
  const bottomPad = 20
  const width = 900
  const height = topPad + nodeCount * laneHeight + bottomPad
  const { leftPad, rightPad, markers } = extractTimelineMarkers(timeline.records, nodeCount, width)
  const usableWidth = width - leftPad - rightPad
  const maxIndex = Math.max(1, timeline.records.length - 1)
  const cursorX = leftPad + (cursor / maxIndex) * usableWidth

  const svg = svgEl(doc, 'svg', {
    class: 'timeline-svg',
    viewBox: `0 0 ${width} ${height}`,
    role: 'img',
    'aria-label': `Simulation timeline across ${nodeCount} nodes, cursor at record ${cursor} of ${maxIndex}`,
  })

  for (let n = 0; n < nodeCount; n++) {
    const y = topPad + n * laneHeight + laneHeight / 2
    svg.append(svgEl(doc, 'text', { x: 10, y: y + 4, class: 'lane-label' }, `n${n}`))
    svg.append(svgEl(doc, 'line', { x1: leftPad, y1: y, x2: width - rightPad, y2: y, class: 'lane-line' }))
  }

  const marksGroup = svgEl(doc, 'g', { class: 'timeline-marks' })
  for (const m of markers) {
    const y = topPad + m.lane * laneHeight + laneHeight / 2
    if (m.type === 'violation') {
      marksGroup.append(svgEl(doc, 'line', { x1: m.x, y1: topPad - 8, x2: m.x, y2: height - bottomPad + 4, class: 'mark-violation-line' }))
      marksGroup.append(svgEl(doc, 'rect', { x: m.x - 8, y: 2, width: 16, height: 16, class: 'mark-violation-box' }))
      marksGroup.append(svgEl(doc, 'text', { x: m.x, y: 14, 'text-anchor': 'middle', class: 'mark-violation-glyph' }, '!'))
    } else if (m.type === 'crash') {
      marksGroup.append(svgEl(doc, 'line', { x1: m.x, y1: y - 10, x2: m.x, y2: y + 10, class: 'mark-crash' }))
    } else if (m.type === 'boot') {
      marksGroup.append(svgEl(doc, 'circle', { cx: m.x, cy: y, r: 4, class: 'mark-boot' }))
    } else if (m.type === 'leader') {
      marksGroup.append(svgEl(doc, 'rect', { x: m.x - 3, y: y - 7, width: 6, height: 14, class: 'mark-leader' }))
    } else if (m.type === 'fault') {
      marksGroup.append(svgEl(doc, 'polygon', { points: `${m.x},${y - 5} ${m.x + 5},${y} ${m.x},${y + 5} ${m.x - 5},${y}`, class: 'mark-fault' }))
    }
  }
  svg.append(marksGroup)

  svg.append(svgEl(doc, 'line', { x1: cursorX, y1: 6, x2: cursorX, y2: height - 6, class: 'timeline-cursor' }))

  if (typeof onSeek === 'function') {
    svg.addEventListener('click', (event) => {
      const rect = svg.getBoundingClientRect()
      if (!rect.width) return
      const relX = ((event.clientX - rect.left) / rect.width) * width
      const frac = Math.max(0, Math.min(1, (relX - leftPad) / usableWidth))
      onSeek(Math.round(frac * maxIndex))
    })
  }
  return svg
}

export function renderRecordTable(doc, tbody, windowData, cursor, onSelect) {
  const fragment = doc.createDocumentFragment()
  for (const r of windowData.rows) {
    const tr = el(doc, 'tr', {
      'data-index': r.index,
      'aria-current': r.index === cursor ? 'true' : null,
      class: r.kind === RECORD_KIND.Violation ? 'row-violation' : null,
    })
    tr.append(
      el(doc, 'td', {}, r.index),
      el(doc, 'td', {}, r.time_us.toString(10)),
      el(doc, 'td', {}, r.node === NO_NODE ? '-' : `n${r.node}`),
      el(doc, 'td', {}, r.kindName),
      el(doc, 'td', {}, formatRecordOneLine(r)),
    )
    if (typeof onSelect === 'function') {
      tr.addEventListener('click', () => onSelect(r.index))
    }
    fragment.append(tr)
  }
  tbody.replaceChildren(fragment)
}
