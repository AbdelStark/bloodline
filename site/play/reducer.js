// Pure, DOM-free cluster state reducer with periodic snapshots (RFC-0014#page).
// Computes state(i) from the nearest snapshot (default every 1,000 records) in <= 1,000 steps.

import { END_REASON_NAME, NO_NODE, RECORD_KIND } from './log.js'

export const DEFAULT_SNAPSHOT_INTERVAL = 1_000

export const FAULT_NAME = Object.freeze({
  1: 'Drop',
  2: 'Duplicate',
  3: 'Reorder',
  4: 'Partition',
  5: 'Crash',
  6: 'ClockJump',
  7: 'SectorLose',
  8: 'SectorTear',
  9: 'Rollback',
  10: 'Drift',
})

export const VIOLATION_NAME = Object.freeze({
  1: 'TwoLeaders',
  2: 'LogMismatch',
  3: 'CommitDivergence',
  4: 'CommittedEntryLost',
  5: 'StaleRead',
  6: 'OrderViolation',
  7: 'IndexReused',
  15: 'MalformedObservation',
})

export function initialState(header) {
  const nodeCount = header.config.nodes
  const nodes = new Array(nodeCount)
  for (let id = 0; id < nodeCount; id++) {
    nodes[id] = {
      id,
      up: false,
      incarnation: 0,
      role: 'Down',
      term: 0,
      logLen: 0,
      commit: 0,
      applied: 0,
      readsServed: 0,
      diskBytes: 0,
      pendingWrites: 0,
      lastFault: null,
    }
  }
  return {
    cursor: -1,
    timeUs: 0n,
    epoch: 0,
    blockedMask: 0n,
    nodes,
    inFlight: new Map(),
    faultCounts: {},
    violation: null,
    endReason: null,
    steps: 0n,
  }
}

export function cloneState(state) {
  const nodes = new Array(state.nodes.length)
  for (let i = 0; i < state.nodes.length; i++) {
    nodes[i] = { ...state.nodes[i] }
  }
  const inFlight = new Map()
  for (const [k, v] of state.inFlight) {
    inFlight.set(k, { ...v })
  }
  return {
    cursor: state.cursor,
    timeUs: state.timeUs,
    epoch: state.epoch,
    blockedMask: state.blockedMask,
    nodes,
    inFlight,
    faultCounts: { ...state.faultCounts },
    violation: state.violation ? { ...state.violation } : null,
    endReason: state.endReason,
    steps: state.steps,
  }
}

export function applyRecord(state, record) {
  state.cursor = record.index
  state.timeUs = record.time_us
  const node = record.node !== NO_NODE && record.node < state.nodes.length
    ? state.nodes[record.node]
    : null

  switch (record.kind) {
    case RECORD_KIND.Epoch:
      state.epoch = Number(record.a)
      state.blockedMask = record.b
      break

    case RECORD_KIND.Boot:
      if (node) {
        node.up = true
        node.incarnation = record.aux
        node.role = 'Follower'
      }
      break

    case RECORD_KIND.Crash:
      if (node) {
        node.up = false
        node.role = 'Down'
        node.pendingWrites = 0
      }
      break

    case RECORD_KIND.Send: {
      const key = record.a.toString(10)
      state.inFlight.set(key, {
        id: record.a,
        from: record.node,
        to: record.peer,
        length: record.aux,
        sentAtUs: record.time_us,
        digest: record.b,
      })
      break
    }

    case RECORD_KIND.Blocked:
    case RECORD_KIND.Deliver:
    case RECORD_KIND.Discard:
      state.inFlight.delete(record.a.toString(10))
      break

    case RECORD_KIND.Write:
      if (node) {
        node.pendingWrites += 1
      }
      break

    case RECORD_KIND.Fsync:
      if (node) {
        node.diskBytes = Number(record.a)
        node.pendingWrites = 0
      }
      break

    case RECORD_KIND.DiskImage:
      if (node) {
        node.diskBytes = Number(record.a)
      }
      break

    case RECORD_KIND.Fault: {
      const name = FAULT_NAME[record.tag] ?? `Fault(${record.tag})`
      state.faultCounts[name] = (state.faultCounts[name] ?? 0) + 1
      if (node) {
        node.lastFault = name
      }
      if (record.tag === 1) {
        state.inFlight.delete(record.a.toString(10))
      } else if (record.tag === 4) {
        state.blockedMask = record.b
      }
      break
    }

    case RECORD_KIND.Observe:
      if (node) {
        switch (record.tag) {
          case 1: // LeaderElected
            node.role = 'Leader'
            node.term = record.aux
            break
          case 2: // StepDown
            node.role = 'Follower'
            if (record.aux > node.term) node.term = record.aux
            break
          case 3: // EntryAppended
            node.logLen = Number(record.a)
            if (record.aux > node.term) node.term = record.aux
            break
          case 4: // LogTruncated
            node.logLen = Math.max(0, Number(record.a) - 1)
            break
          case 5: // EntryCommitted
            if (Number(record.a) > node.commit) node.commit = Number(record.a)
            break
          case 6: // RequestAcked
            node.applied += 1
            break
          case 7: // ReadServed
            node.readsServed += 1
            break
          case 8: // IndexIssued (Vein)
            if (Number(record.a) + 1 > node.logLen) node.logLen = Number(record.a) + 1
            break
          case 9: // Recovered (Vein)
            node.logLen = Number(record.a)
            break
          default:
            break
        }
      }
      break

    case RECORD_KIND.Violation:
      if (!state.violation) {
        state.violation = {
          index: record.index,
          timeUs: record.time_us,
          node: record.node,
          kind: record.tag,
          kindName: VIOLATION_NAME[record.tag] ?? `Violation(${record.tag})`,
          aux: record.aux,
          a: record.a,
          b: record.b,
        }
      }
      break

    case RECORD_KIND.End:
      state.endReason = END_REASON_NAME[record.tag] ?? `End(${record.tag})`
      state.steps = record.a
      break

    default:
      break
  }

  return state
}

export function reduceTo(header, records, cursor) {
  if (!Number.isInteger(cursor) || cursor < 0 || cursor >= records.length) {
    throw new RangeError(`cursor ${cursor} out of bounds [0, ${records.length - 1}]`)
  }
  const state = initialState(header)
  for (let i = 0; i <= cursor; i++) {
    applyRecord(state, records[i])
  }
  return state
}

export function blockedLinks(blockedMask, nodeCount) {
  const links = []
  for (let src = 0; src < nodeCount; src++) {
    for (let dst = 0; dst < nodeCount; dst++) {
      if (src === dst) continue
      const bit = BigInt(src * 8 + dst)
      if (((blockedMask >> bit) & 1n) === 1n) {
        links.push({ from: src, to: dst })
      }
    }
  }
  return links
}

export function buildTimeline(decoded, { snapshotInterval = DEFAULT_SNAPSHOT_INTERVAL } = {}) {
  if (!Number.isInteger(snapshotInterval) || snapshotInterval < 1) {
    throw new RangeError(`snapshotInterval must be a positive integer, got ${snapshotInterval}`)
  }
  const { header, records } = decoded
  const snapshots = []
  const state = initialState(header)
  for (let i = 0; i < records.length; i++) {
    applyRecord(state, records[i])
    if (i % snapshotInterval === 0) {
      snapshots.push(cloneState(state))
    }
  }
  const finalState = cloneState(state)

  function stateAt(cursor) {
    if (!Number.isInteger(cursor) || cursor < 0 || cursor >= records.length) {
      throw new RangeError(`cursor ${cursor} out of bounds [0, ${records.length - 1}]`)
    }
    const snapIdx = Math.floor(cursor / snapshotInterval)
    const baseIndex = snapIdx * snapshotInterval
    const st = cloneState(snapshots[snapIdx])
    for (let i = baseIndex + 1; i <= cursor; i++) {
      applyRecord(st, records[i])
    }
    return st
  }

  return {
    header,
    records,
    snapshotInterval,
    snapshotCount: snapshots.length,
    finalState,
    stateAt,
  }
}
