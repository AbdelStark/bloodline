// Interactive /play/ visualizer controller (RFC-0014#page).
// Uses zero innerHTML; updates DOM exclusively via textContent and DOM/SVG nodes.

import { PROTOCOL, encodeConfig, makeProfile } from './config.js'
import { decodeLog } from './log.js'
import { buildTimeline } from './reducer.js'
import { formatShareLink, parseShareLink } from './url.js'
import { SimulationClient } from './client.js'
import { buildCliCommand } from './worker.js'
import { computeRecordWindow, renderRecordTable, renderTimelineSvg, renderTopologySvg } from './views.js'

const $ = (id) => document.getElementById(id)

function bootVisualizer() {
  const root = $('play-app')
  if (!root) return

  const statusEl = $('play-status')
  const confirmBox = $('play-confirm')
  const confirmBtn = $('play-confirm-btn')
  const confirmText = $('play-confirm-text')
  const topoContainer = $('play-topology')
  const timelineContainer = $('play-timeline')
  const scrubber = $('play-scrubber')
  const cursorLabel = $('play-cursor-label')
  const playBtn = $('play-toggle')
  const backBtn = $('play-back')
  const forwardBtn = $('play-forward')
  const jumpViolationBtn = $('play-jump-violation')
  const kindFilterEl = $('play-filter-kind')
  const nodeFilterEl = $('play-filter-node')
  const recordBody = $('play-records')
  const verdictEl = $('play-verdict')
  const hashEl = $('play-hash')
  const cliEl = $('play-cli')
  const copyLinkBtn = $('play-copy-link')

  if (typeof WebAssembly === 'undefined' || typeof Worker === 'undefined') {
    statusEl.textContent = 'This browser lacks WebAssembly or Web Worker support. Run locally: bloodline replay --protocol raft --seed 118 --profile storm --bug ack-before-fsync'
    return
  }

  const client = new SimulationClient()
  const reducedMotion = window.matchMedia?.('(prefers-reduced-motion: reduce)')?.matches ?? false

  let activeTimeline = null
  let activeSeed = 118n
  let activeConfig = { ...makeProfile(PROTOCOL.RAFT, 'storm'), bug: 2, max_events: 5000 }
  let activeCursor = 0
  let playTimer = null
  let pendingConfirm = null

  function setStatus(text, isError = false) {
    statusEl.textContent = text
    statusEl.dataset.state = isError ? 'error' : 'ok'
  }

  function stopPlayback() {
    if (playTimer !== null) {
      clearInterval(playTimer)
      playTimer = null
    }
    playBtn.textContent = 'Play'
    playBtn.setAttribute('aria-pressed', 'false')
  }

  function renderAt(index) {
    if (!activeTimeline) return
    const maxIndex = activeTimeline.records.length - 1
    activeCursor = Math.max(0, Math.min(maxIndex, index))
    scrubber.value = String(activeCursor)
    const state = activeTimeline.stateAt(activeCursor)
    cursorLabel.textContent = `Record ${activeCursor} / ${maxIndex} (${state.timeUs.toString(10)} us)`

    topoContainer.replaceChildren(renderTopologySvg(document, state))
    timelineContainer.replaceChildren(renderTimelineSvg(document, activeTimeline, activeCursor, (idx) => {
      stopPlayback()
      renderAt(idx)
    }))

    const win = computeRecordWindow(activeTimeline.records, activeCursor, {
      radius: 12,
      kindFilter: kindFilterEl.value,
      nodeFilter: nodeFilterEl.value,
    })
    renderRecordTable(document, recordBody, win, activeCursor, (idx) => {
      stopPlayback()
      renderAt(idx)
    })
  }

  function populateNodeFilter(nodeCount) {
    const frag = document.createDocumentFragment()
    const allOpt = document.createElement('option')
    allOpt.value = 'all'
    allOpt.textContent = 'All nodes'
    frag.append(allOpt)
    for (let i = 0; i < nodeCount; i++) {
      const opt = document.createElement('option')
      opt.value = String(i)
      opt.textContent = `n${i}`
      frag.append(opt)
    }
    nodeFilterEl.replaceChildren(frag)
  }

  async function runSimulation(seed, config, { confirmed = false, initialCursor = null } = {}) {
    stopPlayback()
    confirmBox.hidden = true
    pendingConfirm = null
    activeSeed = seed
    activeConfig = config
    setStatus(`Running seed ${seed.toString(10)}...`)

    const cfgBytes = encodeConfig(config)
    const res = await client.run({ seed, config: cfgBytes, confirmed })

    if (!res.ok) {
      if (res.error === 'cancelled') return
      if (res.needsConfirmation) {
        pendingConfirm = { seed, config, initialCursor }
        confirmText.textContent = `${res.detail}. Equivalent CLI: ${res.cliCommand}`
        confirmBox.hidden = false
        setStatus('Confirmation required for high event budget.')
        return
      }
      setStatus(`Simulation failed (${res.error}): ${res.detail}`, true)
      if (res.cliCommand) cliEl.textContent = res.cliCommand
      return
    }

    const decoded = decodeLog(res.log)
    const timeline = buildTimeline(decoded)
    activeTimeline = timeline

    scrubber.min = '0'
    scrubber.max = String(timeline.records.length - 1)
    populateNodeFilter(config.nodes)

    const violation = timeline.finalState.violation
    verdictEl.textContent = violation
      ? `Violation: ${violation.kindName} at event #${violation.index} (node n${violation.node})`
      : `Pass (${timeline.finalState.endReason}, ${timeline.records.length} records)`
    hashEl.textContent = `${res.hash} (${Math.round(res.elapsedMs)} ms)`
    cliEl.textContent = buildCliCommand(seed, config)

    jumpViolationBtn.disabled = !violation
    const targetCursor = initialCursor !== null
      ? initialCursor
      : violation
        ? violation.index
        : timeline.records.length - 1

    setStatus(`Completed ${timeline.records.length} records in ${Math.round(res.elapsedMs)} ms.`)
    renderAt(targetCursor)
  }

  confirmBtn.addEventListener('click', () => {
    if (!pendingConfirm) return
    const { seed, config, initialCursor } = pendingConfirm
    runSimulation(seed, config, { confirmed: true, initialCursor })
  })

  scrubber.addEventListener('input', () => {
    stopPlayback()
    renderAt(Number(scrubber.value))
  })

  backBtn.addEventListener('click', () => {
    stopPlayback()
    renderAt(activeCursor - 1)
  })

  forwardBtn.addEventListener('click', () => {
    stopPlayback()
    renderAt(activeCursor + 1)
  })

  jumpViolationBtn.addEventListener('click', () => {
    if (!activeTimeline?.finalState.violation) return
    stopPlayback()
    renderAt(activeTimeline.finalState.violation.index)
  })

  playBtn.addEventListener('click', () => {
    if (!activeTimeline) return
    if (playTimer !== null) {
      stopPlayback()
      return
    }
    const maxIndex = activeTimeline.records.length - 1
    if (activeCursor >= maxIndex) activeCursor = 0
    playBtn.textContent = 'Pause'
    playBtn.setAttribute('aria-pressed', 'true')
    const step = reducedMotion ? 10 : 1
    const intervalMs = reducedMotion ? 250 : 60
    playTimer = setInterval(() => {
      if (!activeTimeline || activeCursor >= activeTimeline.records.length - 1) {
        stopPlayback()
        return
      }
      renderAt(activeCursor + step)
    }, intervalMs)
  })

  kindFilterEl.addEventListener('change', () => renderAt(activeCursor))
  nodeFilterEl.addEventListener('change', () => renderAt(activeCursor))

  copyLinkBtn.addEventListener('click', async () => {
    const base = `${window.location.origin}${window.location.pathname}`
    const link = formatShareLink({ seed: activeSeed, config: activeConfig, cursor: activeCursor, baseUrl: base })
    try {
      await navigator.clipboard.writeText(link)
      setStatus('Share link copied to clipboard.')
    } catch {
      setStatus(`Share link: ${link}`)
    }
  })

  document.addEventListener('keydown', (event) => {
    if (!activeTimeline) return
    const tag = event.target?.tagName
    if (tag === 'INPUT' || tag === 'SELECT' || tag === 'TEXTAREA' || tag === 'BUTTON') return
    if (event.key === 'ArrowLeft') {
      event.preventDefault()
      stopPlayback()
      renderAt(activeCursor - 1)
    } else if (event.key === 'ArrowRight') {
      event.preventDefault()
      stopPlayback()
      renderAt(activeCursor + 1)
    } else if (event.key === ' ') {
      event.preventDefault()
      playBtn.click()
    }
  })

  // Parse share link if query/hash parameters exist; otherwise run the default Raft storm bug demo.
  const hasParams = window.location.search.length > 1 || window.location.hash.length > 1
  if (hasParams) {
    try {
      const parsed = parseShareLink(window.location.href)
      runSimulation(parsed.seed, parsed.config, { initialCursor: parsed.cursor })
    } catch (err) {
      setStatus(`Invalid share link: ${err instanceof Error ? err.message : String(err)}`, true)
    }
  } else {
    runSimulation(activeSeed, activeConfig)
  }
}

if (typeof document !== 'undefined') {
  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', bootVisualizer)
  } else {
    bootVisualizer()
  }
}
