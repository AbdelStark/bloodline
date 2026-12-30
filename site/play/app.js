// Interactive /play/ visualizer controller with chaos controls and live share links (RFC-0014#page).
// Uses zero innerHTML; updates DOM exclusively via textContent and DOM/SVG nodes.

import { PROTOCOL, encodeConfig, makeProfile } from './config.js'
import { decodeLog } from './log.js'
import { buildTimeline } from './reducer.js'
import { formatShareLink, parseSeed, parseShareLink } from './url.js'
import { SimulationClient } from './client.js'
import { computeRecordWindow, renderRecordTable, renderTimelineSvg, renderTopologySvg } from './views.js'
import {
  ADVANCED_FIELDS,
  PRIMARY_SLIDERS,
  applyFieldChange,
  applyProfilePreset,
  applyProtocolChange,
  bugOptionsForProtocol,
  formatCliReplayCommand,
  formatSliderValue,
  nextSeed,
  nodeOptionsForProtocol,
} from './controls.js'

const $ = (id) => document.getElementById(id)

function randomU64Seed() {
  if (typeof crypto !== 'undefined' && typeof crypto.getRandomValues === 'function') {
    const buf = new BigUint64Array(1)
    crypto.getRandomValues(buf)
    return buf[0]
  }
  return BigInt(Math.floor(Math.random() * 1_000_000))
}

function bootVisualizer() {
  const root = $('play-app')
  if (!root) return

  const form = $('play-controls')
  const seedInput = $('ctrl-seed')
  const seedNextBtn = $('ctrl-seed-next')
  const seedRandBtn = $('ctrl-seed-random')
  const protoSelect = $('ctrl-protocol')
  const nodesSelect = $('ctrl-nodes')
  const bugSelect = $('ctrl-bug')
  const slidersBox = $('play-sliders')
  const advancedBox = $('play-advanced')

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
  let debounceTimer = null
  let pendingConfirm = null

  const sliderInputs = new Map()
  const sliderOutputs = new Map()
  const advancedInputs = new Map()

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

  function syncUrl(includeCursor = false) {
    try {
      const link = formatShareLink({
        seed: activeSeed,
        config: activeConfig,
        cursor: includeCursor ? activeCursor : null,
      })
      window.history.replaceState(null, '', link)
    } catch {
      // Ignore history errors in restricted frames.
    }
  }

  function populateSelect(selectEl, options, selectedValue) {
    const frag = document.createDocumentFragment()
    for (const optDef of options) {
      const opt = document.createElement('option')
      opt.value = String(optDef.value)
      opt.textContent = String(optDef.label)
      if (optDef.value === selectedValue) opt.selected = true
      frag.append(opt)
    }
    selectEl.replaceChildren(frag)
  }

  function buildSliderControls() {
    const frag = document.createDocumentFragment()
    for (const spec of PRIMARY_SLIDERS) {
      const item = document.createElement('div')
      item.className = 'play-slider-item'
      const head = document.createElement('div')
      head.className = 'play-slider-head'
      const id = `ctrl-${spec.field}`
      const label = document.createElement('label')
      label.setAttribute('for', id)
      label.textContent = spec.label
      const out = document.createElement('output')
      out.setAttribute('for', id)
      head.append(label, out)

      const input = document.createElement('input')
      input.type = 'range'
      input.id = id
      input.min = String(spec.min)
      input.max = String(spec.max)
      input.step = String(spec.step)
      input.addEventListener('input', () => {
        try {
          activeConfig = applyFieldChange(activeConfig, spec.field, input.value)
          out.textContent = formatSliderValue(activeConfig[spec.field], spec.unit)
          syncUrl(false)
          scheduleRun()
        } catch (err) {
          setStatus(`Invalid ${spec.label}: ${err instanceof Error ? err.message : String(err)}`, true)
        }
      })

      sliderInputs.set(spec.field, input)
      sliderOutputs.set(spec.field, out)
      item.append(head, input)
      frag.append(item)
    }
    slidersBox.replaceChildren(frag)
  }

  function buildAdvancedControls() {
    const frag = document.createDocumentFragment()
    for (const spec of ADVANCED_FIELDS) {
      const id = `ctrl-${spec.field}`
      const label = document.createElement('label')
      label.setAttribute('for', id)
      label.textContent = spec.label
      const input = document.createElement('input')
      input.type = 'number'
      input.id = id
      input.min = String(spec.min)
      input.max = String(spec.max)
      input.step = String(spec.step)
      input.addEventListener('change', () => {
        try {
          activeConfig = applyFieldChange(activeConfig, spec.field, input.value)
          syncControlsFromState()
          syncUrl(false)
          runSimulation(activeSeed, activeConfig)
        } catch (err) {
          setStatus(`Invalid ${spec.label}: ${err instanceof Error ? err.message : String(err)}`, true)
        }
      })
      advancedInputs.set(spec.field, input)
      label.append(input)
      frag.append(label)
    }
    advancedBox.replaceChildren(frag)
  }

  function syncControlsFromState() {
    seedInput.value = activeSeed.toString(10)
    protoSelect.value = String(activeConfig.protocol)
    populateSelect(
      nodesSelect,
      nodeOptionsForProtocol(activeConfig.protocol).map((n) => ({ value: n, label: String(n) })),
      activeConfig.nodes,
    )
    populateSelect(bugSelect, bugOptionsForProtocol(activeConfig.protocol), activeConfig.bug)

    for (const spec of PRIMARY_SLIDERS) {
      const input = sliderInputs.get(spec.field)
      const out = sliderOutputs.get(spec.field)
      const val = activeConfig[spec.field]
      input.value = String(Math.min(spec.max, Math.max(spec.min, val)))
      input.disabled = spec.field === 'rollback_ppm' && activeConfig.protocol === PROTOCOL.RAFT
      out.textContent = formatSliderValue(val, spec.unit)
    }

    for (const spec of ADVANCED_FIELDS) {
      const input = advancedInputs.get(spec.field)
      input.value = String(activeConfig[spec.field])
    }
  }

  function scheduleRun() {
    if (debounceTimer !== null) clearTimeout(debounceTimer)
    debounceTimer = setTimeout(() => {
      debounceTimer = null
      runSimulation(activeSeed, activeConfig)
    }, 150)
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
    syncControlsFromState()
    cliEl.textContent = formatCliReplayCommand(seed, config)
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
    cliEl.textContent = formatCliReplayCommand(seed, config)

    jumpViolationBtn.disabled = !violation
    const targetCursor = initialCursor !== null
      ? initialCursor
      : violation
        ? violation.index
        : timeline.records.length - 1

    setStatus(`Completed ${timeline.records.length} records in ${Math.round(res.elapsedMs)} ms.`)
    renderAt(targetCursor)
  }

  buildSliderControls()
  buildAdvancedControls()

  form.addEventListener('submit', (event) => {
    event.preventDefault()
    try {
      activeSeed = parseSeed(seedInput.value.trim())
      syncUrl(false)
      runSimulation(activeSeed, activeConfig)
    } catch (err) {
      setStatus(`Invalid seed: ${err instanceof Error ? err.message : String(err)}`, true)
    }
  })

  seedNextBtn.addEventListener('click', () => {
    activeSeed = nextSeed(activeSeed)
    syncUrl(false)
    runSimulation(activeSeed, activeConfig)
  })

  seedRandBtn.addEventListener('click', () => {
    activeSeed = randomU64Seed()
    syncUrl(false)
    runSimulation(activeSeed, activeConfig)
  })

  protoSelect.addEventListener('change', () => {
    activeConfig = applyProtocolChange(activeConfig, Number(protoSelect.value))
    syncUrl(false)
    runSimulation(activeSeed, activeConfig)
  })

  nodesSelect.addEventListener('change', () => {
    activeConfig = applyFieldChange(activeConfig, 'nodes', nodesSelect.value)
    syncUrl(false)
    runSimulation(activeSeed, activeConfig)
  })

  bugSelect.addEventListener('change', () => {
    activeConfig = applyFieldChange(activeConfig, 'bug', bugSelect.value)
    syncUrl(false)
    runSimulation(activeSeed, activeConfig)
  })

  for (const btn of form.querySelectorAll('[data-profile]')) {
    btn.addEventListener('click', () => {
      activeConfig = applyProfilePreset(activeConfig, btn.dataset.profile)
      syncUrl(false)
      runSimulation(activeSeed, activeConfig)
    })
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

  const hasParams = window.location.search.length > 1 || window.location.hash.length > 1
  if (hasParams) {
    try {
      const parsed = parseShareLink(window.location.href)
      runSimulation(parsed.seed, parsed.config, { initialCursor: parsed.cursor })
    } catch (err) {
      syncControlsFromState()
      setStatus(`Invalid share link: ${err instanceof Error ? err.message : String(err)}`, true)
    }
  } else {
    syncUrl(false)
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
