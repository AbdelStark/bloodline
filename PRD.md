PRD: bloodline — Deterministic Simulation Testing Engine in Blood (v0.1)


Status: Draft (v0.1 MVP)
Language: Blood (pure Blood core, zero std.Unsafe) + Lean 4 (executable protocol & safety-invariant spec)
Targets: Native host and freestanding wasm32-unknown-unknown (including browser runtime)

1. Problem & Goal

Distributed systems, consensus protocols, and crash-recovery engines fail on rare combinations of packet reordering, asymmetric network partitions, clock drift, and torn disk writes before fsync. In most languages, testing those failures deterministically requires invasive dependency injection, custom async runtimes, or heavy syscall interception.
Goal: Build bloodline, a FoundationDB/TigerBeetle-style deterministic simulation testing (DST) engine and fault-injecting runtime in Blood. Because Blood models every source of nondeterminism (Net, Disk, Clock, Rng) as algebraic effects and tracks uncommitted resources as linear types, protocol code runs unchanged against both production handlers and a single-threaded discrete-event chaos simulator. Pair the core with a Lean 4 safety spec in spec/, a reproducible benchmark suite, and a GitHub Pages site deployed via CI featuring developer docs and an interactive cluster visualizer where any crash or split-brain trace reproduces identically from a shareable ?seed= URL. Because Blood is pre-alpha, v0.1 targets deterministic bug finding, protocol verification, and interactive education, not production cluster deployment.

2. Scope


In Scope (v0.1 MVP)

• Effect-based runtime boundary (Net, Disk, Clock, Rng):
	• Net effect for addressed message send/receive across simulated or live nodes.
	• Disk effect modeling buffered writes, explicit fsync barriers, and crash-consistent durable snapshots (separating volatile page-cache writes from synced blocks).
	• Clock effect providing virtual monotonic and wall-clock timestamps plus timer scheduling with configurable per-node skew and drift.
	• Rng effect driven by a seedable deterministic PRNG in simulation so an entire multi-node run collapses to a single 64-bit seed.
• Discrete-event chaos simulator (sim): Single-threaded priority-queue scheduler controlling message latency, drops, duplication, reordering, symmetric/asymmetric partitions, node crash/restart, clock jumps, and torn or reordered unsynced disk writes.
• Trace shrinker (shrink): Automated delta-debugging minimizer that takes a failing 64-bit seed and shrinks fault events (dropped packets, restarts, disk tears) into a minimal reproducible counterexample trace.
• Linear crash-safety tokens (Lease & WalBatch): Linear ownership for unflushed write-ahead log batches, held leader leases, and in-flight RPC frames so crash handlers must explicitly roll back, flush, or discard state instead of leaking half-committed mutations.
• Bundled showcase targets (examples):
	• A 3- and 5-node Raft-style replicated state machine (including a toggleable classic bug mode that triggers split-brain or stale-write loss on demand).
	• An integration harness exercising sanguine's VeinState effect under crash/restart cycles to verify automatic fallback to stateless SHRINCS signing when persisted index state is lost or torn.
• Lean 4 formal spec & agentic guardrails (spec/): Executable Lean 4 state-machine model of the simulator schedule, crash-consistent disk model (unsynced vs. synced sectors), and Raft consensus transitions; proved safety invariants with zero sorry; golden event-log emission; and differential replay against Blood.
• Performance benchmarks (bench/): Reproducible simulated events/sec, simulated-hours per wall-second, peak memory per simulated node, shrink time on seeded bugs, and gzipped bloodline.wasm bundle size exported as versioned JSON snapshots.
• Landing page, dev docs & shareable-seed browser visualizer (site/): Static site built and deployed to GitHub Pages via CI containing:
	• A landing page explaining effect-driven DST, linear crash recovery, proof status, and latest CI benchmark throughput.
	• Developer docs covering effect handler authoring (Net, Disk, Clock, Rng), fault profile configuration, trace shrinking, Lean 4 invariant checks, and wiring external Blood libraries (sanguine, bloodtorch).
	• An interactive browser visualizer running compiled bloodline.wasm inside a Web Worker with a 3- or 5-node topology diagram, timeline scrubber, chaos sliders (packet drop %, reorder window, clock skew, disk tear rate), bug-injection toggle, and shareable ?seed=<u64>&chaos=<cfg> URLs that replay the exact execution byte-for-byte.

Out of Scope (v0.1)

• Real kernel io_uring, eBPF, or TCP/UDP socket production drivers (v0.1 ships simulation handlers and minimal loopback smoke adapters).
• Multi-threaded parallel seed exploration inside the browser tab (native CLI runs parallel worker seeds; the browser replays and steps one seed inside a Web Worker).
• Byzantine (arbitrary malicious actor) fault models — v0.1 focuses on crash-recovery, network, clock, and storage faults.
• In-browser compilation of user-edited Blood code.

3. Functional Requirements

1. Bit-exact seed determinism: Running the same binary, protocol code, fault profile, and 64-bit seed must produce an identical event log, disk image, and invariant verdict across repeated runs on both native and wasm32-unknown-unknown.
2. Effect purity: Protocol code under test must declare its exact side effects (/ {Net, Disk, Clock, Rng} or subset); no ambient OS clock, filesystem, socket, or global PRNG access is permitted inside sim or examples.
3. Crash-consistent disk semantics: On node crash, all bytes written after the last completed Disk.fsync may be kept, dropped, reordered at sector granularity, or torn according to the fault schedule; bytes committed before Disk.fsync must remain intact.
4. Linear resource cleanup on crash: Uncommitted WalBatch and Lease values must be linear so abrupt crash transitions route every live token through explicit rollback/discard paths verified by negative compile tests.
5. Online invariant monitors: Every simulation step evaluates pluggable safety checkers (Raft election safety: at most one leader per term; log matching; acknowledged-write durability; and sanguine zero stateful-index reuse across restarts), halting immediately with the failing seed and event index on violation.
6. Zero-unsafe core: The scheduler, fault injectors, disk model, trace shrinker, and example protocols must compile cleanly without std.Unsafe or C FFI bindings.
7. Lean 4 proof & differential parity: spec/ must build via lake build with zero sorry placeholders and prove:
	• Every post-crash disk state preserves all prefix writes committed before the most recent fsync.
	• The reference consensus model satisfies election safety (at most one leader per term) and log matching across arbitrary message drops, duplicates, reorderings, and node restarts.
	• VeinState recovery never emits a previously used stateful signing index after any disk tear or rollback.
8. Agentic change isolation: spec/ is locked read-only during Blood scheduler or data-structure optimization passes; every change to Blood code must match Lean 4 event logs byte-for-byte on shared seed traces and differential schedule fuzzing.
9. Reproducible benchmarks & CI Pages deployment: bench/ must emit versioned JSON with fixed topology sizes, fault profiles, and event budgets; GitHub Actions must build and publish site/ to GitHub Pages only after proof, determinism, shrinker, and wasm32-unknown-unknown gates pass.

4. Module Layout

• spec/ — Lean 4 executable discrete-event scheduler, crash-disk model, consensus/recovery safety proofs, and deterministic trace emitter.
• effects — Core Net, Disk, Clock, and Rng effect signatures plus linear Lease and WalBatch token types.
• sim — Deterministic priority-queue scheduler, deterministic PRNG, fault profiles (network partitions, skew, torn writes), and event-log recorder.
• check — Online safety and linearizability history monitors (election safety, log matching, acknowledged-write durability, monotonic index checks).
• shrink — Automated counterexample minimizer producing reduced fault timelines for failing seeds.
• examples — 3- and 5-node Raft-style KV cluster (with toggleable classic bugs) and sanguine VeinState crash-recovery harness.
• cli — bloodline run, bloodline replay --seed <u64>, and bloodline shrink --seed <u64> commands.
• bench — Native and wasm32-unknown-unknown event-throughput, memory, shrink-latency, and .wasm size benchmarks with JSON output.
• site — GitHub Pages landing page, developer docs, benchmark charts, and shareable ?seed= Web Worker cluster visualizer running bloodline.wasm.

5. Acceptance Criteria & Milestones

1. M1 — Lean 4 Spec & Safety Proofs: spec/ builds under lake build with zero sorry, proves fsync prefix durability, Raft election safety/log matching, and monotonic VeinState recovery, and emits deterministic event traces.
2. M2 — Effects, Scheduler & Linear Crash Tokens: effects and sim pass native-vs-wasm32-unknown-unknown bit-exact replay tests and negative compile tests confirming unconsumed WalBatch and Lease values fail compilation.
3. M3 — Online Checkers, Shrinker & Bug Detection: check and shrink deterministically catch and shrink planted split-brain and lost-write bugs in examples within fixed event budgets while passing 100,000 fault-injected seeds on the fixed implementation.
4. M4 — Cross-Library Crash Integration: The sanguine crash-recovery harness passes 50,000 simulated crash/tear schedules without ever reusing a stateful signing index, matching spec/ event traces byte-for-byte.
5. M5 — Benchmarks, Docs & Shareable Browser Visualizer: bench/ publishes versioned native and Wasm JSON metrics, and CI deploys site/ to GitHub Pages where opening a shared ?seed= link reproduces the exact cluster timeline and invariant failure in bloodline.wasm.

6. Key Risks & Mitigations

• Native vs. Wasm determinism divergence: Differences in integer width, map iteration order, or float math can break cross-platform seed replay. Mitigation: Forbid floats and hash-randomized map iteration inside sim and check, use explicit fixed-width integers (u64, i64), and assert identical trace hashes between native and wasm32-unknown-unknown in CI.
• Slow shrinking on long histories: Naive event removal can stall when a bug triggers after tens of thousands of ticks. Mitigation: Group faults by epoch/partition window first before single-event binary delta debugging, and enforce a configurable shrink step budget.
• URL state bloat for shareable links: Encoding full fault traces in query parameters breaks link sharing. Mitigation: Encode only the 64-bit seed, schema version, protocol toggle, and compact chaos parameters in ?seed=...&chaos=..., regenerating the full trace deterministically inside bloodline.wasm.
• Noisy CI benchmark runners: Shared GitHub-hosted runners fluctuate in CPU speed. Mitigation: Record runner metadata alongside JSON outputs, report median and IQR across repeated runs, and keep hard CI gating on determinism, proofs, and .wasm size while surfacing throughput regressions as warnings.