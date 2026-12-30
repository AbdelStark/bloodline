# RFC-0014: WebAssembly module and browser visualizer

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: v0.1 M5

## Summary

`bloodline.wasm` is a freestanding module with no imports. Its main export runs one simulation and writes the complete event log into a caller-supplied buffer. The browser calls it in a Web Worker and draws everything, including scrubbing, from the log. The module keeps no state between calls.

## Motivation

PRD section 2 asks for a visualizer that runs the compiled module in a Web Worker, with a topology view, timeline scrubber, chaos sliders, a bug toggle and share links that replay exactly. M5 requires a shared link to reproduce the same timeline and violation.

## Goals

- The bytes the page displays are the bytes the CLI produces.
- The interface stays responsive during a run.
- A share link opened in a current browser reproduces the timeline with no server.

## Non-Goals

- Shrinking, or exploring several seeds, in the browser.
- Editing protocol code.
- Showing shrunk plans.

## Proposed Design

### Module interface

```blood
/// ABI version. Currently 1.
@export("bl_abi_version") pub fn bl_abi_version() -> u32

/// Writes the 80-byte encoding of a named profile. Same status convention as bl_run.
@export("bl_profile")
pub fn bl_profile(protocol: u32, profile: u32, mut out: [u8]) -> u64

/// Runs `cfg` with `seed` and writes the log to `out`.
@export("bl_run")
pub fn bl_run(seed: u64, cfg: [u8], mut out: [u8]) -> u64
```

The result packs `status << 32 | length`:

| Status | Meaning | Length |
|---|---|---|
| 0 | Output written | bytes written |
| 1 | Invalid input or config | byte offset of the offending field (or `0` for an unknown `profile`) |
| 2 | Buffer too small; nothing usable written | bytes needed |

For `bl_profile`, `protocol` uses the [RFC-0006](RFC-0006-event-log-and-config-codec.md#config-version-1-80-bytes) codes (`1` Raft, `2` Vein, `3` Echo) and `profile` uses `0` for `calm`, `1` for `default`, and `2` for `storm`. It writes the 80-byte encoding of that [named profile](RFC-0006-event-log-and-config-codec.md#named-profiles) with `bug = 0` and the protocol's default node count (`3` for Raft and Echo, `1` for Vein). An unknown `protocol` returns status `1` with length `1`; an unknown `profile` returns status `1` with length `0`; a buffer shorter than 80 bytes returns status `2` with length `80`.

`[u8]` and `mut [u8]` cross the boundary as pointer and length. The host allocates with the module's `blood_alloc` and `blood_free`. A prototype on the pinned toolchain confirmed this shape: the module has no imports, exports memory, and produces the same results as the native build on a crash-injecting run. Its size was 32,787 bytes gzipped, without the Raft example.

After a trap the runtime refuses re-entry, so the worker discards the instance and creates a new one.

Built with `blood build <package> --target wasm32-unknown-unknown --emit cdylib`, which needs a Clang with the wasm32 backend and `wasm-ld`.

### Worker protocol

```ts
type Request  = { id: number; seed: bigint; config: Uint8Array };
type Response =
  | { id: number; ok: true; log: ArrayBuffer; hash: string; elapsedMs: number }
  | { id: number; ok: false; error: "config" | "trap" | "memory"; detail: string };
```

The worker starts with a 4 MiB buffer and retries once with the exact size on status 2. The log is copied out of module memory and transferred, not cloned. A newer request replaces a queued one. A running simulation cannot be interrupted, so the page terminates the worker and starts a new one if a run exceeds 10 seconds.

### Limits in the page

`max_events` is capped at 200,000 for the sliders. A link may carry up to 1,000,000; above 200,000 the page asks before running. Larger values are refused with the equivalent CLI command.

### Page

State is a reduction over records. `state(i)` is computed from the nearest snapshot, taken every 1,000 records, so scrubbing costs at most 1,000 record applications.

| Element | Content |
|---|---|
| Topology | SVG: 3 or 5 nodes with role, term, up or down, log and commit length; messages in flight; blocked links |
| Timeline | One lane per node; marks for boots, crashes, elections, faults; the violation; a scrubber |
| Record table | Decoded records around the cursor |
| Controls | Seed, protocol, nodes, bug, profile, and sliders for drop, reorder window, clock drift and tear rate, with the remaining fields under "advanced" |
| Result | Verdict, violating event index, trace hash, engine version, CLI command, copy-link button |

Changing a control updates the URL with `history.replaceState`. Loading a URL with parameters runs it at once.

Accessibility: every control is a native form element with a label; the scrubber is an `input type=range`; roles and faults differ in shape or text as well as colour; motion respects `prefers-reduced-motion`; the record table gives the same information without the drawing.

### Site

```
site/
  index.html            landing page
  play/                 visualizer: index.html, app.js, worker.js, log.js, url.js
  play/engine/v1/bloodline.wasm      built in CI
  docs/                 rendered from docs/guide/*.md
  bench/latest.json     from RFC-0015
  build.mjs
```

Plain HTML, CSS and ES modules, no framework and no bundler. `build.mjs` copies files, renders the guides with one pinned Markdown dependency, and inserts proof status and benchmark figures from CI artifacts. The landing page displays numbers only from those artifacts.

Developer guides in `docs/guide/`, as listed in the PRD:

| Guide | Content |
|---|---|
| `getting-started.md` | Install the pinned toolchain, run a seed, replay, shrink, open the link |
| `writing-a-protocol.md` | The five services, handlers, tokens and crash paths, live layers |
| `faults-and-profiles.md` | Every config field, the named profiles, what each fault does |
| `finding-and-shrinking.md` | Campaigns, monitors, custom monitors, plan files |
| `lean-specification.md` | What is proved, what is assumed, how to run the emitter and audit |
| `external-libraries.md` | Putting a library under test, with `sanguine` (`Vein` over `Disk`) and `bloodtorch` (seeded sampling over `Rng`) as the two examples |

Code in the guides is compiled in CI. The `bloodtorch` example is a sketch against its product description until that project has a release, and says so.

`site/` is currently listed in `.gitignore`; that entry must be replaced by the build output directory, `site-dist/`.

### Interim site

Until M5 a smaller site is published. It has a landing page, guides, and every page of the specification and the RFCs. `site/build.mjs` renders them with a small renderer of its own and no dependency, and it fails on a broken link. It writes to `site/dist`. The front page draws recorded runs of the executable Lean model, written by `site/emit/Emit.lean` in CI, because the Blood engine and its module do not exist yet. There is no visualizer, no share link and no benchmark. The site is published after the jobs that exist. The design above replaces it.

### Security

URL parameters are untrusted. They are parsed by the strict codec of RFC-0006, never inserted as HTML, and passed to a module that has no imports and so no capabilities. The page sends a Content-Security-Policy through a `meta` element: `default-src 'none'; script-src 'self' 'wasm-unsafe-eval'; worker-src 'self'; connect-src 'self'; style-src 'self'; img-src 'self' data:; base-uri 'none'; form-action 'none'`. No analytics, no third-party requests.

### Failure modes

| Failure | Response |
|---|---|
| No WebAssembly or module workers | Message naming the requirement and the CLI command |
| Link from a newer engine | Message; nothing runs |
| Module memory cannot grow | `error: "memory"` with a suggestion to lower the event budget |
| Trap | `error: "trap"` with seed and config for a bug report |

## Alternatives Considered

- **Stateful stepping API**, `open`, `step`, `close`. Needs opaque handles and leaves cleanup to the page. Scrubbing backwards would still need recorded history.
- **Run on the main thread.** 200,000 events would block input.
- **A component framework and canvas.** The scene has at most five nodes and a few dozen messages; SVG handles that and stays accessible.
- **Streaming the log in chunks.** Shows first results sooner. Not needed at these sizes.

## Drawbacks

- The page shows nothing until the run completes.
- A 200,000-event run can use tens of megabytes for its log and snapshots.

## Migration / Rollout

The module lands in M2, so that conformance can use it. The site lands in M5.

## Testing Strategy

- Module: import list is empty; each status code; retry with the exact size succeeds; a trapped instance is replaced.
- `log.js` and `url.js`: unit tests with `node --test` on the shared fixtures.
- Reducer: `state(i)` through a snapshot equals `state(i)` from the start, for every `i` of a golden log.
- Browser test in CI, headless Chromium and Firefox: open a golden link for each bug mode; compare the displayed hash and event index with `golden.tsv`; change a slider; confirm that the URL round-trips.
- Automated accessibility check with no serious findings, and a keyboard-only pass recorded in the pull request.

## Open Questions

None.

## References

- PRD section 2 (`site/`), FR9, M5.
- Blood 0.0.28 guide card `ffi`, WebAssembly section.
