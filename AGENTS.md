# AGENTS.md

For coding agents, and for people in a hurry. [CONTRIBUTING.md](CONTRIBUTING.md) is the long version and wins if the two differ.

## What this is

A deterministic simulator for distributed protocols, in Blood, with a Lean 4 model that produces the same event logs. It is a testing tool. Its reference protocols are not for production.

## Which source wins

The RFCs in `docs/rfcs/` and the Lean model in `spec/` over the code, the code over the README. If two of them disagree, say so in the pull request.

## Commands

Blood 0.0.28, a C compiler (Clang 16 or later on Linux) and Node.js 24:

```sh
blood toolchain install 0.0.28
blood check
blood lint
blood test
blood test core -k disk                     # one package, tests whose name contains the text
node scripts/check-links.mjs                # relative links and anchors
node conformance/gates.mjs
node conformance/compile_fail.mjs           # programs that must not compile
blood run --release bloodline_cli.main -- replay --protocol echo --seed 7 --profile storm
```

After a change to the engine, with Lean 4.37.1: `node conformance/compare.mjs --engines lean,native --set shared --protocol echo`.

## Hard rules

1. `core/`, `examples/` and `wasm/` keep `caps: []`. A run depends on its seed and configuration, and on nothing else: no clock, no randomness of the host, no order of a hash map.
2. One pull request never changes both the oracle (`spec/`, `conformance/golden.tsv`, `conformance/seeds.tsv`, `conformance/fixtures/`, `docs/rfcs/`) and the implementation (`core/`, `examples/`, `wasm/`), unless a maintainer adds the label `spec-change`.
3. A test that expects no problem has a twin that shows it can find one.
4. A failing seed becomes a test before it is fixed. Never skip a test, retry it, or regenerate a golden table to make it pass.
5. Nothing turns a violation or an unfinished run into a pass.
6. A theorem is about the model. Never write that the engine is proven.

## A pull request

One issue, one branch. The template asks for the problem, the solution, the exact commands with their results, and the caveats. A user-visible change adds a line to [CHANGELOG.md](CHANGELOG.md).

## Style

Short sentences, plain words, no dashes as punctuation. The name is always lowercase. Numbers carry their conditions, and no speed is claimed until it is measured. [branding/README.md](branding/README.md) has the rest.
