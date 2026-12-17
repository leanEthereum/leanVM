# Continue the leanVM one-wrapper privacy proof

## Prompt for the next agent

Continue the one-wrapper leanVM research on the local branch `zk-for-free-ALMOST-practical` in `/Users/e/Documents/leanVM-copy-3`. Read this file, then [the remaining work](TODO.md), then [the consolidated paper proof](paper/00-main.md). The goal is the first version: statistical witness indistinguishability of one ordinary wrapper proof for a fixed supported statement, on paper with every gap closed and reviewed, then in Lean against the existing executable definitions. Keep the same verifier and proof bytes. Do not assume a missing comparison. If a step fails, isolate the obstruction with a proof and record it.

Use only the native random permutation and recursion assumptions of `formal/LIMITATIONS.md`. All calls inside the guest use the real hash. Do not analyze Keccak internals, run reduced-round experiments, look for biases or attacks, or program a guest challenge. Protocol equations, finite probability, linear algebra, public full-protocol responses and defensive security proofs are in scope. The observer has unbounded local computation and at most `2^32` direct classical forward and inverse queries combined. The statement, child and auxiliary data are fixed independently of the native permutation. Keep this finite scope explicit: one proof per permutation, small children only, no efficiency claim, a low route whose cap `2^480` cannot be run.

Work autonomously, keep the notes current on the Mac, commit locally, never push or write to GitHub. Bring in a fresh adversarial reviewer at least every two hours and act on it. Parallel agents are welcome. Correctness comes before speed.

## What exists

- **Paper.** [paper/](paper/00-main.md) holds the statement, the skeleton and the gap register, and one section per layer: [native](paper/10-native.md), [linear](paper/20-hash-linear.md) and [quadratic](paper/21-hash-quadratic.md) hash readings, [tables and openings](paper/30-tables-openings.md) with its gap sections 31 to 37, the [guest](paper/40-guest.md) and the [interfaces](paper/50-interfaces.md). Each section ends with its exports, imports, open gaps and differences from the notes. The older notes in this folder are the sketches the sections consolidate. Where they disagree, the paper sections are current.
- **Lean.** `formal/Proofs/lean_vm/LeanVM/Privacy/`. The end statement is `WitnessIndistinguishable` with `reference_reduction` in `Indistinguishable.lean`. The open obligation is `ReferenceComparisons g rank ref` for a concrete wrapper. `Extracts.lean` binds a wrapper to its child. The oracle library is `Completions`, `Querier`, `Lazy`, `Independent`, `Stopped`, `Natural`, `Oracle`, `Duplex`. The native layer is under `Privacy/Native`.
- **Plans.** [lean-plan/native.md](lean-plan/native.md) is the staged design of the native layer with notes on what each finished stage built. [lean-plan/algebra.md](lean-plan/algebra.md) is the design of the algebra layer. There is no finished design for the guest.
- **Prototype.** [prototype/](prototype/README.md) builds the wrapper and ordinary outer proofs with the experimental Rust prover. It does not run the grid test G3 or the shift test `T_sh` of the paper, and section 37 found a placement defect in `memory.rs`.

## Start here

1. Read `AGENTS.md`, `CONTRIBUTING.md`, `formal/AGENTS.md`, `formal/CONTRIBUTING.md`, the `formal-statements` and `formal-proofs` skills.
2. Paper first: item 1 of [the remaining work](TODO.md), the arithmetic propositions and the placement defect. Then the pending edits and the reviews still owed.
3. Lean next, in the order of [the remaining work](TODO.md): stage 4 of the native layer, whose design note records why the planned equality fails and the repair.

## Workspace and verification

The base is leanVM `19c26904826cac2c5c32ba45cf6d981b83ad398a`. Inspect `git status --short --branch` before editing. Do not switch branches, rebase, merge, reset or clean. Never commit generated artifacts. Keep `crates/verifier` and every file outside `doc/zk/recursion` and `formal/Proofs/lean_vm/LeanVM/Privacy` identical to the base. A necessary protocol change must be justified and described without applying it.

All builds, Rust, Lean and experiments run via SSH on h3, h4, h5 or h6 only. Never use h2. Use a private directory and stop only your own processes. The targeted Lake project of this session is on h3 in `/data/zkr-0c8e-a`, `/data/zkr-0c8e-b` and `/data/zkr-0c8e-c` (Lean v4.36.0, Mathlib, the pinned Spec and Security). Copy one for a new session and sync only the research sources. A module is built by listing it:

```sh
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=4 LAKE_ARTIFACT_CACHE=false
python3 -I formal/lake-build.py . LeanVM.Privacy.Native.Budget --no-scope --jobs 3 --mem 10 --keep-going
```

`LeanVM.Privacy` alone is not a module there. Modules whose imports reach CompPoly's `ExtDTreeMap` (for example `LeanVM.Protocol.Rpm.Cost`) do not build in this targeted project. For a full checkout use the instructions of `formal/AGENTS.md`.

Use the kernel, no `--dev` for claims, no placeholders, no new axioms. Docstrings on modules, definitions and theorems, lines of at most 100 characters, and the axiom report of every end theorem. Follow the repository prose rules. For Rust use [the bounded driver](prototype/README.md#proof-files) in release mode on a full archived copy of the branch. The [eight-core record](checks.md#average-over-48-retained-proofs) is 58.3 seconds per retained proof over 48 proofs, on the fast route and a stack-16 test child, with about 192 GiB peak memory, excluding setup and child generation. Never publish child files, random streams, retries or timing logs.
