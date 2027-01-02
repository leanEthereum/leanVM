# AGENTS.md

A minimal VM and recursive SNARK, not zero knowledge. It aggregates leanXMSS and leanSPHINCS claims (`(pubkey, message)` pairs), leanPCS statements (each the 40-byte hash of a list of claims), LeanDA blob encoding claims, and child proofs. leanPCS is a polynomial commitment on leanVM's WHIR, also used on its own (`crates/lean_pcs`).

Every contribution follows [`CONTRIBUTING.md`](CONTRIBUTING.md), which also gives the pull request titles and when to bump `PROTOCOL_VERSION`. Prefer the smallest and simplest solution: a change that removes code or simplifies is welcome.

- Fields: `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`, `E = K[y]/(y^3 + y + 1)` (`primitives::field::F192`). A VM word is one `E` element, three `K` limbs.
- Hash: Ethereum's Keccak-256 (crate `keccak256`), but for leanPCS and LeanDA's commitment, which use SHAKE256 read to 320 bits for 160 bits of collision resistance. The `KECCAK` opcode is one permutation, proven by `keccak_gkr` (Annex D). It reads its input state from twelve words and writes the first bytes of its output state. Its flags name an input layout and an output layout, which give the number of bytes that each word holds (`verifier::layout::KECCAK_INPUT_LAYOUTS`, `KECCAK_OUTPUT_LAYOUTS`). A multi-block hash continues from the state the previous block wrote to memory: `KECCAK` rows share nothing but memory.

## Layout

The prover, `crates/prover/`, leaves first: `parallel` (thread pool), `primitives` (fields, hashes), `fiat_shamir_prover` (the transcript), `pcs` (NTT, Merkle, ring switch, WHIR), `keccak_gkr`, `lean_vm_core` (arithmetization, `cpu::execute`, `cpu::prove`, `BaseProver`). `crates/lean_vm_core` below means `crates/prover/lean_vm_core`.

`crates/tiers/`, written with `crates/dispatch`'s manifest and `tiers.rs` by its `generate.sh`: the prover's crates, with `keccak256`, again per CPU tier, over the same sources and outside the workspace. `scripts/tier-rustc` (`RUSTC_WRAPPER`) compiles each with its tier's target features at opt-level 2 or 3, and each copy's build script rebuilds it when the wrapper or its features change. `dispatch::TieredProver` runs the fastest tier the CPU supports, among those adding a feature to the build's own and compiled by the wrapper; `aggregation`, `lean_pcs`, `lean_vm` and the bench prove through it, and every tier gives the same proof bytes (`bench/tests/identical_proofs.rs`). The tiers are its `cpu_tiers` feature, on in the bench and the bindings; `scripts/check-tiers` checks a release artifact has them.

Code outside a tier must never run a tier's instructions: it runs on CPUs that lack them. rustc shares between crates the instances of generic functions that are `#[inline(never)]` (a sort, a `Vec`'s growth, a failed `assert_eq!`), whatever the optimization level. So a copy links the crate it copies (`extern crate base`, under `leanvm_tier`) and takes that crate's instances, built without the tier's features. Code that only a tier compiles (a `cfg(target_feature)` arm) can still leave an instance in the tier. `scripts/check-tiers` fails on it, given the rlibs of a build at each baseline that ships (`rust.yml`), and a type of the crate in the instance fixes it (`RowByte` in `keccak_gkr`).

Everything else, leaves first (the shared crates):

| crate | role |
| ----- | ---- |
| `verifier` | the native verifier, the fields, the proof's reading; its test `whir_table` derives the WHIR query table and the Lean certificates, with the bounds of `tests/support/whir_code.rs`, which `lean_pcs`'s shares |
| `keccak256` | Keccak-256 and its multi-way permutation |
| `isa` | the instruction set, `Program`, the disassembler, a proof's `Stats` |
| `lean_xmss`, `lean_sphincs` | the signature schemes: leanXMSS's verifier and the steps the guest's witness holds, leanSPHINCS whole. leanXMSS keys, signing, caches and the VRF tree are the crate `eth-xmss-vrf`'s |
| `allocator`, `bench_harness` | jemalloc and the benchmark harness; never linked by a shared crate |
| `lean_da` | Reed-Solomon blob encoding, commitments, membership vectors |
| `lean_pcs` | leanPCS: the verifier, the statement of a list of claims and the prover (`prover.rs`); its test `whir_table` derives its query and fold-grind tables |
| `claims` | `AggregateClaims`, `OutputClaims` and their byte form |
| `aggregation` | recursive aggregation, proved by `dispatch::TieredProver` |
| `lean_vm` | the public API, the only crate a user imports |

- `guest/digests.txt`: the hashes of the compiled guest and of its Lean sources; the guest is `formal/Proofs/lean_vm/LeanVM/Guest/Program/`, in the Lean DSL (`formal/Proofs/lean_vm/LeanVM/Dsl/README.md`).
- `bench/`: the benchmark CLI, `leanvm-bench`.
- `.agents/skills/`: the skills ("Skills" below), with stubs in `.claude/skills/` for Claude Code.
- `bindings/`: language bindings of the schemes, leanPCS and aggregation. A separate Cargo workspace: run cargo from `bindings/`, see `bindings/README.md`.
- `doc/leanvm/`: the LaTeX spec. `cd doc/leanvm && latexmk -pdf main.tex` builds into the gitignored `.build/` (delete it if latexmk fails oddly). Sections `body/01` to `07`, annexes `a` (ring switching), `b` (NTT), `c` (PCS), `d` (Keccak GKR). Run `make-drafts.sh` after adding, renaming or renumbering a section.
- The schemes' specifications: [ethereum/lean-xmss](https://github.com/ethereum/lean-xmss) and [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs), with their unforgeability proofs. The VRF tree's: [ethereum/eth-xmss-vrf](https://github.com/ethereum/eth-xmss-vrf).
- `formal/`: Lean 4 proofs in the random-permutation model, vendored from [Verified-zkEVM/leanerVM](https://github.com/Verified-zkEVM/leanerVM). `formal/Spec/` holds what an implementation computes, `formal/Security/` what is proved of it, `formal/Bridge/` what is proved of the machine code rustc compiles for the leanSPHINCS verifier and the leanVM verifier, `formal/Proofs/` the proofs, `formal/LIMITATIONS.md` what is not, `formal/AGENTS.md` the build and the gate (`formal/check-all.sh`), `formal/CONTRIBUTING.md` the quality bar.

Rules:

- Shared crates prove only through `dispatch::TieredProver`.
- `aggregation` derives the guest's constants and a child's witness from `crates/verifier` (the layout, the query grind) and `lean_vm_core` (`cpu::layout_of`, `leaf`).
- Prover crates contain no verifier, tests included: a verdict goes through `crates/verifier`.
- A new user-facing item is a re-export in `crates/lean_vm/src/lib.rs`, used in `crates/lean_vm/tests/api.rs`. A `pub` method users should not see is `#[doc(hidden)] pub fn __name`. An item that `lean_vm` does not reach, such as those of `lean_pcs` that `aggregation` reads, needs no prefix, only `#[doc(hidden)]`.
- `keccak256` is `no_std` without its `std` feature, and so are `lean_xmss` and `lean_sphincs` without their default `std` feature: their `verify` links into a bare-metal program with no allocator (`rust.yml`'s clippy job). Gate on `std` only what holds or builds a `Vec`, a `Mutex` or an `Arc`, or asks the OS for the CPU's features (`keccak256`'s backends, with `lean_xmss`'s `std`).

## What must change together

- **A change to `formal/Spec`, `formal/Security` or `formal/Bridge`**: their line counts in `README.md`'s "formal verification" table, which `python3 formal/tools/loc.py` prints (`--check` compares them).
- **An upgrade of `eth-xmss-vrf`**: its version in `Cargo.toml`, `bindings/Cargo.toml` and `formal/Proofs/lean_vm/scripts/guest-export/Cargo.toml`, and their three lockfiles. `lean_xmss`'s tests pin its keys, signatures and cache bytes, and `bindings/rust/tests/xmss_stress.rs` compares its verifier with `lean_xmss::verify`.
- **Anything that breaks old proofs or signatures**: `PROTOCOL_VERSION` (`CONTRIBUTING.md`, "Versions").
- **A protocol change**: the prover, the three verifiers, `formal/`.
- **`crates/verifier`'s verdict or the proof's bytes**: the port `formal/Bridge/rustc_vm/vm`, its pinned assembly (`formal/Bridge/rustc_vm/build.sh --pin`) and the machine-code proofs (`formal-vm-asm-repair`). Until the port is in sync, the machine-code theorems do not establish correctness against the changed verifier, and the Linux bindings can reject proofs it accepts.
- **Rust that `formal/` specifies** (the verifier, the guest, the schemes' hash inputs and byte layouts, the executor (`cpu/execute.rs`, in `formal/Spec/Prover/Execute.lean`), the compiler's hint format (`isa::export_hints`), `aggregation`'s witness streams (`node.rs`, `hints.rs`, `child.rs`, `deferred.rs`, `lean_pcs_opening_proofs.rs`, in `formal/Spec/Guest/Prover.lean`'s `honestPushes`), the public API's claims, proofs and their bytes (`crates/lean_vm`, `aggregation`, `claims`, in `formal/Spec/Aggregate/Verifier.lean`), `aggregate`'s checks, though neither their order nor their errors (`aggregation`'s `node.rs`, in `formal/Spec/Aggregate/Prover.lean`'s `assemble`), the proof's bytes in `formal/Spec/Verifier/Transcript.lean`): its Lean, in the same PR. CI's `lean-vm-formalization` fails until then.
- **leanPCS's verifier** (`crates/lean_pcs`, all but `prover.rs` and `prover/`): its Lean, `formal/Spec/Schemes/LeanPcsVerifier.lean` (`formal/check-all.sh`'s `lean-pcs-diff` step compares the two), and the guest or its placeholders (`aggregation`'s `placeholders.rs`, `lean_pcs_opening_proofs.rs`), in the same PR. Its parameters (`params.rs`): the Lean `queryTable` and `foldGrindingTable`, which `print_whir_query_table` prints. A claim's or an opening proof's bytes, the statement's hash or a limit: every binding's tests and `bindings/README.md`, with `bindings-ci.yml` run by hand on that pull request. A port of a later leanPCS commit: the commit the crate's documentation and `README.md` name. A change to `crates/prover/pcs`, or to `lean_vm_core`'s `commit_shake`, `mle_eval` or `ShakeOracle::open`, keeps leanPCS's bytes (`lean_pcs`'s pinned-bytes tests).
- **The guest or the Lean back end** (`formal/Proofs/lean_vm/LeanVM/Guest/Program/`, `formal/Proofs/lean_vm/LeanVM/Compiler/`): if the guest's bytecode changes, see "Changing the spec" in `formal/AGENTS.md`. Any edit to them, or to another source `crates/aggregation/guest_sources.rs` finds (a comment too), changes `guest/digests.txt`, which the next build writes. A changed Rust placeholder changes the compiled guest too, and no build sees it: run `formal/Proofs/lean_vm/scripts/compile-guest --digest`.
- **A test program** (`formal/Proofs/lean_vm/tests/LeanVMTests/Programs/`: `Basic.lean` with its public input and streams, `Vm.lean`, `Chain.lean`, `Fixes.lean`): its compilation and inputs (`crates/prover/lean_vm_core/tests/compiled/<name>.txt`, `.inputs`), written by `lake exe guest-backend export programs`; the counts in `tests/LeanVMTests/Programs/Run.lean` and `crates/prover/lean_vm_core/tests/suite/inputs.rs`.
- **The layout** (`crates/verifier`'s `layout.rs`, which the prover and `aggregation` read): the prover's tables and all three verifiers. `column_kappa_sources`, the guest's form of the column sizes, evaluates to `column_kappas` (`column_kappa_sources_are_the_stack`).
- **A rename in the leanVM document**: the prover, `crates/verifier`, the Lean verifier and the guest.
- **A prover crate's manifest, a new one, or `keccak256`'s manifest**: `crates/tiers/generate.sh`, then run it.
- **A new `cfg(target_feature)` gate in the prover or `keccak256`**: the feature in `generate.sh`'s `gated` and in a tier, or, for an architecture's baseline (`sse2`, `neon`), in its exception list; `generate.sh` fails until then.
- **The shared crates' public API or their dependencies**: `bindings/` (`bindings-ci.yml`), and `bindings/Cargo.lock` for dependencies. `bindings-ci.yml` runs on a pull request only when it changes the bindings, what they link, a crate's manifest or `Cargo.lock`. A change to the sources of `crates/` alone reaches them in its nightly run, and `nightly-status.yml` keeps main red until a nightly or a manual run of it on main passes. A changed `lpq_*` signature of the C library renames its marker `lpq_abi_N` (the header says how) and is followed in the header's three copies, in the five bindings that link it and in `bindings/native/scripts/aggregate-smoke.py`.

## Building and testing

```bash
cargo testall                     # release workspace tests
cargo clippyall                   # clippy, -D warnings
cargo docall                      # rustdoc, -D warnings
cargo fmt --all                   # max_width = 120
cargo machete --with-metadata     # unused dependencies
```

- Run anything touching the VM in `--release`.
- One test binary per crate: a new `lean_vm_core` integration test, such as one on a compiled test program, is a module of its `tests/suite/main.rs`.
- `aggregate_two_to_one` is the fast end-to-end check.
- The CPU tiers: `RUSTFLAGS="-C target-cpu=haswell" RUSTC_WRAPPER=$PWD/scripts/tier-rustc cargo test --release -p leanvm-bench --test identical_proofs` checks each tier this machine runs against the build's own (`target-cpu=generic` on aarch64).
- Slow checks are `#[ignore]`d, run with `-- --ignored --nocapture`: `print_whir_query_counts`, `print_whir_query_table`, `print_whir_cert_table`, `encoding_grinding_bits`. CI runs none of them. After a change to what proves or verifies a leanPCS opening proof (`crates/lean_pcs`, the guest's leanPCS functions and their helpers, `aggregation`'s `lean_pcs_opening_proofs.rs` and placeholders, `crates/prover/pcs`, `lean_vm_core`'s `commit_shake`, `mle_eval` and `ShakeOracle::open`, `crates/verifier`'s WHIR, transcript and `hash.rs`, the grind, `keccak256`'s SHAKE), run those that guard leanPCS: `lean_pcs_open_accepts_every_size`, `forged_large_lean_pcs_opening_proof_hints_are_rejected`, `a_statement_of_the_largest_opening_proofs_aggregates` (`aggregation`) and `the_bytes_are_pinned_at_large_sizes` (`lean_pcs`).
- Heavy benches: `cargo bench -p <package> --bench <name>`, with `hash_batch` (`keccak_gkr`), `throughput` (`pcs`), `hash_throughput` (`keccak256`).
- Timing is the `tracing` span tree only: `--tracing` on the CLI, `BENCH_TRACING=1` on the benches. A new stage gets an `info_span!` (`stage!` in `lean_vm_core`), never an `Instant` behind an env var.
- An x86-only `cfg` arm never compiles on an Apple machine. Type-check it before pushing (`rustup target add x86_64-unknown-linux-gnu`):

```bash
RUSTFLAGS="-C target-cpu=znver4" \
  cargo check --release --workspace --exclude leanvm-bench --exclude allocator --target x86_64-unknown-linux-gnu
```

Use `RUSTFLAGS`, not `CARGO_TARGET_*_RUSTFLAGS`, which would merge with `target-cpu=native`. A `compile_error!` in the arm confirms it is reached.

## Benchmarking

```bash
cargo leanvm-bench aggregate --xmss <n> --sphincs <n> --leanpcs <n> --leanpcs-variables <v> --blobs <b>
cargo leanvm-bench recursion --n <children> --xmss-per-leaf <n>
cargo leanvm-bench fibonacci --n <steps>
cargo leanvm-bench sign --xmss <n> --sphincs <n>
```

- `--leanpcs` (at most 64) counts leanPCS opening proofs, aggregated under one statement, each of a polynomial of `2^v` words (`--leanpcs-variables`, 16 to 32). The command commits and opens the polynomials first, and prints what that took.
- `recursion` also takes `--sphincs-per-leaf`, `--blobs-per-leaf`, `--leaf-log-inv-rate`.
- `recursion` proves a leaf once and keeps it in `target/leaves-cache`, as `target/signers-cache` keeps the signers: one file per guest, shape and leaf index, verified when read, so a leaf an earlier protocol proved is proved again.
- `sign` generates leanXMSS and leanSPHINCS keys on the prover's thread pool and signs with each, through the schemes' public API. leanXMSS keys (`eth-xmss-vrf`, one thread per key) are pruned at `b = 13` (`bench/src/signing.rs`): the full key is too slow to generate, and from `b = 13` a signature costs what the full key's does. It times the first signature in a subtree and the next one, which the key keeps.
- Common: `--log-inv-rate` (1 to 4), `--repeat`, `--cooldown`, `--threads`, `--tracing`.
- Compare schemes and changes by the reported VM cycle counts, and changes to the guest or its compiler by `formal/Proofs/lean_vm/scripts/guest-cost`, which adds up the words the prover commits.
- `.github/scripts/ci_report.py --since <time>` reports how long pull requests wait for CI, the job that finishes last, the cache restores and evictions (`--logs`), each step of a job (`--job`), and the cache entries.

## Allocator and thread pool

- Shared crates impose no allocator. The CLI and the benches install `allocator::Jemalloc`; outside Windows, so does `lean-pq` (`bindings/rust`), with `allocator`'s `library` feature, and it calls `allocator::release` once `KEEP` passes after the last aggregation, leanPCS commitment or opening (`bindings/rust/src/aggregate.rs`).
- The prover skips a buffer's zero-fill with `primitives::uninit_vec` or `filled_vec`.
- Drop a large buffer where its last use ends.
- No rayon. One pool per process: never add a second pool. The CPU tiers share the prover's.
- Shared crates dispatch through `TieredProver::map_collect`. `lean_da` encodes on one thread.
- Nested dispatch panics: a task of the pool never dispatches.
- `eth-xmss-vrf`'s key generation starts its own threads unless given `KeygenOptions::with_threads`: a task of the pool passes one.
- The thread count is set before a pool starts, by `TieredProver::set_num_threads` (`lean_vm::setup`, `--threads`). `1` is strictly sequential.

## Three verifiers, one protocol

1. **Rust**, `crates/verifier`: what `AggregateProof::verify` and `cpu::verify` run. No dependencies, `unsafe`, `core::arch`, `cfg(target_arch)` or threads.
2. **Lean**, `formal/Spec/Verifier/` (its constants in `formal/Spec/Verifier/Parameters.lean`): the reference, and the trusted statement of the soundness proof. `formal/check-all.sh vectors` pins it against the Rust.
3. **Recursive**, the guest, `formal/Proofs/lean_vm/LeanVM/Guest/Program/`.

A fourth implementation, not a fourth reference: `formal/Bridge/rustc_vm/vm`, a `no_std`, allocation-free port of `crates/verifier` that takes the program prepared once. `formal/Proofs/lean_vm_asm` proves the assembly the pinned rustc emits from it against the Lean verifier, and the bindings run that assembly on Linux x86-64 and AArch64 (`bindings/proved_vm`); on other targets they run `crates/verifier`.

Security and Fiat-Shamir:

- Every verifier message has at most `2^-128` round-by-round error (`SECURITY_BITS`). Outside the PCS an error is `N/|E|`, `N < 2^64` and `|E| = 2^192`, so only the WHIR queries grind (`QUERY_GRINDING_BITS`).
- The PCS is a plain WHIR: each fold round is a degree-2 sumcheck round folding one lane variable, Annex C. It is binding: one OOD sample follows the root, its claim last among the stacked claims, with no grind.
- leanPCS is the same WHIR with its own parameters (`lean_pcs::config`): `2^-160` round-by-round error (its `SECURITY_BITS`), a Merkle tree of SHAKE256-320 and grinds in the fold rounds as well as the queries. Its level 0 is analysed in the unique-decoding regime, so its commitment is the root alone, with no OOD sample, and an opening proof opens the claim alone. A tier's crates cannot depend on `lean_pcs`: its prover passes them its shape, the transcript's seed and the claim as plain values.
- `verifier::TAG` and every Fiat-Shamir label stay at `v1` until leanVM ships on Ethereum.
- `ProverState::add_scalar` and `Transcript::next_scalar` bind into the transcript. Never re-observe data read from the proof.
- Grinding takes the smallest valid nonce, in parallel too.

The Rust verifier:

- `verify_execution` checks a proof. `replay_unchecked` walks the same code and checks nothing.
- Every check sits behind `Transcript::checked`. Nothing else depends on the mode.
- Reading the proof is not a check: a proof that ends early or has bytes left over fails in both modes.
- `aggregate` verifies its raw signatures and raw leanPCS opening proofs natively (`AggregateError::InvalidSignature`, `AggregateError::InvalidOpeningProof`) but not its children. It recomputes each one's deferred value (`AggregateError::InvalidChild` if it differs), and a child it cannot replay or the guest rejects is `AggregateError::ProvingFailed`. Call `AggregateProof::verify` on an unchecked child first.

The guest:

- Hints are untrusted: every hinted value the guest reads must be pinned by a constraint.
- It verifies leanPCS opening proofs (`verify_lean_pcs_statement`): it must accept one exactly when `lean_pcs::verify` accepts it, for every size from `MIN_VARIABLES` to `MAX_VARIABLES`. Its shapes come from `lean_pcs::config`, through `aggregation`'s placeholders, but for `LEAN_PCS_SLOW_YR`, which follows the stacked opening's constants. A node verifies at most one raw statement.
- It verifies proofs of itself, so it is compiled to a fixed point on its own size, by a compiler written in Lean (`formal/Proofs/lean_vm/LeanVM/Compiler`). The compiler is not trusted: the theorems are about the bytecode, and Lean's kernel checks that each compiled function computes what its core IR does (`GuestChecks`, `formal/AGENTS.md`, "lean_vm").
- Its output, `guest/compiled.txt`, is not committed, but `guest/digests.txt` is: its hash, and that of the Lean sources it is compiled from (`crates/aggregation/guest_sources.rs`). Building `aggregation` takes the file `LEANVM_COMPILED_GUEST` names. Else, while the sources have the committed hash, it takes the file of the committed hash in `guest/`, or downloads it from the release `compiled-guests`, which `rust.yml` fills from `main`, or, if that fails, compiles it. Once the sources differ, it compiles the guest and writes both hashes, to commit with the edit. Compiling needs elan and python3. The build embeds only a file of the committed hash, and `unified_guest` loads it only if it was compiled at this tree's placeholders.
- To change the guest, install elan, edit `formal/Proofs/lean_vm/LeanVM/Guest/Program/` (guide: `formal/Proofs/lean_vm/LeanVM/Dsl/README.md`), then follow "Changing the spec" in `formal/AGENTS.md`. To only run the edited guest, `cargo` is enough. If a check refuses a function, follow "When a guest function's placed check fails" there.
- The stacked-bytecode claim is not verified in-circuit. Each node batches its children's, and `AggregateProof::verify` discharges the root's.
- It accepts a child exactly when the native verifier accepts a proof of it: every stack from `2^min_execution_stacked_log(kbc)` to `2^MAX_STACKED_LOG`, at every rate. It ignores bytes of the proof it does not read, which the native verifier rejects. One opening arm per size, the rate dispatched inside, so a rate's shape goes in a helper specialized on it.
- Every verifier rotates the opening's terminal point left by `INITIAL_FOLDING_FACTOR` before evaluating the basis (`whir::commit` documents the layout). Every other read of the point stays in round order.
- A failed `assert` names the function and line. Equality checks can report a write-once conflict (`had 0:0` can mean a cell was read before it was written); exponent range checks can report an invalid pointer at `DEREF`.

## Performance conventions (prover, native verifier)

- **Memory bandwidth can bind**: cut memory traffic first. `primitives::stream::Stream` pays only where nothing reads the destination again before eviction. On Apple silicon it is a plain copy.
- **NEON is the width ceiling on Apple silicon**: a pure-width AVX-512 win does not port. NEON wants a butterfly at a time over whole rows, not register-resident tiles.
- **A `[F192; N]` in a NEON kernel spills**: keep quads as tuples or named values, arrays only inside `primitives::field::mul4`.
- **Rebuild or store an intermediate**: take the choice from `primitives::REBUILD_OVER_STORE`.
- **A hot NEON helper that is `#[inline(always)]` stays so**: a `#[target_feature]` function cannot be forced inline. Split a product's halves by hand, not with `array::map`. A helper that needs `unsafe` is an `unsafe fn` its callers wrap.
- **Zen 4**: 512-bit cross-lane moves are half-rate. Keep products within 128-bit lanes.
- **Zen 5**: the carry-less multiplier is scarce. Reduce with shifts and XORs (`gf2_64::reduce`) and count CLMULs, except in the scalar `F64` product (`gf2_64::x86_64::mul`).
- **`crates/verifier` is auto-vectorized**: on AVX-512, LLVM turns table lookups into gathers that lose to scalar loads, so check the x86 disassembly after touching a lookup. On `znver4` the SLP vectorizer slows the Keccak permutation, and `-C llvm-args=-slp-max-vf=2` measures the verifier without it.
- **A guest loop runs as segments only if its iterations are alike**: the executor (`crates/prover/lean_vm_core/src/cpu/segments.rs`) runs a loop's iterations in parallel only if each iteration pops every witness stream as many times as the others and grows the heap by as much as the others. It predicts each start from iterations 1 and 2 and checks iterations 3 to `FIRST` before it dispatches: a merge that fails, or a segment past its step budget (`BUDGET` times the steps an iteration took), runs the whole program again serially, and the first segment starts from the prediction.

## Writing conventions

- Prose follows [`CONTRIBUTING.md`](CONTRIBUTING.md), "Writing": the specification's symbols and labels (`M1` to `M3`, `D3`), comments (`D1` to `D4`, Rust `R1` and `R2`, Lean `F1` to `F4`), claims and measurements (`C1` to `C7`), punctuation and wrapping (`P1` to `P3`). The rules most often missed: no em-dashes or en-dashes, no hard-wrapped prose, no measurement in code, comments or this file, no history in reference text.
- Commit only tests useful against future regressions.
- Never commit what a script can write: gitignore it and generate it before use, as `.gitignore` does for `formal/`. Except what cargo reads before any script runs, which CI checks: `generate.sh`'s output, and the compiled test programs (`crates/prover/lean_vm_core/tests/compiled/`). CI fails a pull request that adds a file over 1 MiB or commits an ignored one (`size.yml`).
- `formal/`'s Lean build is most of CI's time (on a 4-core runner, every module a push changes and everything that imports it), so build time matters as much as the proofs' quality: we care about both, and a change finds the right balance between them. A proof or a generator that adds kernel or elaboration work has a cost, and so does a speedup that makes proofs obscure, duplicated or fragile: weigh both. Before writing proofs read `formal/AGENTS.md`'s "Build time" and `formal/Proofs/lean_vm/LeanVM/Guest/KernelLit.lean`'s docstring, and compare a change's instructions in `.lake/lake-build.tsv` before and after.

## Skills

Procedures for agents, in `.agents/skills/`:

| task | skill |
| --- | --- |
| make a branch ready for review | `make-pr-ready` |
| review a pull request or a branch, your own included | `review-pr` |
| write or change a Lean definition or statement | `formal-statements` |
| write, refactor or golf a Lean proof | `formal-proofs` |
| repair the Lean proofs after a change | `formal-repair` |
| repair the assembly-level leanSPHINCS proofs after a change | `formal-sig-asm-repair` |
| repair the assembly-level leanVM verifier proofs after a change | `formal-vm-asm-repair` |

## Env knobs

| var | effect |
| --- | ------ |
| `BENCH_TRACING`, `BENCH_REPEAT`, `BENCH_COOLDOWN` | `--tracing`, `--repeat`, `--cooldown` for the benches |
| `LEANVM_TIER` | the prover's CPU tier (`dispatch::Tier`), which the CPU must run |
| `KECCAK_N_LOG`, `KECCAK_DEPTH` | keccak_gkr batch size, rounds between committed states |
| `PCS_LOG_N`, `PCS_LOG_INV_RATE`, `PCS_POINT_CLAIMS`, `PCS_RING_CLAIMS` | PCS throughput bench: size, rate, claims |
| `WHIR_NUM_VARS`, `WHIR_LOG_INV_RATE` | `print_whir_query_counts`'s shape |
| `DBG_PROF{,_DUMP}`, `DBG_DISASM`, `DBG_PLACEHOLDERS` | the guest's cycle profile, disassembly and constants, read only with `aggregation`'s `dbg-env` feature, which the bench enables |
