# AGENTS.md

A minimal VM and recursive SNARK, not zero knowledge. It aggregates leanXMSS and leanSPHINCS claims (`(pubkey, message)` pairs), LeanDA blob encoding claims, and child proofs.

Every contribution follows [`CONTRIBUTING.md`](CONTRIBUTING.md), which also gives the pull request titles and when to bump `PROTOCOL_VERSION`. Prefer the smallest and simplest solution: a change that removes code or simplifies is welcome.

- Fields: `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`, `E = K[y]/(y^3 + y + 1)` (`primitives::field::F192`). A VM word is one `E` element, three `K` limbs.
- Hash: Ethereum's Keccak-256 (crate `keccak256`). The `KECCAK` opcode is one permutation of nine message cells and four capacity cells, under `val` its input bytes 40 to 75 read from two 2-cell value slots instead, proven by `keccak_gkr` (Annex C). A multi-block hash continues from the 13-cell state the previous block wrote to memory: `KECCAK` rows share nothing but memory.

## Layout

Two prover trees share no prover crate and give the same proof bytes (`bench/tests/identical_proofs.rs`):

- `crates/stable_prover/` (`stable_*`): the reference, written to be read. Plain safe code. `core::arch` and `cfg(target_feature)` only in `primitives::field::lanes`. No uninitialized buffers, non-temporal stores or per-machine tuning. An optimization enters only where leaving it out costs a measurable share of a proof and its simple form stays short.
- `crates/experimental_prover/` (`experimental_*`): the optimized prover. Performance work lands here.
- `crates/experimental_tiers/`, written with `crates/experimental_dispatch`'s manifest and `tiers.rs` by its `generate.sh`: experimental's crates, with `keccak256` and `fiat_shamir_prover`, again per CPU tier, over the same sources and outside the workspace. `scripts/tier-rustc` (`RUSTC_WRAPPER`) compiles each with its tier's target features at opt-level 2 or 3, and each copy's build script rebuilds it when the wrapper or its features change. `experimental_dispatch::ExperimentalProver` runs the fastest tier the CPU supports, among those adding a feature to the build's own and compiled by the wrapper; `lean_vm` and the bench prove through it. The tiers are its `cpu_tiers` feature, on in the bench and the bindings; `scripts/check-tiers` checks a release artifact has them.

Each tree, leaves first: `parallel` (thread pool), `primitives` (fields, transcript), `pcs` (NTT, Merkle, ring switch, WHIR), `keccak_gkr`, `lean_vm_core` (arithmetization, `cpu::execute`, `cpu::prove`, the tree's `isa::Prover`). They name each other through Cargo renames, so sources say `pcs::` and `fiat_shamir::`. `crates/lean_vm_core` below means either tree's.

Everything else exists once, leaves first:

| crate | role |
| ----- | ---- |
| `verifier` | the native verifier, the fields, the proof's reading; its test `whir_table` derives the WHIR query table |
| `keccak256` | Keccak-256 and its multi-way permutation |
| `fiat_shamir_prover` | the prover's transcript, for both trees |
| `isa` | the instruction set, `Program`, the `Prover` trait |
| `zkdsl_compiler` | zkDSL to ISA (`zkDSL.md`); its tests run the stable prover |
| `lean_xmss`, `lean_sphincs`, `lean_vrf` | the signature schemes and the VRF tree |
| `allocator`, `bench_harness` | jemalloc and the benchmark harness; never linked by a shared crate |
| `lean_da` | Reed-Solomon blob encoding and commitments |
| `claims` | `AggregateClaims`, `OutputClaims` and their byte form |
| `aggregation` | recursive aggregation, generic over the prover |
| `lean_vm` | the public API, the only crate a user imports |

- `guests/lean_ethereum.py`: the guest, in zkDSL.
- `bench/`: the benchmark CLI, `leanvm-bench`.
- `.agents/skills/`: the skills ("Skills" below), with stubs in `.claude/skills/` for Claude Code.
- `bindings/`: language bindings of the schemes and aggregation. A separate Cargo workspace: run cargo from `bindings/`, see `bindings/README.md`.
- `doc/leanvm/`: the LaTeX spec. `cd doc/leanvm && latexmk -pdf main.tex` builds into the gitignored `.build/` (delete it if latexmk fails oddly). Sections `body/01` to `10`, annexes `a` (ring switching), `b` (PCS), `c` (Keccak GKR), `d` (NTT). Run `make-drafts.sh` after adding, renaming or renumbering a section.
- `doc/lean_xmss/`, `doc/lean_sphincs/`: the schemes' specs. `doc/lean_vrf/`: the VRF tree's.
- `formal/`: Lean 4 proofs in the random-permutation model, vendored from [Verified-zkEVM/leanerVM](https://github.com/Verified-zkEVM/leanerVM). `formal/Statement/` holds the statement (`Statement.Theorems` what is proved; the proofs before the Hotwire port are at tag `formal-bus-archive`), `formal/statement.tex` what it does not compose to, `formal/AGENTS.md` the build and the gate (`formal/check-all.sh`), `formal/CONTRIBUTING.md` the quality bar.

Rules:

- Shared crates prove only through `isa::Prover` (`lean_vm_core::StableProver`, `experimental_dispatch::ExperimentalProver`).
- `aggregation` takes the guest's structure from `verifier` (`layout`'s tables, stack and stacked bytecode, the link's pointer width and table heights, the query grind), and the rest of its constants and a child's witness from the stable tree.
- Prover crates contain no verifier, tests included: a verdict goes through `crates/verifier`.
- A new user-facing item is a re-export in `crates/lean_vm/src/lib.rs`, used in `crates/lean_vm/tests/api.rs`. A `pub` method users should not see is `#[doc(hidden)] pub fn __name`.
- `formal/`'s Rust helpers build against stable.
- `keccak256` is `no_std` without its `std` feature, and so are `lean_xmss` and `lean_sphincs` without their default `std` feature: their `verify` links into a bare-metal program with no allocator (`rust.yml`'s clippy job). Gate on `std` only what holds or builds a `Vec`, a `Mutex` or an `Arc`, or asks the OS for the CPU's features (`keccak256`'s backends, with `lean_xmss`'s `std`).

## What must change together

- **Anything that breaks old proofs or signatures**: `PROTOCOL_VERSION` (`CONTRIBUTING.md`, "Versions").
- **A protocol change**: both prover trees, the three verifiers, `formal/`. An optimization: experimental alone.
- **Rust that `formal/` specifies** (the verifier, the guest, the schemes' hash inputs and byte layouts, the executor (both trees' `cpu/execute.rs`, in `formal/Statement/Prover/Execute.lean`), the compiler's hint format (`isa::export_hints`), `aggregation`'s witness streams (`node.rs`, `hints.rs`, `child.rs`, `deferred.rs`, in `formal/Statement/LeanVmGuestProver.lean`'s `honestPushes`), the proof's bytes in `formal/Statement/Verifier/Transcript.lean`): its Lean, in the same PR. CI's `lean-vm-formalization` fails until then.
- **The guest's memory per item** (a child, a claim of a child's list, a raw signature, a blob row): the memory budget's coefficients, `memory_budget` in `crates/aggregation/src/tests.rs` (`guest_memory_within_its_budget`, run with `-- --ignored`) and `NodeWitness.memoryBudget` in `formal/Statement/LeanVmGuestCompleteness.lean`, counted again (`formal/lean_vm`'s `Coefs.checker`, `scripts/count`).
- **The zkDSL compiler's accepted language or output**: its Lean front end, `formal/lean_vm/LeanVM/Guest/Source.lean` and `Expand.lean`. If the guest's bytecode changes, see "Changing the spec" in `formal/AGENTS.md`.
- **A new program in `crates/zkdsl_compiler/tests/programs/`**: its digest in `tests/suite/determinism.rs` (`GOLDEN`), the regenerated `formal/lean_vm/tests/LeanVMTests/Guest/Programs.lean` (`formal/lean_vm/scripts/regen-guest.sh`), the count in `tests/LeanVMTests/Guest/Data.lean`.
- **The layout** (`crates/verifier`'s `layout.rs`, its tables and `stack_blocks`, which both provers and `aggregation` read): both provers' tables and all three verifiers.
- **A rename in the leanVM document**: both provers, `crates/verifier`, the Lean verifier and the guest.
- **The `KECCAK` window** (`verifier::WINDOW_BITS`, from which `isa::KECCAK_WINDOW` and experimental's `link::pointer` take theirs): both executors' fault, the compiler's layout (`opt.rs`), the guest's link constants (`aggregation`'s placeholders), spec §02 and `formal/`.
- **An experimental crate's manifest, a new one, or `keccak256`'s or `fiat_shamir_prover`'s manifest**: `crates/experimental_tiers/generate.sh`, then run it.
- **A new `cfg(target_feature)` gate in the experimental tree, `keccak256` or `fiat_shamir_prover`**: the feature in `generate.sh`'s `gated` and in a tier, or, for an architecture's baseline (`sse2`, `neon`), in its exception list; `generate.sh` fails until then.
- **The shared crates' public API or their dependencies**: `bindings/` (`bindings-ci.yml`), and `bindings/Cargo.lock` for dependencies. `bindings-ci.yml` runs on a pull request only when it changes the bindings, what they link, a crate's manifest or `Cargo.lock`. A change to the sources of `crates/` alone reaches them in its nightly run, and `nightly-status.yml` keeps main red until a nightly or a manual run of it on main passes.

## Building and testing

```bash
cargo testall                     # release workspace tests
cargo clippyall                   # clippy, -D warnings
cargo docall                      # rustdoc, -D warnings
cargo fmt --all                   # max_width = 120
cargo machete --with-metadata     # unused dependencies
```

- Run anything touching the VM in `--release`.
- One test binary per crate: a new `zkdsl_compiler` integration test is a module of `tests/suite/main.rs`.
- `aggregate_two_to_one` is the fast end-to-end check.
- The CPU tiers: `RUSTFLAGS="-C target-cpu=haswell" RUSTC_WRAPPER=$PWD/scripts/tier-rustc cargo test --release -p leanvm-bench --test identical_proofs` checks each tier this machine runs against stable (`target-cpu=generic` on aarch64).
- Slow checks are `#[ignore]`d, run with `-- --ignored --nocapture`: `print_whir_query_counts`, `print_whir_query_table`, `encoding_grinding_bits`, `widest_pointer_proves_and_a_wider_one_is_refused`.
- Heavy benches: `cargo bench -p <package> --bench <name>`, with `hash_batch` (`*_keccak_gkr`), `throughput` (`*_pcs`), `hash_throughput` (`keccak256`).
- Timing is the `tracing` span tree only: `--tracing` on the CLI, `BENCH_TRACING=1` on the benches. A new stage gets an `info_span!` (`stage!` in `lean_vm_core`), never an `Instant` behind an env var.
- An x86-only `cfg` arm never compiles on an Apple machine. Type-check it before pushing (`rustup target add x86_64-unknown-linux-gnu`):

```bash
RUSTFLAGS="-C target-cpu=znver4" \
  cargo check --release --workspace --exclude leanvm-bench --exclude allocator --target x86_64-unknown-linux-gnu
```

Use `RUSTFLAGS`, not `CARGO_TARGET_*_RUSTFLAGS`, which would merge with `target-cpu=native`. A `compile_error!` in the arm confirms it is reached.

## Benchmarking

```bash
cargo leanvm-bench --prover experimental aggregate --xmss <n> --sphincs <n> --blobs <b>
cargo leanvm-bench --prover experimental recursion --n <children> --xmss-per-leaf <n>
cargo leanvm-bench --prover stable fibonacci --n <steps>
cargo leanvm-bench --prover stable sign --xmss <n> --sphincs <n>
```

- `--prover stable|experimental` is required.
- `recursion` also takes `--sphincs-per-leaf`, `--blobs-per-leaf`, `--leaf-log-inv-rate`.
- `recursion` proves a leaf once and keeps it in `target/leaves-cache`, as `target/signers-cache` keeps the signers: one file per guest, shape and leaf index, verified when read, so a leaf an earlier protocol proved is proved again.
- `sign` generates leanXMSS and leanSPHINCS keys on the prover's thread pool and signs with each, through the schemes' public API. A leanXMSS key is pruned (`bench/src/signing.rs`): the specification's key is too slow to generate. `--json` prints its times as Bencher Metric Format.
- Common: `--log-inv-rate` (1 to 4), `--repeat`, `--cooldown`, `--threads`, `--tracing`.
- Compare schemes and changes by the reported VM cycle counts.
- CI (`bench.yml`) compares every PR that can change the Rust (`.github/scripts/affected.py`) with its base on an x86-64 and an arm64 testbed, for `keccak_gkr`'s `hash_batch` and `sign`. `.github/scripts/pr_comment.py --dry-run` prints the comment a run's artifacts would give.
- `.github/scripts/ci_report.py --since <time>` reports how long pull requests wait for CI, the job that finishes last, the cache restores and evictions (`--logs`), each step of a job (`--job`), and the cache entries.

## Allocator and thread pool

- Shared crates impose no allocator. The CLI and the benches install `allocator::Jemalloc`; outside Windows, so does `lean-pq` (`bindings/rust`), with `allocator`'s `library` feature, and it calls `allocator::release` once `KEEP` passes after the last aggregation (`bindings/rust/src/aggregate.rs`).
- Experimental skips a buffer's zero-fill with `primitives::uninit_vec` or `filled_vec`. Stable never reads uninitialized memory: it writes a large buffer's first pass with the pool (`parallel::filled`, `parallel::map_collect`).
- Drop a large buffer where its last use ends.
- No rayon. One pool per tree, one tree per process: never add a second pool. The CPU tiers share experimental's.
- Shared crates dispatch through `isa::Prover::map_collect`. `lean_da` encodes on one thread.
- Nested dispatch panics. A task of either pool dispatches on neither.
- The thread count is set before a pool starts, by `isa::Prover::set_num_threads` (`lean_vm::setup`, `--threads`). `1` is strictly sequential.

## Three verifiers, one protocol

1. **Rust**, `crates/verifier`: what `AggregateProof::verify` and `cpu::verify` run. No dependencies, `unsafe`, `core::arch`, `cfg(target_arch)` or threads.
2. **Lean**, `formal/Statement/Verifier/` (its constants in `formal/Statement/LeanVmVerifier.lean`): the reference, and the trusted statement of the soundness proof. `formal/check-all.sh vectors` pins it against the Rust.
3. **Recursive**, `guests/lean_ethereum.py`.

Security and Fiat-Shamir:

- Every verifier message has at most `2^-128` round-by-round error (`SECURITY_BITS`). Outside the PCS an error is `N/|E|`, `N < 2^64` and `|E| = 2^192`, so only the WHIR queries grind (`QUERY_GRINDING_BITS`).
- The PCS is a plain WHIR: each fold round is a degree-2 sumcheck round folding one lane variable, Annex B. It is binding: one OOD sample follows the root, its claim last among the stacked claims, with no grind.
- `verifier::TAG` and every Fiat-Shamir label stay at `v1` until leanVM ships on Ethereum.
- `ProverState::add_scalar` and `Transcript::next_scalar` bind into the transcript. Never re-observe data read from the proof.
- A packed draw (`sample_packed`, `samples_packed`) takes four challenges a permutation, its rate's four pairs of cells: the link's challenges and the ring switch's. It never follows a grind.
- Grinding takes the smallest valid nonce, in parallel too.

The link (`verifier::link`, the prover's `lean_vm_core::link`):

- Two chained sum-checks, over the index `j`, then the rows and the pointer columns, check every row's one-hot pointers: memory and the program by agreement, the state by one identity, `Σ_j eq(ζ, j)·A(j) + eq(ζ, j + 1)·B(j) = eq(ζ, 0)·ŝ_init + eq(ζ, T)·ŝ_fin`, where `A` and `B` scatter each row's `ŝ = (1, pc, fp)` and its successor at its cycle.
- The terminal check is affine in the program's terms, which take a pass over the program: the native verifier makes that pass last, after the opening (`link::ProgramCheck`).
- JUMP commits its successor (`pc_next`, `fp_next`) and its words (`v_cond`, `v_pc`, `v_fp`), so the state link stays affine; its identities tie the successor to the jump.
- A pointer's lowest chunk is its window, `min(WINDOW_BITS, W)` bits (`WINDOW_BITS = 4`): a shifted read (a `KECCAK` operand's later cells) stays inside it, with no carry. So every `KECCAK` block (its `tail`, its `cap`, its two value slots, the output cells it writes) lies in one aligned window of `isa::KECCAK_WINDOW` cells: the compiler aligns the frames holding blocks and lays the blocks out to fit (`zkDSL.md`, **Windows**), and both executors fault on a block across one.

The Rust verifier:

- `verify_execution` checks a proof. `replay_unchecked` walks the same code and checks nothing.
- Every check sits behind `Transcript::checked`. Nothing else depends on the mode.
- Reading the proof is not a check: a proof that ends early or has bytes left over fails in both modes.
- `aggregate` does not verify its children. It replays them (`AggregateError::InvalidChild` if it cannot), and the guest rejects the rest as `AggregateError::ProvingFailed`. Call `AggregateProof::verify` on an unchecked child first.

The guest:

- Hints are untrusted: every hinted value the guest reads must be pinned by a constraint.
- It verifies proofs of itself: `unified_guest` compiles it to a fixed point on its own size.
- The claim on the split program (the program's columns split by opcode, at the link's point) is not verified in-circuit. Each node batches its children's, and `AggregateProof::verify` discharges the root's (§sec:deferred-claims).
- It accepts a child exactly when the native verifier accepts a proof of it: every stack from `2^min_execution_stacked_log(kbc)` to `2^MAX_STACKED_LOG`, at every rate. It ignores bytes of the proof it does not read, which the native verifier rejects. One opening arm per size, the rate dispatched inside, so a rate's shape goes in a helper specialized on it.
- Every verifier rotates the opening's terminal point left by `INITIAL_FOLDING_FACTOR` before evaluating the basis (`whir::commit` documents the layout). Every other read of the point stays in round order.
- A failed `assert` names the function and line. Equality checks can report a write-once conflict (`had 0:0` can mean a cell was read before it was written); exponent range checks can report an invalid pointer at `DEREF`.
- Guests are single-file. The compiler skips `from snark_lib import *`.

## Performance conventions (experimental tree, native verifier)

- **Memory bandwidth can bind**: cut memory traffic first. `primitives::stream::Stream` pays only where nothing reads the destination again before eviction. On Apple silicon it is a plain copy.
- **NEON is the width ceiling on Apple silicon**: a pure-width AVX-512 win does not port. NEON wants a butterfly at a time over whole rows, not register-resident tiles.
- **A `[F192; N]` in a NEON kernel spills**: keep quads as tuples or named values, arrays only inside `primitives::field::mul4`.
- **Rebuild or store an intermediate**: take the choice from `primitives::REBUILD_OVER_STORE`.
- **A hot NEON helper that is `#[inline(always)]` stays so**: a `#[target_feature]` function cannot be forced inline. Split a product's halves by hand, not with `array::map`. A helper that needs `unsafe` is an `unsafe fn` its callers wrap.
- **Zen 4**: 512-bit cross-lane moves are half-rate. Keep products within 128-bit lanes.
- **Zen 5**: the carry-less multiplier is scarce. Reduce with shifts and XORs (`gf2_64::reduce`) and count CLMULs, except in the scalar `F64` product (`gf2_64::x86_64::mul`).
- **`crates/verifier` is auto-vectorized**: on AVX-512, LLVM turns table lookups into gathers that lose to scalar loads, so check the x86 disassembly after touching a lookup. On `znver4` the SLP vectorizer slows the Keccak permutation, and `-C llvm-args=-slp-max-vf=2` measures the verifier without it.
- **A guest loop runs as segments only if its iterations are alike**: the experimental executor (`crates/experimental_prover/lean_vm_core/src/cpu/segments.rs`) runs a loop's iterations in parallel only if each iteration pops every witness stream as many times as the others and grows the heap by as much as the others. It predicts each start from iterations 1 and 2 and checks iterations 3 to `FIRST` before it dispatches: a merge that fails runs the whole program again serially, and the first segment starts from the prediction.

## Writing conventions

- Prose follows [`CONTRIBUTING.md`](CONTRIBUTING.md), "Writing": the specification's symbols and labels (`M1` to `M3`, `D3`), comments (`D1` to `D5`, Rust `R1` and `R2`, Lean `F1` to `F4`), claims and measurements (`C1` to `C7`), punctuation and wrapping (`P1` to `P3`). The rules most often missed: no em-dashes or en-dashes, no hard-wrapped prose, no measurement in code, comments or this file, no history in reference text.
- Commit only tests useful against future regressions.
- Never commit what a script can write: gitignore it and generate it before use, as `formal/.gitignore` does. Except what cargo reads before any script runs: `generate.sh`'s output, which CI checks. CI fails a pull request that adds a file over 1 MiB or commits an ignored one (`size.yml`).
- `formal/`'s Lean build is most of CI's time (on a 4-core runner, every module a push changes and everything that imports it), so build time matters as much as the proofs' quality: we care about both, and a change finds the right balance between them. A proof or a generator that adds kernel or elaboration work has a cost, and so does a speedup that makes proofs obscure, duplicated or fragile: weigh both. Before writing proofs read `formal/AGENTS.md`'s "Build time" and `formal/notes/kernel-cost.md`, and compare a change's instructions in `.lake/lake-build.tsv` before and after.

## Skills

Procedures for agents, in `.agents/skills/`:

| task | skill |
| --- | --- |
| make a branch ready for review | `make-pr-ready` |
| review a pull request or a branch, your own included | `review-pr` |
| write or change a Lean definition or statement | `formal-statements` |
| write, refactor or golf a Lean proof | `formal-proofs` |
| repair the Lean proofs after a change | `formal-repair` |
| repair the assembly-level signature proofs after a change | `formal-sig-asm-repair` |

## Env knobs

| var | effect |
| --- | ------ |
| `BENCH_TRACING`, `BENCH_REPEAT`, `BENCH_COOLDOWN` | `--tracing`, `--repeat`, `--cooldown` for the benches |
| `LEANVM_TIER` | the experimental prover's CPU tier (`experimental_dispatch::Tier`), which the CPU must run |
| `KECCAK_N_LOG`, `KECCAK_DEPTH` | keccak_gkr batch size, rounds between committed states |
| `PCS_LOG_N`, `PCS_LOG_INV_RATE`, `PCS_POINT_CLAIMS`, `PCS_RING_CLAIMS` | PCS throughput bench: size, rate, claims |
| `WHIR_NUM_VARS`, `WHIR_LOG_INV_RATE` | `print_whir_query_counts`'s shape |
| `IDENTICAL_PROOFS_THREADS` | `identical_proofs`' thread count, both trees |
| `DBG_PROF{,_DUMP}`, `DBG_LOOPS`, `DBG_DISASM`, `DBG_LOWER`, `DBG_PLACEHOLDERS` | compiler and guest-cycle attribution |
