# leanVM fuzzing

A fuzzer for the prover, the verifiers and the public API. It is its own workspace, the only crate that enables the production crates' `fuzzing` hooks, so no build of the root workspace compiles them; the `cargo leanvm-fuzz` alias builds it with `--manifest-path crates/fuzz/Cargo.toml --target-dir target`. Each target draws a scenario, runs it and checks an oracle; `cargo leanvm-fuzz list` prints the targets with their cost and what they check.

## Groups

Each group is a feature of this crate, all on by default.

| group | targets | checks |
| ----- | ------- | ------ |
| `isa` | `isa-random`, `isa-loop`, `isa-edge` | random and corner-case bytecode into the executor: a valid run within the caps proves, verifies and proves alike in another mode; a loop the executor may run as parallel segments gives the serial run |
| `soundness` | `soundness-*` | a malicious prover against the native verifier: edited proof tokens, forged transcript scalars, an edited witness, a wrong statement, a Keccak batch proved alone, and garbage sized to the caps (time and memory stay linear) |
| `decoders` | `decode-*` | every byte string a peer sends (leanVM proofs, aggregates and claims, leanPCS claims and openings, signatures, LeanDA cells): canonical decoding, an error and never a panic, an edit refused |
| `aggregation` | `aggregate-honest`, `aggregate-api`, `aggregate-forge` | random nodes aggregate to the expected claims and verify; adversarial calls give the documented error; an edit to a node's hint streams is refused by the guest |
| `kernels` | `kernel-*` | the field, hashes, NTT, Merkle trees, sponge, bit kernels, thread pool, tiered kernels and LeanDA in every CPU tier against plain references |
| `schemes` | `scheme-xmss`, `scheme-sphincs`, `scheme-vrf` | keys at small parameters sign and verify against the specifications, caches rebuild, byte forms round-trip, forgeries are refused |
| `liveness` | `liveness-*` | honest inputs past the other groups' caps: leanPCS at every size, recursion trees, nodes at the size budget, the layout at every height, large programs; each proves, verifies and gives the same bytes everywhere, in time near the fastest of its shape |
| `concurrency` | `concurrency-api`, `concurrency-soak`, `concurrency-setup` | the public API from several threads at once, over many calls in one process, and around `setup` and the memory mode: each call gives the bytes it gives alone, with no panic, no hang and no growth of heap, RSS, threads or file descriptors |
| `diff` | `diff-proof`, `diff-garbage`, `diff-forge`, `diff-aggregate` | `crates/verifier` against its port `formal/Bridge/rustc_vm/vm` and, with `diff_asm` on Linux x86-64, the pinned assembly the bindings run: honest, edited, forged and garbage proofs get the same verdict |

## Oracles

| severity | meaning |
| -------- | ------- |
| critical | something false is accepted: a forged proof, opening or signature verifies |
| high     | something true is refused or computed wrong: an honest run does not prove or hangs, an honest proof fails, two implementations, tiers, thread counts or modes disagree |
| medium   | a crash, hang or unbounded allocation where the input deserves an error |
| low      | a behaviour worth a look |

Every honest proof (`honest::prove_honest`) is made in the worker's CPU tier and, now and then, again in another mode, whose bytes must be equal: another tier this build runs here, low-memory mode, or the build's own tier keeping no codeword. A worker outside the build's own tier proves again in it only if no worker of the campaign runs in it (`LEANVM_FUZZ_TIERS`, which the supervisor sets): those compare it with the others already, and it proves many times slower than a fast tier. Some proofs also leave their digest under `<out>/cache/digests/v<PROTOCOL_VERSION>/` (`honest::same_everywhere`): a later process, in another tier, thread count or machine sharing the directory, must match it. Clear `digests/` after a change to the proof's bytes that keeps `PROTOCOL_VERSION`.

## Running a campaign

```bash
cargo leanvm-fuzz run --duration 24h                   # every target; forever without --duration
cargo leanvm-fuzz run --targets isa,soundness --jobs 8
cargo leanvm-fuzz report                               # what it found, worst first
fuzz/campaign.sh --duration 24h --tiers                # every CPU tier, per-tier kernel builds, a release build
```

`run` supervises `--jobs` worker processes, each given one target per time slice (`--slice`). A target gets at least its share of worker time (`--weights target=w,...`, 3 by default, 1 for `aggregate-forge`), and up to five times more while it reaches new notes. Each worker draws its CPU tier (`LEANVM_TIER`, among `--tiers`) and thread count (`LEANVM_NUM_THREADS`, up to `--max-threads`, unless `--threads`). A worker that panics, aborts, exceeds `--mem-limit-mb` or a case's timeout (`--timeout-scale`) is recorded against its case and replaced. Everything persists in `--out` (`fuzz-out`), and a restart resumes it.

The malicious provers' hooks act in the build's own tier, so `soundness-transcript-tamper`, `soundness-witness-tamper` and `diff-forge` prove there. In a `cpu_tiers` build at the `x86-64` baseline that tier has no carry-less multiply: run those targets from a build without `cpu_tiers` at `-C target-cpu=native`, whose own tier is the fastest.

`cargo leanvm-fuzz` builds the `fuzz` profile: release speed with `debug_assert!` and overflow checks. On a new machine, `LEANVM_FUZZ_SELFTEST=1 cargo leanvm-fuzz run --targets selftest --duration 3m --mem-limit-mb 4096` checks that each kind of failure is caught.

`fuzz/campaign.sh` runs the campaign with:

- `--tiers`: a build with every CPU tier (`cpu_tiers`, `scripts/tier-rustc`, an `x86-64` or generic aarch64 baseline), and the `kernels` group built once per tier this CPU runs, with the tier's features as the baseline so its `cfg(target_feature)` arms meet the references: `--kernel-jobs` workers each (1 by default), under `<out>/kernels-<tier>`.
- `--release-jobs`: workers on the `release` profile, what ships (1 by default), under `<out>-release`.
- `--libfuzzer-jobs`: libFuzzer on the cheap targets (0 by default), on the same corpus.

A tier build by hand:

```bash
RUSTFLAGS="-C target-cpu=x86-64" RUSTC_WRAPPER=$PWD/scripts/tier-rustc \
  cargo build --profile fuzz --manifest-path crates/fuzz/Cargo.toml --features cpu_tiers --target-dir target/tiers
```

## Triage

```bash
cargo leanvm-fuzz report [--fail-on high]
cargo leanvm-fuzz repro <target> --input fuzz-out/findings/<severity>/<target>/<key>/case-<n>.bin
cargo leanvm-fuzz minimize <target> --input <case file>
cargo leanvm-fuzz replay [--findings-only | --corpus-only] [--fail-on medium]
cargo leanvm-fuzz fingerprint [--compare <file>]
```

A finding is deduplicated by its key, which names the bug and nothing of the case (a panic's location, a verifier error), and keeps up to eight inputs; `finding.txt` beside them gives the command that reproduces it in its tier and thread count. `replay` runs every recorded finding and corpus entry against the current build. `fingerprint` proves every fixture (the compiled test programs of `crates/prover/lean_vm_core/tests/compiled`) at every rate in every tier and prints one digest per proof: two machines or thread counts print the same lines. A finding triaged as benign goes in `suppressions.txt` (or `<out>/suppressions.txt`) as a prefix of `<target> <key>`, with a comment saying why.

`fuzz/mutants.sh` disables one native check at a time, fuzzes the mutant, and lists the checks whose removal no target noticed.

## How a case works

A target is a function of a `Source`: every choice it makes is read from a byte string, a prefix (empty, or a mutated corpus entry) followed by a tail from a seed, so the bytes it consumed replay it. A case that reaches a note (`ctx.note`: a fault, a rate, a table height, a verifier error, its peak heap's power of two) new to its target joins the corpus (`<out>/corpus/<target>/`). A cheap case peaking past `2^32` bytes is a finding. The binary's allocator fills each fresh allocation with `0xA5`, so a read before a write sees garbage.

`fuzz/` is a cargo-fuzz project (nightly) with one binary, `target`, running the target `LEANVM_FUZZ_TARGET` names on the same corpus:

```bash
cd fuzz && LEANVM_FUZZ_TARGET=decode-vm-proof cargo +nightly fuzz run -O --debug-assertions target ../fuzz-out/corpus/decode-vm-proof
```

A finding at or above `LEANVM_FUZZ_MIN_SEVERITY` (`medium` by default) is a crash to libFuzzer.

## Sanitizers

`fuzz/sanitize.sh` (Linux, nightly with `rust-src`) looks for memory errors and data races in the prover's `unsafe`: uninitialized buffers, the executor's pages, streaming copies, SIMD kernels and the thread pool. It builds with `-Zbuild-std` and runs, for `--duration` (1 hour by default), seeded from `--seed`'s corpus (`fuzz-out`):

- `asan`: the campaign built with AddressSanitizer over the decoders, the verifier and soundness targets, the kernels, the `isa` group, the layout and the schemes;
- `msan`: the campaign built with MemorySanitizer, tracking origins, over the targets that prove (the decoders, the soundness targets, the kernels, the `isa` group, the layout, aggregation at small shapes): a report is a read of memory never written, such as a buffer `uninit_vec` left unfilled;
- `tsan`: the campaign built with ThreadSanitizer over the targets that dispatch on the pool (its primitives, the pooled kernels, the executor's parallel segments, honest proofs), at 1 to `--tsan-max-threads` threads. TSan models the pool's atomics, so a report is a race to triage;
- `libfuzzer`: libFuzzer over the cheap decoders and verifier targets, each in turn, with AddressSanitizer and without.

```bash
fuzz/sanitize.sh --duration 1h --out fuzz-out/sanitize   # all four, the default --out
fuzz/sanitize.sh tsan --tsan-max-threads 8 --duration 30m  # one step
```

A sanitizer's report kills its worker, which the campaign records as a high finding keyed by the report's summary (`report --out fuzz-out/sanitize/address`); `repro` with the sanitized binary (`target/san-<address|memory|thread>/<host>/fuzz/leanvm-fuzz`) prints the report whole. libFuzzer's crashes are under `fuzz-out/sanitize/libfuzzer-<address|none>/<target>/`. The reports' stacks need `llvm-symbolizer` on `PATH`.

The sanitizers do not see `primitives::stream`'s non-temporal stores, which `core::arch` emits as inline assembly: AddressSanitizer would not check where they write, ThreadSanitizer would not count them as writes, and MemorySanitizer would take what they write as uninitialized. So the sanitized builds set `--cfg leanvm_sanitize`, under which they are plain copies.

## AArch64 under qemu

An x86-64 campaign never runs the AArch64 code: the NEON kernels, the `cfg(target_arch = "aarch64")` arms, the `armaes` and `armsha3` tiers, and the AArch64 assembly of the proved verifier. `fuzz/aarch64.sh` cross-compiles the campaign for `aarch64-unknown-linux-gnu` on an x86-64 Linux host and runs it under qemu's user mode, whose `-cpu max` has `aes` and `sha3`, so every tier runs:

```bash
sudo apt install qemu-user qemu-user-binfmt gcc-aarch64-linux-gnu clang && rustup target add aarch64-unknown-linux-gnu
fuzz/aarch64.sh --duration 1h --jobs 4 --max-threads 2 --x86 fuzz-out   # fuzz-out: an x86-64 campaign's --out
```

It builds with `cpu_tiers` and, given clang and an `llvm-objcopy` of LLVM 19 or later (the toolchain's `llvm-tools`), `diff_asm`, and the `kernels` group again per tier with the tier's features as the baseline. Then:

- `fingerprint` in every tier against the x86-64 one (a native build of the same tree, or `--x86-fingerprint FILE`), on qemu's `max` and again on a Cortex-A72, which lacks `sha3`, so `keccak256` takes its NEON backend without it: a differing line is a kernel computing differently on AArch64, a high finding;
- with `--x86`, the x86-64 campaign's corpus of the chosen targets is copied into `--out` (`fuzz-out-aarch64`) and replayed into `<out>/replay`, so each case that left a digest there (`same_everywhere`) leaves one here to compare, and the campaign runs on it (`--targets`: the kernels, the `isa` group, the cheaper soundness, diff, decoder and scheme targets, at `--timeout-scale 40`); beside it, `--no-sha3-jobs` workers (1 by default) fuzz the hashing targets on the Cortex-A72 (`<out>/no-sha3`); at the end, every digest both campaigns left is compared.

The workers are AArch64 executables the supervisor starts itself, so binfmt_misc must know `qemu-aarch64`; `QEMU_CPU=max` and `QEMU_LD_PREFIX=/usr/aarch64-linux-gnu` reach every one. `primitives::REBUILD_OVER_STORE` is false only on macOS, so the WHIR paths that store rather than rebuild run only in a campaign on Apple silicon. A finding reproduces with the same binary: `QEMU_CPU=max QEMU_LD_PREFIX=/usr/aarch64-linux-gnu target/aarch64/aarch64-unknown-linux-gnu/fuzz/leanvm-fuzz repro ...`.

## The bindings' C ABI

`bindings/fuzz/` is a cargo-fuzz project of its own (its own workspace, outside the bindings'), over the `lpq_*` functions of `bindings/native` that every managed binding calls. It cannot be a group here: `lean-pq` installs jemalloc as the global allocator, and so does this crate's binary. Each input is read on read-only pages between two inaccessible ones, so a read past either end of a buffer, or a write to it, faults, in the proved assembly too, which no sanitizer instruments.

| target | checks |
| ------ | ------ |
| `abi_calls` | sequences of calls with what the header allows: wrong lengths, null pointers with and without a length, counts whose bytes overflow, unaligned words and handle arrays, aliased outputs, null handles, handles shared by threads. Every call returns 0 or 1 with an error message exactly when 1, never 2 (a panic); outputs have their documented lengths and sorting; keys, caches, signatures, VRF proofs, commitments and openings round-trip and verify, and an edit does not; only a key's own cache loads; a commitment opens once, under threads too; `lpq_setup` refuses another thread count; in a forked child the prover's calls fail and verifying works, none hanging; the verifiers run on a 48 KiB stack; an aggregation an argument invalidates fails before it proves |
| `abi_signatures` | `lpq_xmss_verify` and `lpq_sphincs_verify` (the proved assembly on Linux) against `lean_xmss::verify` and `lean_sphincs::verify` on edited and mixed honest signatures |
| `abi_aggregate` | `lpq_aggregate_from_bytes` (the proved verifier assembly on Linux, behind the bindings' claim decoding, sorting and DA commitment) against `AggregateProof::verify` on edited bytes, claims, statements and DA commitments; an accepted aggregate proves an honest statement and reads back what it was given |

A finding panics with its severity first, as under "Oracles". The fixtures (signatures, a leanPCS opening, a blob, a leaf aggregate and a node over it) are built once and cached in `LPQ_ABI_FUZZ_CACHE`; `LPQ_ABI_FUZZ_THREADS` is the prover's thread count (1 by default), so build them first with more:

```bash
cd bindings/fuzz && RUSTFLAGS="-C target-cpu=native" cargo +nightly fuzz build -O --debug-assertions --fuzz-dir .
LPQ_ABI_FUZZ_CACHE=/tmp/abi LPQ_ABI_FUZZ_THREADS=4 cargo +nightly fuzz run -O --debug-assertions --fuzz-dir . abi_aggregate -- -runs=1
LPQ_ABI_FUZZ_CACHE=/tmp/abi cargo +nightly fuzz run -O --debug-assertions --fuzz-dir . abi_calls -- -max_len=4096
```

`cargo fuzz` sets `RUSTFLAGS`, so cargo ignores the flags of the bindings' `.cargo/config.toml`, and appends the `RUSTFLAGS` given. On Linux the build assembles the proved assembly, which needs `clang`.

## Hooks in the production crates

A malicious prover needs access no honest caller has. Each hook sits behind a `fuzzing` feature that only this crate enables, so a build without it compiles none of it. The hooks act in the build's own tier (`Tier::base`), not in a CPU tier's copy. A hook is armed on the calling thread, taken by the next prover there, and dropped after each case (`targets::disarm_all`).

- `fiat_shamir_prover::tamper`: rewrites each scalar the prover sends, grinding nonces included, after which it continues honestly from the challenges the forgery induces; or seeds the next transcript with another statement's.
- `lean_vm_core::cpu::tamper`: edits the committed witness between building and committing it. While it is armed, the bus check (`gkr`) lets the unbalanced products through, for the verifier to refuse.
- `lean_vm_core::cpu::__take_segment_loops`: counts the loops the executor ran as parallel segments, and those that merged.
- `pcs::whir::__set_keep_codeword_max_bytes`: lowers the size above which a codeword is not kept, so those paths run at small sizes; `pcs::whir::__corrupt_final_level`: corrupts the final WHIR level's message, which only the final queries can catch.
- `aggregation::fuzzing`: `forge_next` edits a node's hint streams before it is proved; `execute_next` stops it after its run, returning the run's stats. `lie_in_next_leaf` makes the next leaf defer a false bytecode claim, which only `AggregateProof::verify` can refuse.

## The Lean reference

`leanvm-fuzz lean-export` replays a corpus (and `--fresh N` new cases) and writes each program run and proof in the formats the Lean tools read; `fuzz/lean-diff.py` runs them in batches through the Lean specification's executor, verifier and prover (`leanvm-execute`, `leanvm-verify`, `leanvm-prove`, built in `formal/Proofs/lean_vm`) and keeps every case whose outcome differs from the Rust's:

```bash
leanvm-fuzz lean-export --targets isa- --corpus <corpus copy> --fresh 1000 --export E && touch E/DONE
python3 -I fuzz/lean-diff.py --lean formal/Proofs/lean_vm --jobs 10 --follow E
```

Runs that `formal/Spec/Prover/Execute.lean` documents as diverging (an undecodable instruction, a read of an unwritten cell, a stream given twice) count as agreement, and so does a run both sides fail, the Lean one for memory or time.

