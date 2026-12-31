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

## Oracles

| severity | meaning |
| -------- | ------- |
| critical | something false is accepted: a forged proof, opening or signature verifies |
| high     | something true is refused or computed wrong: an honest run does not prove or hangs, an honest proof fails, two implementations, tiers, thread counts or modes disagree |
| medium   | a crash, hang or unbounded allocation where the input deserves an error |
| low      | a behaviour worth a look |

Every honest proof (`honest::prove_honest`) is made in the worker's CPU tier and, now and then, again in another mode, whose bytes must be equal: another tier this build runs here, low-memory mode, or the build's own tier keeping no codeword. Some proofs also leave their digest under `<out>/cache/digests/v<PROTOCOL_VERSION>/` (`honest::same_everywhere`): a later process, in another tier, thread count or machine sharing the directory, must match it. Clear `digests/` after a change to the proof's bytes that keeps `PROTOCOL_VERSION`.

## Running a campaign

```bash
cargo leanvm-fuzz run --duration 24h                   # every target; forever without --duration
cargo leanvm-fuzz run --targets isa,soundness --jobs 8
cargo leanvm-fuzz report                               # what it found, worst first
fuzz/campaign.sh --duration 24h --tiers                # every CPU tier, per-tier kernel builds, a release build
```

`run` supervises `--jobs` worker processes, each given one target per time slice (`--slice`). A target gets at least its share of worker time (`--weights target=w,...`, 3 by default, 1 for `aggregate-forge`), and up to five times more while it reaches new notes. Each worker draws its CPU tier (`LEANVM_TIER`, among `--tiers`) and thread count (`LEANVM_NUM_THREADS`, up to `--max-threads`, unless `--threads`). A worker that panics, aborts, exceeds `--mem-limit-mb` or a case's timeout (`--timeout-scale`) is recorded against its case and replaced. Everything persists in `--out` (`fuzz-out`), and a restart resumes it.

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

## Hooks in the production crates

A malicious prover needs access no honest caller has. Each hook sits behind a `fuzzing` feature that only this crate enables, so a build without it compiles none of it. The hooks act in the build's own tier (`Tier::base`), not in a CPU tier's copy. A hook is armed on the calling thread, taken by the next prover there, and dropped after each case (`targets::disarm_all`).

- `fiat_shamir_prover::tamper`: rewrites each scalar the prover sends, grinding nonces included, after which it continues honestly from the challenges the forgery induces; or seeds the next transcript with another statement's.
- `lean_vm_core::cpu::tamper`: edits the committed witness between building and committing it. While it is armed, the bus check (`gkr`) lets the unbalanced products through, for the verifier to refuse.
- `lean_vm_core::cpu::__take_segment_loops`: counts the loops the executor ran as parallel segments, and those that merged.
- `pcs::whir::__set_keep_codeword_max_bytes`: lowers the size above which a codeword is not kept, so those paths run at small sizes; `pcs::whir::__corrupt_final_level`: corrupts the final WHIR level's message, which only the final queries can catch.
- `aggregation::fuzzing`: `forge_next` edits a node's hint streams before it is proved; `execute_next` stops it after its run, returning the run's stats. `lie_in_next_leaf` makes the next leaf defer a false bytecode claim, which only `AggregateProof::verify` can refuse.
