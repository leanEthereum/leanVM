# leanVM fuzzing

A fuzzer for the prover, the verifier and the public API, by priority:

1. **Liveness.** Every valid run within the proving caps must prove, verify, and give the same bytes in every CPU tier and at every thread count. A prover that refuses (a grind that fails, a layout it rejects), panics, hangs or makes a proof the verifier rejects is a High finding.
2. **Soundness.** A mutated proof, a forged transcript message or a wrong statement must be rejected: an acceptance is Critical.
3. **Robustness.** Every decoder of what a peer sends (proofs, aggregates, claims, signatures, LeanDA) returns an error, never a panic, a hang or an unbounded allocation.

`cargo leanvm-fuzz list` prints the targets, each with its cost and what it checks. They come in groups, each a feature of this crate: `isa` (random and edge-case bytecode into the VM), `soundness`, `decoders`, `aggregation` (the public aggregation API), `kernels` (the prover's kernels against plain references).

## Running a campaign

```bash
cargo leanvm-fuzz run --duration 24h                   # every target; forever without --duration
cargo leanvm-fuzz run --targets isa,soundness --jobs 8
cargo leanvm-fuzz report                               # what it found, worst first
fuzz/campaign.sh --duration 24h --tiers                # every CPU tier, a release-profile worker, --libfuzzer-jobs N
```

`run` is a supervisor: it starts `--jobs` worker processes, gives each one target for a time slice (`--slice`), and schedules by power: each target gets at least its share of worker time (`--weights target=5,...`; 3 by default, 1 for `aggregate-forge`, since the guest is proved correct in Lean), and one whose time keeps reaching new behaviour earns up to five times more. Each worker draws its CPU tier (`LEANVM_TIER`, among `--tiers`, by default every tier this build runs here) and its thread count (`LEANVM_NUM_THREADS`, among 1, 2, 3, 5, 8, 16 and 32 up to `--max-threads`, whatever the cores, unless `--threads`). One case in twenty replays a corpus entry unmutated. A worker that panics, aborts, overflows its stack, exceeds `--mem-limit-mb`, or spends longer on one case than its target's timeout (`--timeout-scale`) is recorded against the case it announced, and replaced; a hang is High. Everything persists in `--out` (`fuzz-out`): a restart resumes the corpus and findings under a new seed (`--seed` fixes it).

`cargo leanvm-fuzz` builds with the `fuzz` profile: release speed with `debug_assert!` and overflow checks on. On a new machine, `LEANVM_FUZZ_SELFTEST=1 cargo leanvm-fuzz run --targets selftest --duration 3m --mem-limit-mb 4096` checks that every kind of failure is caught: each `selftest-*` target fails one way on purpose.

### CPU tiers

The prover runs one copy per CPU tier (`crates/tiers`, `dispatch`). A build holds tiers only above its own baseline, so a campaign over them builds with `cpu_tiers`, the tier wrapper and a low baseline, as `fuzz/campaign.sh --tiers` does:

```bash
RUSTFLAGS="-C target-cpu=x86-64" RUSTC_WRAPPER=$PWD/scripts/tier-rustc \
  cargo build --profile fuzz -p leanvm-fuzz --features cpu_tiers --target-dir target/tiers
```

Every honest proof (`honest::prove_honest`) is made in the worker's tier, and now and then again in another mode, whose bytes must be equal: another tier this build runs here (`dispatch::__with_tier`), low-memory mode, or the build's own tier keeping no codeword at any size (`pcs`'s `fuzzing` hook). Some proofs also leave their digest under `<out>/cache/digests/v<PROTOCOL_VERSION>/` (`honest::same_everywhere`): a later process, in another tier or thread count, replaying the same case must match it, and a campaign directory copied between machines compares them too. Clear `digests/` after a change to the proof's bytes that keeps `PROTOCOL_VERSION`.

## Triage

```bash
cargo leanvm-fuzz report [--fail-on high]
cargo leanvm-fuzz repro <target> --input fuzz-out/findings/<severity>/<target>/<key>/case-<n>.bin
cargo leanvm-fuzz minimize <target> --input <case file>
cargo leanvm-fuzz replay [--findings-only | --corpus-only] [--fail-on medium]
cargo leanvm-fuzz fingerprint [--compare <file>]
```

A finding is deduplicated by its key, which names the bug and nothing of the case (a panic's location, a verifier error), and keeps up to eight inputs. `finding.txt` beside them has the key, the first detail and the command that reproduces it in the environment (tier, threads) it was seen in. `repro` replays a case in one process with panics printed; `minimize` shrinks an input while the key reproduces; `replay` runs every recorded finding and corpus entry against the current build, a regression gate after a fix.

| severity | meaning |
| -------- | ------- |
| critical | something false is accepted: a forged proof verifies |
| high     | something true is refused or computed wrong: an honest run does not prove or hangs, an honest proof fails, two implementations or two tiers disagree |
| medium   | a crash, hang or unbounded allocation where the input deserves an error |
| low      | a behaviour worth a look |

A finding triaged as benign goes in `crates/fuzz/suppressions.txt` (or a campaign's `<out>/suppressions.txt`) as a prefix of `<target> <key>`, with a comment saying why: it is still recorded, under `findings/suppressed/`, and no longer counts.

`fingerprint` proves every honest fixture (the Lean back end's test programs, `crates/prover/lean_vm_core/tests/compiled`) at every rate in every tier this build runs here, fails if two tiers differ, and prints one digest per proof. Proofs are deterministic, so two machines (NEON, AVX2, AVX-512) and two thread counts print the same lines; `--compare` diffs against another run's.

`fuzz/mutants.sh` measures the soundness targets: it disables one check of `crates/verifier` at a time, fuzzes the mutant, and lists the checks whose removal no target noticed.

## How a case works

A target is a function of a `Source`: every choice it makes is read from a byte string. A case is a prefix (empty, or a corpus entry mutated AFL-style) followed by an endless tail from a seed, so `(prefix, seed)` replays it, and the bytes it consumed replay it with no seed. Targets note the behaviours they reach (`ctx.note`: a fault, a rate, a table height, a verifier error); a case reaching a note new to its target joins the corpus (`<out>/corpus/<target>/`), the coverage signal on a stable toolchain. Each case also notes the power of two its peak heap falls in, so the campaign climbs toward expensive inputs, and a cheap case past 4 GiB is a finding. The binary's allocator fills every fresh allocation with `0xA5`, so a read before a write sees garbage, as under jemalloc, rather than a zero page.

## libFuzzer

`fuzz/` is a cargo-fuzz project (nightly, `cargo install cargo-fuzz`) with one binary, `target`, that runs the target `LEANVM_FUZZ_TARGET` names on the same corpus directories:

```bash
cd fuzz && LEANVM_FUZZ_TARGET=decode-proof cargo +nightly fuzz run -O --debug-assertions target ../fuzz-out/corpus/decode-proof
```

A finding at or above `LEANVM_FUZZ_MIN_SEVERITY` (`medium` by default) is a crash to libFuzzer. `LEANVM_FUZZ_DIR` is the targets' cache directory, `LEANVM_FUZZ_DEPTH` their depth.

## The hooks

A malicious prover needs access no honest caller has, behind a `fuzzing` feature that only this crate enables: `fiat_shamir_prover::tamper` rewrites a scalar the prover sends, after which it continues honestly from the challenges the forgery induces (in the build's own tier only), and `aggregation::fuzzing` edits a node's hint streams. `targets::disarm_all` drops a hook no prover took after each case.
