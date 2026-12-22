---
name: formal-prover-asm-repair
description: Bring leanVM's machine-code proofs of the prover's Fiat-Shamir transcript (`formal/Proofs/lean_prover_asm`, on their statement `formal/Bridge`) back to green after a change to `crates/fiat_shamir_prover/src/state.rs`, `crates/keccak256`, `formal/Bridge/rustc/mem.rs`, `formal/Bridge/rustc/transcript.rs`, the pinned compiler, or Kraken. Use when `formal/Bridge/rustc/build-transcript.sh --check`, `aligns.sh --check`, `shared.sh`, `faithful.sh`, `transcript-kat.sh --check`, `prover-check.sh`, `empirical-check.sh`, `test-gates-mutation-transcript.sh`, `formal/check-all.sh lean_prover_asm` or `lean-prover-asm-formalization` fails.
---

# Repair the machine-code proofs of the prover's transcript

The theorems in `formal/Proofs/lean_prover_asm` are about the exact x86-64 and AArch64 assembly that the pinned `rustc` (`formal/Bridge/rustc/rust-toolchain.toml`) emits from `crates/fiat_shamir_prover/src/state.rs`, `crates/keccak256`, `formal/Bridge/rustc/mem.rs` and `formal/Bridge/rustc/transcript.rs`. `formal/Bridge/rustc/SHA256SUMS-transcript` pins that assembly. A change that alters a pinned file fails `formal/Bridge/rustc/build-transcript.sh --check` until the assembly, `SHA256SUMS-transcript` and the affected proofs change together. Paths below are from `formal/Proofs/lean_prover_asm` unless they start with `formal/` or `crates/`.

In this tree the pin is frozen: `state.rs` is #1205's split of `crates/fiat_shamir_prover`, which this tree does not have (the crate is `crates/prover/fiat_shamir_prover`). `build-transcript.sh`, `scripts/transcript-kat.sh` and the `pin` part of `run/test-gates-mutation-transcript.sh` cannot run, and neither the gate nor CI runs them (`formal/check-all.sh`, `lean_prover_asm`). Steps 1 and 8's `--check` do not apply; repair against the committed assembly, whose hashes `ingest/faithful.sh` still checks.

The statements and what they read are in `formal/Bridge` (`ProverAsm/Statement/Transcript/`, the ingested programs `NativeRustcProver{X64,Arm}/Transcript/Code/`, the pinned assembly and its sources in `rustc/`), with the signature verifiers'; the proofs are in `formal/Proofs/lean_prover_asm`. The package builds on `formal/Proofs/lean_sig_asm`: it places the `keccak_f`, `memcpy` and `memset` programs that `formal/Bridge` ingests for the signature verifiers and calls the contracts that project proves of them. A change that moves one of those functions is repaired there first, by `.agents/skills/formal-sig-asm-repair/SKILL.md`, and this skill starts once `formal/Proofs/lean_sig_asm` builds.

Never weaken a statement in `formal/Bridge/ProverAsm/Statement/` to make a proof pass, and never add a hypothesis to an end lemma. Never bypass `SHA256SUMS-transcript`, `escape-scan.py`, `lakefile-scan.py`, `statement-scan.py --codeowners .github/CODEOWNERS formal`, or the kernel replay. Read `README.md` and `TCB.md` of the package first: they say what each statement means and what each gate checks.

**Done means:** every command of step 9 passes, and the axiom checks print only `[propext, Classical.choice, Quot.sound]` (`[propext]` for `stateBytes_exists`).

The steps follow the order the proof is built in. Stop at the first one that fails, repair it, and go on.

## 1. Diagnose what moved

Run the reproducibility check first:

```bash
formal/Bridge/rustc/build-transcript.sh --check
```

If it passes, the assembly did not move: go to step 4 to diagnose a Lean or dependency failure (a Kraken or Lean bump, a change in `formal/Proofs/elf` or `formal/Proofs/lean_sig_asm`), or to step 8 if only the known answers fail.

If it fails, see which functions changed:

```bash
formal/Bridge/rustc/build-transcript.sh --pin
git diff --stat formal/Bridge/rustc/asm/
```

Classify the diff before you touch a proof. Compare one function in the old and the new file, ignoring the numbering of local labels:

```bash
git show HEAD:formal/Bridge/rustc/asm/transcript-x86_64.s | awk '/^transcript_observe:/,/\.size\ttranscript_observe/' | sed -E 's/\.LBB[0-9]+_/.LBB_/g' >/tmp/old.s
awk '/^transcript_observe:/,/\.size\ttranscript_observe/' formal/Bridge/rustc/asm/transcript-x86_64.s | sed -E 's/\.LBB[0-9]+_/.LBB_/g' >/tmp/new.s
diff /tmp/old.s /tmp/new.s | head
```

- **No proved function moved** (a panic location's line number, an anonymous constant label, `transcript_keccak_f`): run steps 2, 3 and 9, and commit the new assembly and `SHA256SUMS-transcript`. An edit above `absorb`'s `assert!` in `state.rs` does this on AArch64, whose assembly holds that line's number.
- **A shared function moved** (`keccak_f`, `memcpy`, `memset`): `ingest/shared.sh` fails until `formal/Bridge/rustc/SHA256SUMS` pins the same instructions for the signature verifiers. Repair `formal/Proofs/lean_sig_asm` first. If its contracts (`keccakF_spec`, `Mem.Memcpy.memcpy_spec`, `Mem.Memset.memset_spec`) keep their statements, the entry points here need a build and no more. A changed stack budget of `keccak_f` changes `keccakFCallSize` in `formal/Bridge/ProverAsm/Statement/Transcript/{X64,Arm}.lean`, a statement change.
- **An entry point moved**: repair it by steps 5 and 6, one architecture at a time. Each entry point's proof is independent of the others given `Frame.lean`, `Rodata.lean` and `Common.lean`.
- **`keccak_f` is no longer called** (rustc inlined it into an entry point, or the assembly has no function of that name): the proofs cannot use `formal/Proofs/lean_sig_asm`'s contract. Check that `formal/Bridge/rustc/build-transcript.sh` still passes `-Z inline-mir=no` under `RUSTC_BOOTSTRAP=1` and that `formal/Bridge/rustc/transcript.rs` still exports `transcript_keccak_f`, the second caller that keeps LLVM from inlining it. A compiler that inlines it all the same needs a decision from the owners, not a local fix.
- **The layout of the state changed** (the size, an offset, the tag of `ground`): step 4.
- **A step's meaning changed** (`state.rs` computes another sponge): the specification is the verifier's, `formal/Spec/Verifier/Transcript.lean`. A protocol change lands there first, with the Rust verifier and the other proofs (`.agents/skills/formal-repair/SKILL.md`); `formal/Bridge/ProverAsm/Statement/Transcript/Spec.lean` names its transitions and changes only if their names or arguments do. Then step 4.
- **The ABI changed** (an argument, a new entry point): update the `# Safety` text in `formal/Bridge/rustc/transcript.rs` and the statement files, which need a review by their owners in `.github/CODEOWNERS`. A new entry point needs its code module (`ingest_x64_fn` and its AArch64 form, as in `formal/Bridge/NativeRustcProver{X64,Arm}/Transcript/Code/`), its printer mode in `cli/PrintTranscriptCode{X64,Arm}.lean` and `ingest/faithful.sh`, its statements, its three proof modules, its fields in `Theorems` and the root theorems, its witness, its lines in `scripts/transcript-kat` and `cli/CheckTranscriptKat.lean`, its step in `run/replay-kat.c`, and its mutants in `run/test-gates-mutation-transcript.sh`.

A change to the compiler or its flags moves the assembly of `formal/Proofs/lean_sig_asm` too: both scripts read `formal/Bridge/rustc/rust-toolchain.toml`, and `formal/Bridge/rustc/build-transcript.sh` repeats the flags of `formal/Bridge/rustc/build.sh`. Keep the two scripts' flags the same, apart from `-Z inline-mir=no`.

## 2. Regenerate the alignment files

```bash
formal/Proofs/lean_prover_asm/ingest/aligns.sh
formal/Proofs/lean_prover_asm/ingest/aligns.sh --check
```

`aligns.sh` writes `formal/Bridge/rustc/asm/transcript-{aarch64,x86_64}.aligns`, which the ingestion reads beside each assembly file. It needs `clang` and `llvm-readelf`.

## 3. Check the shared functions and the ingestion

```bash
formal/Proofs/lean_prover_asm/ingest/shared.sh
formal/Proofs/lean_prover_asm/ingest/faithful.sh
```

`shared.sh` fails when this assembly's `keccak_f`, `memcpy`, `memset` or round constants are not those of `formal/Bridge/rustc/asm/signatures-*.s`: see "A shared function moved" above. `faithful.sh` builds the printers, so it needs the `Code` modules to elaborate. If it or the build of a `Code` module fails on a new instruction form or directive, read `formal/Bridge/RustcIngest/` and `formal/Bridge/Elf/Binary/Decode{X64,Arm}.lean`, and add the support there with a `BinaryTest` case (`formal/Proofs/elf/Elf/{X64,Arm}/BinaryTest.lean`) before you repair proofs, as the leanSPHINCS skill says. If an entry point calls a function that is neither `keccak_f`, `memcpy`, `memset` nor a panic entry, `faithful.sh` rejects the call: the function needs a proved contract and a `Placed` hypothesis in the statement, which is a statement change.

## 4. The layout and the model

Build the architecture-independent part first:

```bash
(cd formal/Bridge && lake build ProverAsmStatement)
(cd formal/Proofs/lean_prover_asm && lake build NativeProver)
```

- `formal/Bridge/ProverAsm/Statement/Transcript/Layout.lean`: `stateSize`, `lanesOffset` and `StateBytes` are the layout the pinned compiler gives `FiatShamirState<[u64; 3]>`. Read the new offsets from the pinned assembly (the stores of `transcript_new`, the loads of `transcript_sample`), on both targets. A changed constant is a statement change that the owners review. If the two targets no longer agree, `StateBytes` needs an architecture's form, which the owners decide.
- `NativeProver/Transcript/Model.lean`: the steps of `state.rs` on the lanes, the count and the challenge, and `holds_seeded`, `holds_observed`, `holds_sampled`, `holds_nonceBound`. Repair it when a step's order of operations changed, against the sponge `Spec.lean` names.
- `NativeProver/Transcript/Layout.lean` and `Bytes.lean`: `stateBytes_of_holds`, `holds_of_stateBytes` and the writes on the 240 bytes. They follow `Layout.lean`'s constants.

A proof over the machine code that is made against a wrong layout or model is wasted: finish this step and step 8's `check-transcript-kat` before step 5.

## 5. The entry points, one architecture at a time

Build in order to find the first failing module:

```bash
(cd formal/Proofs/lean_prover_asm && lake build NativeRustcProverX64)
(cd formal/Proofs/lean_prover_asm && lake build NativeRustcProverArm)
```

To see every failure of one run, build with `cd formal && python3 -I lake-build.py Proofs/lean_prover_asm --keep-going`. It reports the failed modules of one layer only: a module that imports a failed one is blocked, not built.

Repair order in `NativeRustcProver{X64,Arm}/Transcript/Proof/`:

1. `Common.lean`, `Rodata.lean`, `Frame.lean`: what every entry point shares. `Frame.lean` moves only with the statement's `Returns`, `confine` and hypotheses; `Rodata.lean` with `keccak_f`'s contract (`RcAt`).
2. For each moved entry point, here `transcript_observe`, three modules in this order:
   - `ObserveExec.lean`: the symbolic states each block starts from (`entryS` and the others) and the executor's results (`run_b<k>`). Read the new prologue for the frame size, the pushed or saved registers and their slots, then the block list (`b0`, `b1`, ...) of the ingested program, and rewrite the module docstring's map before any proof: the other two modules are stated against it.
   - `ObserveInv.lean`: the contract (`ObservePre`, `ObservePost`), the addresses as numbers (`Geo`, `geo_of`), what the states keep between blocks, and the blocks' places and labels (`hb<k>`, `lbl_*`). Fix the frame offsets and the register names here first; the errors that remain in the third module are the real ones.
   - `Observe.lean`: the contract proved (`observe_spec`) from `keccak_f`'s, then `observe_confined` and `observe_correct`. Keep the two end lemmas' statements: they are the fields of `Theorems`.
3. `transcript_new` on x86-64 has `NewState.lean` between `NewInv.lean` and `New.lean`: the state it builds in its frame.

What to expect of each entry point: `transcript_new` builds the state in its frame and copies it out (x86-64 through the GOT slots of `memset` and `memcpy`; AArch64 with `bl memcpy` and no `memset`); `transcript_observe` and `transcript_absorb_nonce` test the tag of `ground` against 0 and trap otherwise, which `noGround` excludes; they reach `slice_index_fail` only with a count over four, which `StateBytes` excludes; `transcript_sample` tests the tag against 1. A branch that the old code did not have needs a hypothesis that excludes it or a proof of both arms, never a new hypothesis in the statement without the owners.

If a stack budget changed, `newStackSize`, `observeStackSize`, `sampleStackSize` or `absorbNonceStackSize` in `formal/Bridge/ProverAsm/Statement/Transcript/{X64,Arm}.lean` states the new number: a statement change that the owners review, with the numbers in `README.md` and `TCB.md`.

The two architectures read `observe` on the state's bytes through different definitions (`absorbBytes` on x86-64, `observeBytes` on AArch64). Repair each against `NativeProver.Transcript`'s model; do not port one architecture's proof to the other to save a repair.

Before you delete or copy a lemma: the package imports `formal/Proofs/lean_sig_asm`'s lemmas and restates only those that are `private` there or sit in a module that imports a verifier's proofs (`TCB.md`, "Inside the proofs"). A new copy needs the same reason in its docstring.

## 6. The root theorems

```bash
(cd formal/Proofs/lean_prover_asm && lake build ProverAsm)
```

`ProverAsm/Transcript/{X64,Arm}.lean` assemble `theorems_hold` from the eight end lemmas. Their `#guard_msgs` on `#print axioms` must still show the three axioms.

## 7. The witnesses

```bash
(cd formal/Proofs/lean_prover_asm && lake build ProverAsmWitness)
```

`ProverAsm/Witness/{X64,Arm}.lean` place the programs on a synthetic layout (`lay`, no linked file's) and give each entry point an entry state that meets its hypotheses. They break when a hypothesis, a stack budget, a region or the list of placed programs changed: move the entry state's addresses so that the new regions are apart, and keep `theorems_apply` applying every field of `theorems_hold`. `ProverAsm/Witness/Layout.lean` (`stateBytes_exists`) follows `StateBytes`.

## 8. The known answers

```bash
formal/Proofs/lean_prover_asm/scripts/transcript-kat.sh --check
(cd formal/Proofs/lean_prover_asm && lake build check-transcript-kat && .lake/build/bin/check-transcript-kat scripts/transcript_kat.txt)
```

If `--check` fails, the crate prints other states than the committed ones: run `scripts/transcript-kat.sh` and read the diff of `scripts/transcript_kat.txt` before you commit it. A changed `layout` line means the host compiler's layout moved, which says nothing certain of the pinned compiler's: compare with the pinned assembly (step 4). `cli/CheckTranscriptKat.lean` compiles the statement's steps with the fast Keccak of `formal/Proofs/fast` (`fast_copy_modules`): `formal/tools/fast-check.sh` fails when a step it runs reaches the statement's Keccak without its copy. If `check-transcript-kat` reports a mismatch, the Lean specification or `StateBytes` disagrees with the Rust: repair `Layout.lean` or the model, not the vectors. `run/prover-check.sh` expects the checker's summary line with the number of lines: update it there when the helper prints more or fewer.

Then run the pinned assembly on the vectors:

```bash
formal/Proofs/lean_prover_asm/run/empirical-check.sh
```

It links each `formal/Bridge/rustc/asm/transcript-*.s` with `run/replay-kat.c` and replays the steps through the four entry points, on the processor where this is Linux on that architecture and under Unicorn where `python3` has `unicorn` (`PYTHON` names another interpreter); it names the runs it skips, and `--strict`, which CI passes, fails on one. A mismatch after a repair that the proofs accept means the vectors and the assembly are of different sources: print the vectors again. Its mutant names one instruction of `transcript_observe` in each file, the store of the word that ends a scalar: after a re-pin that moves it, update the instruction's text in the script.

The helper (`scripts/transcript-kat/`) builds against this repository's crates with the stable toolchain. If `state.rs` gains a dependency or an item the helper names, update `scripts/transcript-kat/src/main.rs` and `scripts/Cargo.lock`.

## 9. Run the full gate

```bash
formal/check-all.sh lean_prover_asm
formal/tools/test-statement-scan.sh
formal/tools/test-kernel-replay.sh
```

`formal/check-all.sh lean_prover_asm` runs the scanners, `formal/Bridge/rustc/build-transcript.sh --check`, the build with the witnesses and the executables, `aligns.sh --check`, `shared.sh`, `faithful.sh`, `run/test-gates-mutation-transcript.sh`, `run/prover-check.sh`, `run/empirical-check.sh`, the axiom footprints, `formal/tools/fast-check.sh` on the executables and `formal/tools/kernel-replay.sh` on `formal/Bridge` and the package. It needs `rustup`, `cargo`, `clang` with the two musl targets, an LLVM linker and `llvm-readelf`.

`run/test-gates-mutation-transcript.sh` names lines of `state.rs`, of the pinned assembly, of the ingested programs, of the alignment files and of the statement files. After a re-pin its mutants may no longer apply: a mutant that reports `broken` names a line that moved. Update the old and new text of that mutant to the same change on the new line, and never drop a mutant to make the test pass. A hypothesis mutant that changes from `rejected` to `proved` means a proof stopped reading that hypothesis: find out why before you mark it `proved`, and record the reason in the script and in `TCB.md`, "The hypothesis no proof reads". Run one part alone with `run/test-gates-mutation-transcript.sh statement` (or `pin`, `compare`, `shared`, `aligns`, `kat`).

A module that you add to `formal/Bridge` for the statements to import needs its name in `formal/tools/statement-scan.py` (`BRIDGE_MODS`, or a prefix of `BRIDGE_STATEMENTS` or `BRIDGE_CODE`) and a library of `formal/Bridge/lakefile.toml` that builds it; the root theorems of a new block of statements need an owner in `.github/CODEOWNERS`, so that `statement-scan.py --codeowners .github/CODEOWNERS formal` passes. A change to a file of `formal/Bridge` changes its line count in the root `README.md` (`python3 formal/tools/loc.py --check`). If the statement, a stack budget, a gate or the list of what is trusted changed, update `README.md` and `TCB.md` of the package in the same change, and run `python3 -I formal/tools/docnames.py` for the names they cite.
