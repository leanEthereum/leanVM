# What the prover transcript's machine-code proofs trust

This page lists what stands between the Lean theorems of `formal/lean_prover_asm` and the Fiat-Shamir transcript of a prover that runs. Each claim has one of three labels. **Proved**: a Lean theorem whose axioms are `propext`, `Classical.choice` and `Quot.sound`. **Checked**: a script, a test or an executable check that runs on concrete inputs or artifacts, and can miss a case. **Trusted**: no proof and no check. [`README.md`](README.md) says which build is proved, lists the statement files, and says how to run the gates.

## What is proved

`ProverAsm.Transcript.X64.theorems_hold` and `ProverAsm.Transcript.Arm.theorems_hold` prove the records `ProverAsm.Statement.Transcript.X64.Theorems` and `ProverAsm.Statement.Transcript.Arm.Theorems`, eight fields each: a `Correct` and a `Confined` statement for each of `transcript_new`, `transcript_observe`, `transcript_sample` and `transcript_absorb_nonce`. `ObserveCorrect` states the following for one architecture. Take any Kraken `Host` in which the programs `transcript_observe` and `keccak_f` are `Placed`. Take any sponge, any scalar and any entry state that meets `ObserveHyps`: `StackOk` for a stack of `observeStackSize` bytes (336 on x86-64, 240 on AArch64); the round constants (`roundConstsBytes`, the bytes rustc's assembly holds at their label) at their label; at the first argument 240 mapped bytes that are a state of the sponge (`StateAt`, `StateBytes`), with no grind's challenge waiting; at the second argument the 24 bytes of the scalar; the state apart from the stack, the round constants and the scalar; on x86-64 the return address at `rsp`, and on AArch64 a return address in `X30` at no directive of the two programs (`RetOutside`). Then every execution from the entry of `transcript_observe` under Kraken's `step1` reaches a state in which:

- the program counter is the return address: on x86-64 the one at `rsp` at entry, with `rsp` 8 bytes higher; on AArch64 the value of `X30` at entry;
- the 240 bytes at the first argument are a state of `observed sponge x`, the verifier's `absorb` of the scalar with the tag of a sent scalar;
- every byte outside those 240 and the stack frame below the entry stack pointer holds its entry value;
- the callee-saved registers hold their entry values, with `zmms` and `df` on x86-64 and `SP` on AArch64.

The other fields of `Theorems`:

- `newCorrect`: `transcript_new`, with `memcpy` placed too and on x86-64 `memset`, from a writable state and two digests of 32 bytes, leaves a state of `seeded iv publicInput`, the sponge the verifier's run starts from. Its stack is `newStackSize` (624 on x86-64, 528 on AArch64), and on x86-64 it reads the `GotAt` slots of `memset` and `memcpy`.
- `sampleCorrect`: `transcript_sample`, from a state of any sponge and 24 writable bytes at the second argument, leaves the challenge `(sampled sponge).1` there and a state of `(sampled sponge).2`, the verifier's `squeeze`. Its stack is `sampleStackSize` (320 on x86-64, 224 on AArch64).
- `absorbNonceCorrect`: `transcript_absorb_nonce`, from a state with no grind's challenge waiting and a nonce in the second argument register, leaves a state of `nonceBound sponge nonce`, the verifier's `absorbNonce` on the scalar whose first limb is the nonce. Its stack is `absorbNonceStackSize` (320 on x86-64, 224 on AArch64).
- `newConfined`, `observeConfined`, `sampleConfined`, `absorbNonceConfined`: the same conclusions from the entry state with all memory outside the declared stack, state, input, output, `.rodata` and (x86-64) GOT regions removed (`confine`), and that state has no byte outside them (`Unmapped`). The two fields of an entry point are proved one from the other: the `Confined` lemma from the contract, the `Correct` lemma from it by the frame of a confined run. No theorem states their equivalence.

`ProverAsm.Witness.{X64,Arm}.new_hypotheses_hold_together`, `observe_hypotheses_hold_together`, `sample_hypotheses_hold_together` and `absorb_nonce_hypotheses_hold_together` (library `ProverAsmWitness`) prove that on one `Host` the programs of each entry point are placed and a concrete entry state meets its hypotheses, so no statement is vacuous there. `theorems_apply` applies every field of `theorems_hold` to those states. `ProverAsm.Witness.stateBytes_exists` proves that every sponge with at most `rateScalars` scalars waiting has bytes that are a state of it.

Proved on the way, and read by both architectures: `NativeProver.Transcript.holds_seeded`, `holds_observed`, `holds_sampled` and `holds_nonceBound` (the steps of `state.rs` on lanes are the verifier's `Sponge` transitions), `stateBytes_of_holds` and `holds_of_stateBytes` (`StateBytes` is the bytes of the model's three values), and `NativeRustcProver{X64,Arm}.Transcript.rcAt_of_callHyps` (the statement's round constants meet the contract of `keccak_f`). In `formal/lean_sig_asm`: the contracts of `keccak_f`, `memcpy` and `memset` on the programs the statements place.

## From the prover to the CPU

| Layer | Status | Evidence |
| --- | --- | --- |
| A prover that runs (`lean_vm`, the bindings) | not covered | Nothing links or ships the proved instructions (next section). |
| `ProverState`, `grind`, `from_label`, `sample_vec`, `merkle.rs` | not covered | The crate's tests. No statement here names them. |
| `FiatShamirState<F>` at `verifier::E` | trusted, checked by a test | `the_state_over_limbs_is_the_state_over_e` in `crates/fiat_shamir_prover/src/lib.rs` compares a run of the four steps over `E` with the same run over `[u64; 3]`. |
| `transcript_new`, `transcript_observe`, `transcript_sample`, `transcript_absorb_nonce` at `[u64; 3]`, as the pinned build compiles them | proved | The fields of `Theorems`. `#guard_msgs` on `#print axioms` in `ProverAsm/Transcript/{X64,Arm}.lean`, `run/prover-check.sh` and the axiom footprint step of `.github/workflows/prover-asm-proofs.yml` pin the three axioms. |
| `keccak_f`, `memcpy`, `memset` | proved in `formal/lean_sig_asm`, checked to be the same code | `keccakF_spec`, `Mem.Memcpy.memcpy_spec`, `Mem.Memset.memset_spec` on the programs ingested from `signatures-*.s`. `rustc/ingest/shared.sh` compares this assembly's copies with them. |
| Specification | trusted, checked | `seeded`, `observed`, `sampled`, `nonceBound` (`ProverAsm/Statement/Transcript/Spec.lean`) are the verifier's `seedInput`, `absorb`, `squeeze` and `absorbNonce` (`formal/Statement/Verifier/Transcript.lean`) at `keccakF1600`: no private model stands in the statement. `check-transcript-kat` runs them, compiled, on the known answers of `crates/fiat_shamir_prover` (`scripts/transcript_kat.txt`). |
| Layout | trusted, checked | `StateBytes` (`ProverAsm/Statement/Transcript/Layout.lean`). The proofs fix it against the pinned assembly; the known answers compare it with the host compiler's (below). |
| Statement files | trusted, checked | `ProverAsm/Statement/` and its local import closure, read by the owners in `.github/CODEOWNERS`. `formal/tools/statement-scan.py --codeowners .github/CODEOWNERS formal` checks that the closure imports no proof and that `CODEOWNERS` covers it, with the root theorems `ProverAsm/Transcript/{X64,Arm}.lean`. |
| Symbolic executor and framing | proved | In `formal/elf`: `exec_sound` in `Elf.{X64,Arm}.Sym.Sound`, `Elf.MemMono`, `Elf.{X64,Arm}.Frame`. |
| Assembly ingestion | trusted, checked | `formal/elf/RustcIngest/` and Kraken's parsers turn the `.s` text into the programs `NativeRustcProver{X64,Arm}.Transcript.{New,Observe,Sample,AbsorbNonce}.code`. `rustc/ingest/faithful.sh` prints each program back with Kraken's printers, assembles both texts with `clang` and compares the entry point's bytes and relocations (`rustc/ingest/compare.py`, over that of `formal/lean_sig_asm`). It trusts the printers, the assembler and the two `compare.py`, and compares a callee and a panic entry by name only. |
| Kraken semantics | trusted | No check runs these four entry points against a processor or an emulator. The comparisons of `formal/lean_sig_asm` (`run/empirical-check.sh` there) cover the instructions its own code executes, `keccak_f`, `memcpy` and `memset` among them. |
| `rustc` | not trusted for the result | The theorems are about `rustc`'s output. `rustc/build.sh --check` checks that the checked-out Rust reproduces the pinned assembly. |
| Assembler, linker, loader | not reached | No file is linked. The theorems hold for any `Host` that places the programs, and nothing checks that a file's bytes are such a `Host`. |
| CPU and operating system | trusted | Page permissions, faults, signals and preemption are outside the model (below). |
| Lean kernel, compiler and runtime | trusted, checked | The kernel checks the theorems. `formal/tools/kernel-replay.sh` replays every module of the package, and the modules of its import closure in Kraken, in `check-all.sh` and in `lean.yml`'s nightly and manual runs, not on a pull request. `check-transcript-kat` and the printers are compiled Lean, so the Lean compiler is trusted for them. |

### Proof escapes

As in `formal/lean_sig_asm`: `formal/tools/escape-scan.py` rejects the text of the known escapes, `formal/tools/lakefile-scan.py` rejects kernel-skipping options in the lakefiles of the projects and of the fetched packages, and the kernel replay is the check that a text scan cannot replace. CI runs the replay nightly, so a pull request can merge with a kernel skip that the next nightly run rejects.

## The build

- **Checked: the assembly is this commit's Rust.** `rustc/build.sh --check` builds the two files in two fresh trees at different depths and compares them with `rustc/SHA256SUMS` and with the committed `rustc/asm/*.s`.
- **Trusted, checked by a test: the limbs are `E`.** The code is compiled at `F = [u64; 3]`, the three limbs of a scalar: `rustc/transcript.rs` takes `state.rs` as a module, and `verifier`, which defines `E`, needs `std`. The crate's test `the_state_over_limbs_is_the_state_over_e` compares the state over `[u64; 3]` with the one over `verifier::E` on one run of the four steps. A test, not a proof, connects the two, and so connects the proved code to what `ProverState` runs.
- **Trusted: the prover runs this code.** Nothing links the pinned assembly into a prover. The prover's build compiles `state.rs` at `verifier::E` with the workspace's flags and target features, in both prover trees and every CPU tier, and those are other instructions. No linked-ELF checker reads a file for these entry points, and no binding calls them. The theorems are about the pinned assembly only.
- **An unstable compiler flag.** `rustc/build.sh` passes `-Z inline-mir=no` on the entry crate, under `RUSTC_BOOTSTRAP=1`, which lets the pinned stable compiler take the option. Without it rustc's MIR inliner copies `keccak256::keccak_f` into each caller, and the function `formal/lean_sig_asm` proves is not called. The flag is part of the pinned configuration: a compiler that drops or changes it fails `build.sh --check`.
- **`transcript_keccak_f` has no statement.** `rustc/transcript.rs` exports it as a second caller of `keccak_f`, so that LLVM keeps `keccak_f` a function of its own. In the pinned assembly it is one jump to `keccak_f`. No theorem is about it, and `faithful.sh` does not compare it.
- **Checked: the shared functions.** The statements place the `keccak_f`, `memcpy` and `memset` programs of `formal/lean_sig_asm`, ingested from its `signatures-*.s`, not this assembly's copies. `rustc/ingest/shared.sh` checks that the copies have the same instructions and that the two round-constant tables hold the same bytes. It compares text, after removing the CFI directives and renaming the labels that number a file's blocks and data.
- **Checked: the alignment files.** `rustc/ingest/aligns.sh --check` compares `rustc/asm/*.aligns`, which the ingestion reads, with what `formal/lean_sig_asm`'s `zero_aligns.py` computes from the pinned assembly.
- **Checked: the ingestion.** `rustc/ingest/faithful.sh`, above. It first checks the assembly against `SHA256SUMS`.

## The statement

- **Trusted: the layout.** `StateBytes` gives the 240 bytes the layout the pinned compiler chose for `FiatShamirState<[u64; 3]>` on both targets: the tag of `ground` at 0, its three limbs at 8, the 25 lanes at 32, the count at 232. Rust does not fix this layout. The proofs fix it against the pinned assembly: a compiler that moves a field fails `build.sh --check`, and the proofs of the new assembly fail until `Layout.lean` follows.
- **Checked: the known answers, on the host compiler's layout.** `scripts/transcript-kat` prints `size_of` a state and the offsets of its fields (`core::mem::offset_of!`), and after each step of a fixed run the state's bytes, the challenges and the proof's bytes of `ProverState`. `check-transcript-kat` checks the `layout` line against `stateSize` and `lanesOffset`, and each line against `seeded`, `observed`, `sampled`, `nonceBound` and the bytes of `StateBytes`. The helper is built by the host's stable compiler for the host's target, not by the pinned compiler for the musl targets: the check is of the specification against the crate, and of the layout only as far as the two compilers agree on it. `scripts/transcript-kat.sh --check` checks that the committed file is what the crate prints. The helper compiles `state.rs` as a module, as `rustc/transcript.rs` does, since the state's fields are private, and stops unless that copy, the crate's `FiatShamirState<[u64; 3]>` and `ProverState<E, Sequential>` draw the same challenges.
- **The 24 bytes after an absent tag.** When no grind's challenge waits, `StateBytes` allows any 24 bytes after the tag (`spare`): `transcript_new` never writes them. The known answers print zeros there.
- **At most four scalars wait.** `StateBytes` requires `sponge.pending.length ≤ rateScalars`. Every state the four entry points leave meets it.
- **Traps are excluded by hypothesis.** `transcript_observe` and `transcript_absorb_nonce` trap when a grind's challenge waits (`absorb`'s `assert!`); `noGround` excludes it, and the statements say nothing of a trap. The code's call of `slice_index_fail` is reached only with more than four scalars waiting, which `StateBytes` excludes.

## Hypotheses and who meets them

| Hypothesis | Who meets it | How |
| --- | --- | --- |
| `Placed` (the entry point, `keccak_f`, and for `transcript_new` `memcpy` and on x86-64 `memset`) | linker and loader | trusted: nothing checks a linked file. proved on a synthetic layout: the witnesses. |
| `GotAt` (x86-64 `transcript_new`: `memset`, `memcpy`) | linker and loader | trusted: each slot holds the function's address, does not wrap, and is apart from the stack, the state and the other slot. |
| `CallHyps.roundConsts` | linker and loader | trusted: the 192 bytes rustc's assembly holds at the round constants' label are at that label, apart from the stack. `Common.rc_data` of `formal/lean_sig_asm` proves that those bytes are Keccak's round constants. |
| `StateAt`, `WritableBuf` for `fs` | caller | trusted: 240 mapped bytes that do not wrap, apart from the stack and the round constants, and, but for `transcript_new`, a state of a sponge. A state that an entry point of this file wrote is one. |
| `ReadOnlyBuf` for the digests and the scalar, `WritableBuf` for `out` | caller | trusted: each holds its bytes or is mapped, does not wrap, and is apart from the stack and from `fs`. The two digests may alias each other. |
| `noGround` | caller | trusted: no `transcript_absorb_nonce` since the last `transcript_sample`. |
| `StackOk` and the return address | caller and platform | trusted: the budget's bytes mapped below the entry stack pointer; on x86-64 also the 8 bytes of the return address at `rsp`; on AArch64 an aligned `SP` and `RetOutside`, which an address in the caller's own code meets. |

### Hypotheses no proof reads

`run/test-gates-mutation-transcript.sh` replaces each hypothesis by `True` and checks that the proofs fail. Three do not: the proofs check without them, and the test expects it.

- `NewHyps.apartIv` and `NewHyps.apartPublicInput`, on both architectures: the state is apart from each digest. The pinned code reads both digests into its frame before its first write to the state, which it copies from the frame last, so it computes the same state when they overlap. The hypotheses stay because they are the contract of `transcript_new` in `rustc/transcript.rs` (`fs` is apart from the other two), which a compiler may rely on: another compiler's code can write the state before it reads a digest.
- `CallHyps.ret` on AArch64, `RetOutside`: as in `formal/lean_sig_asm`, the contract concludes only that a state with `pc = X30` and the postcondition is reached, so the caller must supply a return address outside the code that the call runs for that state to be the return. [#1187](https://github.com/leanEthereum/leanVM/issues/1187) tracks stating the return in the conclusion so that the proofs use the hypothesis.

The mutants show that the statement is the one proved and that the proofs read each other hypothesis. They do not show that a proof needs it.

## The witnesses

- **The layout is synthetic.** `lay` in `ProverAsm/Witness/{X64,Arm}.lean` is no linked file's layout. It gives each function an address of its own (on x86-64 every instruction `instrBytes` bytes), which is all the statements read of a `Host`: `Placed`, the round constants' address and, on x86-64, the GOT slots'. `lay_structuralOk` checks it against the specification of the programs by `decide +kernel`. The witnesses show that the hypotheses do not exclude each other; they say nothing of a real link.
- **One entry state each.** The state `transcript_observe`, `transcript_sample` and `transcript_absorb_nonce` start from is a state of the sponge `transcript_new` leaves. No witness starts from a state with a grind's challenge waiting or with four scalars waiting.

## Inside the proofs

These do not change what is proved. A reader of the proofs meets them.

- **Lemmas restated from `formal/lean_sig_asm`.** The package imports that project's proofs and does not copy them, with these exceptions, each stated again with its reason in its docstring. `frame_sameOutside` and `frame_memKept` (`NativeRustcProver{X64,Arm}/Transcript/Proof/Frame.lean`) repeat lemmas that are `private` in `XmssAsm/{X64,Arm}.lean`, and x86-64's `retOf_of_callHyps` repeats the `private` `retOf_of_bytesAt_retAddr` of `NativeRustcX64/Xmss.lean`. On AArch64, `bytesAt_append` and `mapped_of_bytesAt` (`Proof/Common.lean`) and `length_rcBytes` (`Proof/Rodata.lean`) repeat lemmas whose modules there import the proofs of the leanSPHINCS verifier's digest, of `tree_fold` and of `wots_leaf`, which no entry point of the transcript calls.
- **Two byte models of `observe`.** On x86-64 the proof reads `absorb` on the state's 240 bytes as `absorbBytes`, for any tag, and `stateBytes_absorb` relates it to the verifier's `absorb`. On AArch64 it reads `observe` as `observeBytes` (`duplexBytes`, then `tailBytes`), which reads the count from the bytes and fixes the tag of a sent scalar, and `stateBytes_observeBytes` relates it to `observed`. Each is proved against the statement's sponge through `NativeProver.Transcript`'s model. No lemma relates the two to each other, and neither is in a statement.

## Assumptions outside the model

The items of "Assumptions outside the model" in [`../lean_sig_asm/TCB.md`](../lean_sig_asm/TCB.md) that are about Kraken and the calling convention apply here: signals and the x86-64 red zone (the entry points call the same `keccak_f`), AArch64 `x18` (which `keccak_f` writes), page permissions and faults, memory in the final state only, the AArch64 return and `RetOutside`, and the x86-64 return to a non-canonical address. Those about linked files (the caller check, the duplicate-entry check, relocations, dead labels, veneers, the decoders' SIMD check) describe checkers that do not run on this code. With these differences:

- **Page permissions and faults.** The caller provides 240 readable and writable bytes for the state, readable buffers of 32 bytes for each digest and 24 for a scalar, 24 writable bytes for a challenge, and a readable and writable stack of the entry point's budget below the entry stack pointer, plus, on x86-64, the 8-byte return address at `rsp`.
- **One caller at a time.** Kraken has no threads. Nothing may read or write the state during a call, and the theorems say nothing of two calls on one state at once.
- **Intermediate states.** `transcript_new` builds the state in its frame and copies it out, and the frame is not cleared: the conclusion is about the final state of the declared bytes, and leaves the frame's bytes arbitrary.

### Machine state that the postcondition does not constrain

The final state of each statement (`Returns` in `ProverAsm/Statement/Transcript/{X64,Arm}.lean`) is constrained to:

- `pc`: the return address (x86-64: the 8 bytes at `rsp` at entry; AArch64: `X30` at entry).
- `rsp` (x86-64): its entry value plus 8. `SP` (AArch64): its entry value (`Saved`).
- Callee-saved registers (`Saved`): `rbx`, `rbp`, `r12` to `r15` on x86-64; `X19` to `X29` on AArch64. Each holds its entry value.
- `zmms` and `df` (x86-64): their entry values.
- `dmem`: the 240 bytes at the first argument are a state of the sponge the statement names, for `transcript_sample` the 24 bytes at the second are the challenge, and every byte outside them and the frame below the entry stack pointer holds its entry value (`SameOutside`).

Not constrained: the caller-saved registers, among them the return-value register (the functions return nothing); `X18` on AArch64; the arithmetic flags; the frame bytes below the entry stack pointer; state that the model does not hold at all (x87 and `MXCSR`, the AArch64 SIMD and floating-point registers); intermediate states; and time. No theorem says that the running time is independent of the state, the scalar or the nonce.

## Where each check runs

Two places run checks: CI (`.github/workflows/prover-asm-proofs.yml`) and `formal/check-all.sh lean_prover_asm` (local). No check of the package is left to a person by hand.

### CI: `prover-asm-proofs.yml`

One job, which `lean.yml` calls (job `lean-prover-asm-formalization`, on every push to `main` and on each pull request that changes a file the job reads, as `.github/scripts/affected.py` selects it: the package, `formal/elf`, `formal/lean_sig_asm`, `formal/Statement`, `crates/keccak256`, `crates/fiat_shamir_prover` and `crates/verifier` among them). It runs, in order:

1. `rustc/build.sh --check`;
2. the scanner tests `formal/tools/test-statement-scan.sh` and `formal/tools/test-lakefile-scan.sh`, then `escape-scan.py` on `formal/elf`, `formal/lean_sig_asm` and `formal/lean_prover_asm`, `lakefile-scan.py` and `statement-scan.py --codeowners .github/CODEOWNERS formal`;
3. `formal/tools/test-axiom-footprint.sh` and `formal/tools/test-kernel-replay.sh`;
4. `lake build` of the package's default targets, the witnesses among them, and of `print-transcript-code-{arm,x64}` and `check-transcript-kat`;
5. the axiom footprint of every declaration of `NativeProver`, `NativeRustcProver{X64,Arm}` and `ProverAsm`, a run per architecture;
6. `lakefile-scan.py` again, over the fetched packages;
7. `rustc/ingest/aligns.sh --check`, `rustc/ingest/shared.sh` and `rustc/ingest/faithful.sh`;
8. `run/test-gates-mutation-transcript.sh`;
9. `run/prover-check.sh`;
10. `formal/tools/kernel-replay.sh formal/lean_prover_asm`, only when the caller asks (`lean.yml`'s nightly and manual runs).

No release workflow calls it: nothing that is released holds this code.

### `run/prover-check.sh`

- `scripts/transcript-kat.sh --check`: the committed known answers are what `crates/fiat_shamir_prover` prints;
- `check-transcript-kat` on them, with its summary line;
- for each architecture, the axioms of `theorems_hold`, of each entry point's contract and two end lemmas (`new_spec`, `new_correct`, `new_confined` and the nine others), of the four `hypotheses_hold_together`, of `theorems_apply` and of `stateBytes_exists`, by name, and no other axiom line.

### `run/test-gates-mutation-transcript.sh`

Four parts, each a gate that must fail on a real change:

- `pin`: `rustc/build.sh` rejects a one-token edit of `state.rs` (the tag of a sent scalar, the tag of a nonce, the challenge's first limb), and `build.sh --check` and `faithful.sh` one flipped instruction in each pinned file;
- `compare`: `compare.py` rejects, in the ingested program of each entry point on both architectures, an inserted instruction, a changed register, immediate or branch condition, a changed call target and, on AArch64, a changed relocation addend against the data a panic passes;
- `kat`: `check-transcript-kat` rejects one flipped byte in a line of each kind;
- `statement`: `ProverAsm/Transcript/{X64,Arm}.lean` and the modules between them and the statement do not check against a changed statement that still elaborates: another sponge for an entry point, a changed constant or field of the layout, a result at another address, a smaller write set, a smaller stack, a region left out, another program placed, or a hypothesis replaced by `True`, with the three exceptions above.

### `formal/check-all.sh lean_prover_asm`

It runs `escape-scan.py` on the three machine-code projects, `lakefile-scan.py`, `statement-scan.py`, the scanner tests of the escapes, the footprint and the lakefiles, `build.sh --check`, the build, the executables, `lakefile-scan.py` again, `aligns.sh --check`, `shared.sh`, `faithful.sh`, `run/test-gates-mutation-transcript.sh`, `run/prover-check.sh`, the axiom footprints and the kernel replay. It does not run `formal/tools/test-statement-scan.sh` or `formal/tools/test-kernel-replay.sh`.

Whether a check is required for a merge, and whether a code-owner review is required, is a repository setting outside this tree.

## Pins

| Component | Fixed by | State |
| --- | --- | --- |
| `rustc` and the musl targets | `formal/lean_sig_asm/rustc/rust-toolchain.toml` | pinned, shared with `formal/lean_sig_asm` |
| Compiler flags, crate metadata, path remapping, entry crate | `rustc/build.sh` | pinned |
| Assembly | `rustc/SHA256SUMS`, checked by `build.sh --check` and by `faithful.sh` | pinned |
| The shared functions' assembly | `formal/lean_sig_asm/rustc/SHA256SUMS`, compared by `rustc/ingest/shared.sh` | pinned there |
| Known answers | `scripts/transcript_kat.txt`, checked by `scripts/transcript-kat.sh --check`; the helper's dependencies by `scripts/Cargo.lock` | pinned; the helper's compiler is the host's stable one |
| Kraken | `lakefile.toml`, at the commit of `formal/elf` and `formal/lean_sig_asm` | pinned by commit, on the personal fork `kevaundray/kraken`, not merged upstream |
| Lean and the Lean libraries | `lean-toolchain`, `lake-manifest.json` | pinned |
| `formal/Statement`, `formal/elf`, `formal/lean_sig_asm` | path dependencies | move with the repository |
| `clang`, `llvm-readelf`, the runner image | the build environment | not pinned |

## If you build something else

| You change | What happens | What you have |
| --- | --- | --- |
| `state.rs`, `crates/keccak256/src`, `formal/lean_sig_asm/rustc/mem.rs` or `rustc/transcript.rs` so that the pinned assembly changes | `build.sh --check` fails until the assembly, `SHA256SUMS` and the proofs change together | no machine-code theorem until repaired (`.agents/skills/formal-prover-asm-repair/SKILL.md`) |
| Rust that leaves the pinned assembly as it is | every check passes | the theorems as they are |
| `state.rs` so that the steps change and the assembly with them | also `transcript-kat.sh --check`, then `check-transcript-kat` | as the first row; the specification is the verifier's, so a step that no longer follows it has no proof |
| `keccak256` so that `keccak_f` changes | also `rustc/ingest/shared.sh` here, and `build.sh --check` of `formal/lean_sig_asm` | no machine-code theorem in either package until `formal/lean_sig_asm` is repaired first |
| The compiler version or its flags | `build.sh --check` fails, here and in `formal/lean_sig_asm` | no machine-code theorem until repaired |
| A workspace `cargo build` of the prover (`target-cpu=native`, `std`, `verifier::E`, the CPU tiers) | the Rust crate, not the proved assembly | tested Rust, no machine-code theorem |
| A program that links `rustc/asm/transcript-*.s` and calls the entry points | nothing in this repository checks its link | the instructions if the link keeps them, and the theorems if the caller also meets the hypotheses above |

## Open gaps

- Nothing links or ships the proved code as an entry point: no linked-ELF checker, no binding, no witness on a linked layout. The theorems are about the pinned assembly, and the prover runs other instructions compiled from the same source.
- The state at `[u64; 3]` is related to the state at `verifier::E` by a test.
- The known answers check the host compiler's layout of the state, not the pinned compiler's, and nothing executes the pinned assembly: no run compares Kraken with a processor or an emulator on these entry points.
- `transcript_keccak_f` is exported and has no statement.
- `-Z inline-mir=no` is an unstable option of the pinned compiler.
- Not covered: `grind`'s search (`dyn Search`, the batched `keccak256::first_nonce`, the choice of the smallest nonce; only the step after the search, `absorb_nonce`, is an entry point), `ProverState`'s transport (its `Vec`, `add_scalar`, the proof's bytes), `merkle.rs`, `from_label`, `sample_vec`, every SIMD path and every thread.
- Three hypotheses are read by no proof: `NewHyps.apartIv` and `NewHyps.apartPublicInput` on both architectures, and `CallHyps.ret` on AArch64.
- The witnesses' layouts are synthetic, and each has one entry state per entry point.
- Six lemmas are stated again here because `formal/lean_sig_asm` keeps them `private` or in modules that import a verifier's proofs. Making them importable there would remove the copies.
- The two architectures read `observe` on the state's bytes through different definitions, each proved against the statement's sponge and not against the other.
- The Kraken pin is on a personal fork, and `clang` and `llvm-readelf` are not pinned.
