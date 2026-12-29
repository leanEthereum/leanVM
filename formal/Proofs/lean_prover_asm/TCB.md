# What the prover transcript's machine-code proofs trust

This page lists what stands between the Lean theorems of `formal/Proofs/lean_prover_asm` and the Fiat-Shamir transcript of a prover that runs. Each claim has one of three labels. **Proved**: a Lean theorem whose axioms are `propext`, `Classical.choice` and `Quot.sound`. **Checked**: a script, a test or an executable check that runs on concrete inputs or artifacts, and can miss a case. **Trusted**: no proof and no check. [`README.md`](README.md) says which build is proved, lists the statement files, and says how to run the gates.

## What is proved

`ProverAsm.Transcript.X64.theorems_hold` and `ProverAsm.Transcript.Arm.theorems_hold` prove the records `ProverAsm.Statement.Transcript.X64.Theorems` and `ProverAsm.Statement.Transcript.Arm.Theorems`, eight fields each: a `Correct` and a `Confined` statement for each of `transcript_new`, `transcript_observe`, `transcript_sample` and `transcript_absorb_nonce`. `ObserveCorrect` states the following for one architecture. Take any Kraken `Host` in which the programs `transcript_observe` and `keccak_f` are `Placed`. Take any sponge, any scalar and any entry state that meets `ObserveHyps`: `StackOk` for a stack of `observeStackSize` bytes (336 on x86-64, 240 on AArch64); the round constants (`roundConstsBytes`, the bytes rustc's assembly holds at their label) at their label; at the first argument 240 mapped bytes that are a state of the sponge (`StateAt`, `StateBytes`), with no grind's challenge waiting; at the second argument the 24 bytes of the scalar; the state apart from the stack, the round constants and the scalar; on x86-64 the return address at `rsp`, and on AArch64 a return address in `X30` at no directive of the two programs (`RetOutside`). Then every execution from the entry of `transcript_observe` under Kraken's `step1` reaches a state in which:

- the program counter is the return address: on x86-64 the one at `rsp` at entry, with `rsp` 8 bytes higher; on AArch64 the value of `X30` at entry;
- the 240 bytes at the first argument are a state of `observed sponge x`, the verifier's `absorb` of the scalar with the tag of a sent scalar;
- every byte outside those 240 and the stack frame below the entry stack pointer holds its entry value;
- the callee-saved registers hold their entry values, with `zmms` and `df` on x86-64 and `SP` on AArch64.

The other fields of `Theorems`:

- `newCorrect`: `transcript_new`, with `memcpy` placed too and on x86-64 `memset`, from a writable state and two digests of 32 bytes, which may overlap the state and each other, leaves a state of `seeded iv publicInput`, the sponge the verifier's run starts from. Its stack is `newStackSize` (624 on x86-64, 528 on AArch64), and on x86-64 it reads the `GotAt` slots of `memset` and `memcpy`.
- `sampleCorrect`: `transcript_sample`, from a state of any sponge and 24 writable bytes at the second argument, leaves the challenge `(sampled sponge).1` there and a state of `(sampled sponge).2`, the verifier's `squeeze`. Its stack is `sampleStackSize` (320 on x86-64, 224 on AArch64).
- `absorbNonceCorrect`: `transcript_absorb_nonce`, from a state with no grind's challenge waiting and a nonce in the second argument register, leaves a state of `nonceBound sponge nonce`, the verifier's `absorbNonce` on the scalar whose first limb is the nonce. Its stack is `absorbNonceStackSize` (320 on x86-64, 224 on AArch64).
- `newConfined`, `observeConfined`, `sampleConfined`, `absorbNonceConfined`: the same conclusions from the entry state with all memory outside the declared stack, state, input, output, `.rodata` and (x86-64) GOT regions removed (`confine`), and that state has no byte outside them (`Unmapped`). The two fields of an entry point are proved one from the other: the `Confined` lemma from the contract, the `Correct` lemma from it by the frame of a confined run. No theorem states their equivalence.

Each theorem is about one call. No theorem composes calls, and none says that the transcript of a prover is the one the verifier's `runProof` replays. What ties the steps to the verifier is the statement, which names the verifier's own `seedInput`, `absorb`, `squeeze` and `absorbNonce`, and the known answers (below). The post-state of each call, with its frame conditions, meets the next call's `StateAt` and `WritableBuf`; that chaining is read off the statements, not proved.

`ProverAsm.Witness.{X64,Arm}.new_hypotheses_hold_together`, `observe_hypotheses_hold_together`, `sample_hypotheses_hold_together` and `absorb_nonce_hypotheses_hold_together` (library `ProverAsmWitness`) prove that on one `Host` the programs of each entry point are placed and a concrete entry state meets its hypotheses, so no statement is vacuous there. `theorems_apply` applies every field of `theorems_hold` to those states. `ProverAsm.Witness.stateBytes_exists` proves that every sponge with at most `rateScalars` scalars waiting has bytes that are a state of it: it gives the bytes, not an entry state that holds them.

Proved on the way, and read by both architectures: `NativeProver.Transcript.holds_seeded`, `holds_observed`, `holds_sampled` and `holds_nonceBound` (the steps of `state.rs` on lanes are the verifier's `Sponge` transitions), `stateBytes_of_holds` and `holds_of_stateBytes` (`StateBytes` is the bytes of the model's three values), and `NativeRustcProver{X64,Arm}.Transcript.rcAt_of_callHyps` (the statement's round constants meet the contract of `keccak_f`). In `formal/Proofs/lean_sig_asm`: the contracts of `keccak_f`, `memcpy` and `memset` on the programs the statements place.

## From the prover to the CPU

| Layer | Status | Evidence |
| --- | --- | --- |
| A prover that runs (`lean_vm`, the bindings) | not covered | No prover and no binding links or calls the proved instructions ("The build"). |
| `ProverState`, `grind`, `from_label`, `sample_vec`, `merkle.rs`, every `Scalar` implementation | not covered | The crate's tests. No statement here names them. |
| `FiatShamirState<F>` at `verifier::E` | trusted, checked by a test | `the_state_over_limbs_is_the_state_over_e` in `crates/fiat_shamir_prover/src/lib.rs` compares a run of the four steps over `E` with the same run over `[u64; 3]`, on the limbs it reads from `E`'s fields. |
| `transcript_new`, `transcript_observe`, `transcript_sample`, `transcript_absorb_nonce` at `[u64; 3]`, as the pinned build compiles them | proved | The fields of `Theorems`. `#guard_msgs` on `#print axioms` in `ProverAsm/Transcript/{X64,Arm}.lean`, `run/prover-check.sh` and the axiom footprint step of `.github/workflows/prover-asm-proofs.yml` pin the three axioms. |
| `keccak_f`, `memcpy`, `memset` | proved in `formal/Proofs/lean_sig_asm`, checked to be the same code | `keccakF_spec`, `Mem.Memcpy.memcpy_spec`, `Mem.Memset.memset_spec` on the programs `formal/Bridge` ingests from `signatures-*.s`. `ingest/shared.sh` compares the text of this assembly's copies with theirs. |
| Specification | trusted, checked | `seeded`, `observed`, `sampled`, `nonceBound` (`formal/Bridge/ProverAsm/Statement/Transcript/Spec.lean`) are the verifier's `seedInput`, `absorb`, `squeeze` and `absorbNonce` (`formal/Spec/Verifier/Transcript.lean`) at `keccakF1600`: no private model stands in the statement. `check-transcript-kat` runs them, compiled, on the known answers of `crates/fiat_shamir_prover` (`scripts/transcript_kat.txt`). |
| Layout | trusted, checked | `StateBytes` (`formal/Bridge/ProverAsm/Statement/Transcript/Layout.lean`). The proofs fix it against the pinned assembly; the known answers compare it with the host compiler's, and `run/empirical-check.sh` with the states the pinned assembly leaves (below). |
| Statement files | trusted, checked | `formal/Bridge/ProverAsm/Statement/` and its local import closure, in `formal/Bridge` and `formal/Spec`, read by the owners in `.github/CODEOWNERS`. `formal/tools/statement-scan.py --codeowners .github/CODEOWNERS formal` checks that the closure imports no proof and that `CODEOWNERS` covers it, with the root theorems `ProverAsm/Transcript/{X64,Arm}.lean` of the package. |
| Symbolic executor and framing | proved | In `formal/Proofs/elf`, on the `Host` of `formal/Bridge`: `exec_sound` in `Elf.{X64,Arm}.Sym.Sound`, `Elf.MemMono`, `Elf.{X64,Arm}.Frame`. |
| Assembly ingestion | trusted, checked | `formal/Bridge/RustcIngest/` and Kraken's parsers turn the `.s` text into the programs `NativeRustcProver{X64,Arm}.Transcript.{New,Observe,Sample,AbsorbNonce}.code`. `ingest/faithful.sh` prints each program back with Kraken's printers, assembles both texts with `clang` and compares the entry point's bytes and relocations (`ingest/compare.py`, over that of `formal/Proofs/lean_sig_asm`). It trusts the printers, the assembler and the two `compare.py`, and compares a callee and a panic entry by name only. The alignment directives that pad zero bytes are not in the programs: the ingestion reads them from `formal/Bridge/rustc/asm/transcript-*.aligns`. |
| Inventory of the x86-64 prover pin (`formal/Bridge/ProverAsm/StatementX64/`) | proved to be what a second reader finds | `ProverAsm.Inventory.inventory_checked`: `proverFunctions` is the list of 718 functions, and `proverRodata ++ proverRelroLocals` the list of 751 read-only tables, that `scripts/inventory-gen.py` reads from the pinned assembly. `inventory_more_checked` proves it of a second list of functions, `proverFunctionsMore`: six that `layout_of` reaches and the first list does not have. The generated lists are not committed: CI and `check-all.sh` write them, build the theorem and run `inventory-gen.py --check`. **Shared by both readers:** the list of the functions, their Lean names, the label at which one function is cut (`prover-names.txt`), the order of the functions, which of them are in the second list, the rule that names local labels, the choice and the order of the tables (`inventory.json`), and `clang`, whose object file tells both which alignments pad no byte. So a function or a table that these files do not have is missing in both. The second reader has its own parser, reads the tables' bytes from the object file, and is trusted for the terms it writes. |
| Kraken semantics | trusted | Nothing compares Kraken's `step1` with a processor or an emulator on these four entry points. `run/empirical-check.sh` runs the pinned assembly on the known answers, on a processor and under an emulator ("The pinned assembly, run"): it shows that the instructions compute the vectors there, as the theorems say they do under Kraken, and it does not run Kraken. The comparisons of `formal/Proofs/lean_sig_asm` (`run/empirical-check.sh` there) cover the instructions its own code executes, `keccak_f`, `memcpy` and `memset` among them. |
| `rustc` | not trusted for the result | The theorems are about `rustc`'s output. `formal/Bridge/rustc/build-transcript.sh --check` checks that the checked-out Rust reproduces the pinned assembly. |
| Assembler, linker, loader | trusted, not checked | The theorems hold for any `Host` that places the programs, and nothing checks that a file's bytes are such a `Host`: no linked-ELF checker reads a file for these entry points. `run/empirical-check.sh` assembles and links the pinned file with a test driver and runs the result, which checks that one link on the known answers and no more. |
| CPU and operating system | trusted | Page permissions, faults, signals and preemption are outside the model (below). |
| Lean kernel, compiler and runtime | trusted, checked | The kernel checks the theorems. `formal/tools/kernel-replay.sh` replays every module of the package, and the modules of its import closure in Kraken, in `check-all.sh` and in `lean.yml`'s nightly and manual runs, not on a pull request. `check-transcript-kat` and the printers are compiled Lean, so the Lean compiler is trusted for them. |

### Proof escapes

As in `formal/Proofs/lean_sig_asm`: `formal/tools/escape-scan.py` rejects the text of the known escapes, `formal/tools/lakefile-scan.py` rejects kernel-skipping options in the lakefiles of the projects and of the fetched packages, and the kernel replay is the check that a text scan cannot replace. CI runs the replay nightly, so a pull request can merge with a kernel skip that the next nightly run rejects.

## The build

- **Checked: the assembly is this commit's Rust.** `formal/Bridge/rustc/build-transcript.sh --check` builds the two files in two fresh trees at different depths and compares them with `formal/Bridge/rustc/SHA256SUMS-transcript` and with the committed `formal/Bridge/rustc/asm/transcript-*.s`.
- **Trusted, checked by a test: the limbs are `E`.** The code is compiled at `F = [u64; 3]`, the three limbs of a scalar: `formal/Bridge/rustc/transcript.rs` takes `state.rs` as a module, and `verifier`, which defines `E`, needs `std`. The crate's test `the_state_over_limbs_is_the_state_over_e` compares the state over `[u64; 3]` with the one over `verifier::E` on one run of the four steps. It takes the limbs from `E`'s fields (`c0`, `c1`, `c2`), not from `Scalar`, so it fails if `E`'s `Scalar` implementation gives them in another order. A test, not a proof, connects the two, and so connects the proved code to what `ProverState` runs. The fields of the two prover trees (`primitives::field::F192`) have `Scalar` implementations of their own, which this test does not reach.
- **No prover runs this code.** Nothing links the pinned assembly into a prover, and nothing in the repository calls `transcript_new` or the three others but the test driver `run/replay-kat.c`. The provers compile `state.rs` at their own scalar type, inlined into its callers, with `std`, the MIR inliner, the workspace's flags and target features, in both prover trees and every CPU tier, and those are other instructions. No linked-ELF checker reads a file for these entry points, and no binding calls them. The theorems are about the pinned assembly only, and say nothing of a proof a prover writes.
- **The pinned configuration.** Plain `rustc` on `x86_64-unknown-linux-musl` and `aarch64-unknown-linux-musl`, `opt-level=3`, one codegen unit, fat LTO, `panic=abort`, SSE and SSE2 off on x86-64 and NEON off on AArch64, crates without `std`, and `#![no_builtins]` on the entry crate ([`README.md`](README.md), "What is proved: one configuration").
- **An unstable compiler flag.** `formal/Bridge/rustc/build-transcript.sh` passes `-Z inline-mir=no` on the entry crate, under `RUSTC_BOOTSTRAP=1`, which lets the pinned stable compiler take the option. Without it rustc's MIR inliner copies `keccak256::keccak_f` into each caller, and the function `formal/Proofs/lean_sig_asm` proves is not called. The flag is part of the pinned configuration: a compiler that drops or changes it fails `build-transcript.sh --check`. No stability promise covers it, so a compiler bump can take it away.
- **`transcript_keccak_f` has no statement.** `formal/Bridge/rustc/transcript.rs` exports it as a second caller of `keccak_f`, so that LLVM keeps `keccak_f` a function of its own. In the pinned assembly it is one jump to `keccak_f`. No theorem is about it, and `faithful.sh` does not compare it.
- **Checked: the shared functions.** The statements place the `keccak_f`, `memcpy` and `memset` programs of the signature verifiers (`formal/Bridge/NativeRustc{X64,Arm}/Code/Common/`), ingested from `signatures-*.s`, not this assembly's copies. `ingest/shared.sh` checks that the copies have the same instructions and that the two round-constant tables hold the same bytes. It compares text, after removing the CFI directives and renaming the labels that number a file's blocks and data, and fails on a function with no line to compare. It is a check, not a proof: the theorems are about the signature verifiers' programs at the places of this assembly's functions.
- **The pin holds a source line.** The AArch64 file holds the panic location of `absorb`'s `assert!`: the path, line and column in `state.rs`. An edit above that line re-pins the AArch64 assembly and changes no proved instruction. The x86-64 code passes no location.
- **Checked: the alignment files.** `ingest/aligns.sh --check` compares `formal/Bridge/rustc/asm/transcript-*.aligns`, which the ingestion reads, with what `formal/Proofs/lean_sig_asm`'s `zero_aligns.py` computes from the pinned assembly.
- **Checked: the ingestion.** `ingest/faithful.sh`, above. It first checks the assembly against `SHA256SUMS-transcript`.

### The pinned assembly, run

`run/empirical-check.sh` assembles each pinned `formal/Bridge/rustc/asm/transcript-*.s` with `clang`, links it with `run/replay-kat.c` into a static program (`--no-relax`, and on x86-64 without relaxed relocations, so that the GOT loads the proofs read stay), and replays `scripts/transcript_kat.txt` through the four entry points: after every step the 240 bytes of the state, and every challenge, are the vectors'. It runs the program on the processor where the machine is Linux on that architecture, and under the Unicorn emulator (`run/emulate_elf.py`) for both architectures where Python has `unicorn`. It then runs a mutant, one changed instruction of `transcript_observe`, which must report a mismatch.

- It is not a comparison with Kraken: no Kraken state is compared with a processor's or an emulator's. It checks the instructions against the vectors, which `check-transcript-kat` checks against the statement.
- It does not compare the 24 bytes after the tag of an absent `ground`, which the statement leaves free too.
- It does not run the trap paths, and it runs one transcript: the vectors' steps.
- The driver's link is not a `Host` of the theorems: nothing relates the file's bytes to `Placed`.
- A run the machine cannot make is named and skipped, unless `--strict` is given. CI passes `--strict` on an x86-64 runner: x86-64 on the processor and under Unicorn, AArch64 under Unicorn only. No AArch64 processor runs the code in CI.

## The statement

- **Trusted: the layout.** `StateBytes` gives the 240 bytes the layout the pinned compiler chose for `FiatShamirState<[u64; 3]>` on both targets: the tag of `ground` at 0, its three limbs at 8, the 25 lanes at 32, the count at 232. Rust does not fix this layout. The proofs fix it against the pinned assembly: a compiler that moves a field fails `build.sh --check`, and the proofs of the new assembly fail until `Layout.lean` follows.
- **Checked: the known answers, on the host compiler's layout and on the pinned assembly.** `scripts/transcript-kat` prints `size_of` a state and the offsets of its fields (`core::mem::offset_of!`), and after each step of a fixed run the state's bytes, the challenges and the proof's bytes of `ProverState`. `check-transcript-kat` checks the `layout` line against `stateSize` and `lanesOffset`, and each line against `seeded`, `observed`, `sampled`, `nonceBound` and the bytes of `StateBytes`. The helper is built by the host's stable compiler for the host's target, not by the pinned compiler for the musl targets: the check is of the specification against the crate, and of the layout only as far as the two compilers agree on it. `run/empirical-check.sh` closes that for the vectors' run: the pinned assembly leaves the same 240 bytes after each step, the spare bytes apart. `scripts/transcript-kat.sh --check` checks that the committed file is what the crate prints. The helper compiles `state.rs` as a module, as `formal/Bridge/rustc/transcript.rs` does, since the state's fields are private, and stops unless that copy, the crate's `FiatShamirState<[u64; 3]>` and `ProverState<E, Sequential>` draw the same challenges.
- **The 24 bytes after an absent tag.** When no grind's challenge waits, `StateBytes` allows any 24 bytes after the tag (`spare`), so every post-state leaves them unspecified: `transcript_new` never writes them. The known answers print zeros there, and the empirical check does not compare them.
- **At most four scalars wait.** `StateBytes` requires `sponge.pending.length ≤ rateScalars`. Every state the four entry points leave meets it.
- **No statement on the trap paths.** `transcript_observe` and `transcript_absorb_nonce` trap when a grind's challenge waits (`absorb`'s `assert!`); `noGround` excludes it, and no theorem says that the code traps there, or what it leaves. `StateBytes` excludes a count above four, and the code does not trap on every such count: its bound before `slice_index_fail` is four times the count below 22, so on a count of five it writes the scalar over capacity lanes and returns, and it traps from six. Bytes with such a count are no state of any sponge, and the statements say nothing of a call on them.

## Hypotheses and who meets them

| Hypothesis | Who meets it | How |
| --- | --- | --- |
| `Placed` (the entry point, `keccak_f`, and for `transcript_new` `memcpy` and on x86-64 `memset`) | linker and loader | trusted: nothing checks a linked file. proved on a synthetic layout: the witnesses. |
| `GotAt` (x86-64 `transcript_new`: `memset`, `memcpy`) | linker and loader | trusted: each slot holds the function's address, does not wrap, and is apart from the stack, the state and the other slot. The empirical check's link keeps the two GOT loads. |
| `CallHyps.roundConsts` | linker and loader | trusted: the 192 bytes rustc's assembly holds at the round constants' label are at that label, apart from the stack. `Common.rc_data` of `formal/Proofs/lean_sig_asm` proves that those bytes are Keccak's round constants. |
| `StateAt`, `WritableBuf` for `fs` | caller | trusted: 240 mapped bytes that do not wrap, apart from the stack and the round constants, and, but for `transcript_new`, a state of a sponge. A state that an entry point of this file wrote is one. |
| `ReadOnlyBuf` for the digests and the scalar, `WritableBuf` for `out` | caller | trusted: each holds its bytes or is mapped, does not wrap, and is apart from the stack; `out` is also apart from the round constants. The scalar and `out` are apart from `fs`. The two digests may overlap each other and `fs`. |
| `noGround` | caller | trusted: no `transcript_absorb_nonce` since the last `transcript_sample`. |
| `StackOk` and the return address | caller and platform | trusted: the budget's bytes mapped below the entry stack pointer, not wrapping; on x86-64 also the 8 bytes of the return address at `rsp`; on AArch64 an `SP` aligned to 16 bytes and `RetOutside`, which an address in the caller's own code meets. |

### The hypothesis no proof reads

`run/test-gates-mutation-transcript.sh` replaces each hypothesis by `True` and checks that the proofs fail. One does not: the proofs check without it, and the test expects it.

- `CallHyps.ret` on AArch64, `RetOutside`: as in `formal/Proofs/lean_sig_asm`, the contract concludes only that a state with `pc = X30` and the postcondition is reached, so the caller must supply a return address outside the code that the call runs for that state to be the return. [#1187](https://github.com/leanEthereum/leanVM/issues/1187) tracks stating the return in the conclusion so that the proofs use the hypothesis.

The mutants show that the statement is the one proved and that the proofs read each other hypothesis. They do not show that a proof needs it.

## The witnesses

- **The layout is synthetic.** `lay` in `ProverAsm/Witness/{X64,Arm}.lean` is no linked file's layout, not that of the empirical check's program either. It gives each function an address of its own (on x86-64 every instruction `instrBytes` bytes), which is all the statements read of a `Host`: `Placed`, the round constants' address and, on x86-64, the GOT slots'. `lay_structuralOk` checks it against the specification of the programs by `decide +kernel`. The witnesses show that the hypotheses do not exclude each other; they say nothing of a real link.
- **One entry state each.** The state `transcript_observe`, `transcript_sample` and `transcript_absorb_nonce` start from is a state of the sponge `transcript_new` leaves on zero digests: nothing waiting, no challenge kept. No witness starts from a state with a grind's challenge waiting or with four scalars waiting. `stateBytes_exists` gives the bytes of every other sponge, not an entry state around them.

## Inside the proofs

These do not change what is proved. A reader of the proofs meets them.

- **Lemmas restated from `formal/Proofs/lean_sig_asm`.** The package imports that project's proofs and does not copy them, with these exceptions, each stated again with its reason in its docstring. `frame_sameOutside` and `frame_memKept` (`NativeRustcProver{X64,Arm}/Transcript/Proof/Frame.lean`) repeat lemmas that are `private` in `XmssAsm/{X64,Arm}.lean`, and x86-64's `retOf_of_callHyps` repeats the `private` `retOf_of_bytesAt_retAddr` of `NativeRustcX64/Xmss.lean`. On AArch64, `bytesAt_append` and `mapped_of_bytesAt` (`Proof/Common.lean`) and `length_rcBytes` (`Proof/Rodata.lean`) repeat lemmas whose modules there import the proofs of the leanSPHINCS verifier's digest, of `tree_fold` and of `wots_leaf`, which no entry point of the transcript calls.
- **Two byte models of `observe`.** On x86-64 the proof reads `absorb` on the state's 240 bytes as `absorbBytes`, for any tag, and `stateBytes_absorb` relates it to the verifier's `absorb`. On AArch64 it reads `observe` as `observeBytes` (`duplexBytes`, then `tailBytes`), which reads the count from the bytes and fixes the tag of a sent scalar, and `stateBytes_observeBytes` relates it to `observed`. Each is proved against the statement's sponge through `NativeProver.Transcript`'s model. No lemma relates the two to each other, and neither is in a statement.

## Assumptions outside the model

The items of "Assumptions outside the model" in [`../lean_sig_asm/TCB.md`](../lean_sig_asm/TCB.md) that are about Kraken and the calling convention apply here: signals and the x86-64 red zone (the entry points call the same `keccak_f`), AArch64 `x18` (which `keccak_f` writes), page permissions and faults, memory in the final state only, the AArch64 return and `RetOutside`, and the x86-64 return to a non-canonical address. Those about linked files (the caller check, the duplicate-entry check, relocations, dead labels, veneers, the decoders' SIMD check) describe checkers that do not run on this code. With these differences:

- **Page permissions and faults.** The caller provides 240 readable and writable bytes for the state, readable buffers of 32 bytes for each digest and 24 for a scalar, 24 writable bytes for a challenge, and a readable and writable stack of the entry point's budget below the entry stack pointer, plus, on x86-64, the 8-byte return address at `rsp`.
- **One caller at a time.** Kraken has no threads. Nothing may read or write the state during a call, and the theorems say nothing of two calls on one state at once.
- **Intermediate states.** `transcript_new` builds the state in its frame and copies it out, and the frame is not cleared: the conclusion is about the final state of the declared bytes, and leaves the frame's bytes arbitrary.

### Machine state that the postcondition does not constrain

The final state of each statement (`Returns` in `formal/Bridge/ProverAsm/Statement/Transcript/{X64,Arm}.lean`) is constrained to:

- `pc`: the return address (x86-64: the 8 bytes at `rsp` at entry; AArch64: `X30` at entry).
- `rsp` (x86-64): its entry value plus 8. `SP` (AArch64): its entry value (`Saved`).
- Callee-saved registers (`Saved`): `rbx`, `rbp`, `r12` to `r15` on x86-64; `X19` to `X29` on AArch64. Each holds its entry value.
- `zmms` and `df` (x86-64): their entry values.
- `dmem`: the 240 bytes at the first argument are a state of the sponge the statement names, for `transcript_sample` the 24 bytes at the second are the challenge, and every byte outside them and the frame below the entry stack pointer holds its entry value (`SameOutside`).

Not constrained: the caller-saved registers, among them the return-value register (the functions return nothing); `X18` on AArch64; the arithmetic flags; the frame bytes below the entry stack pointer; state that the model does not hold at all (x87 and `MXCSR`, the AArch64 SIMD and floating-point registers, so nothing is said of the callee-saved `V8` to `V15`; the pinned build has NEON off); intermediate states; and time. No theorem says that the running time is independent of the state, the scalar or the nonce.

## Where each check runs

Two places run checks: CI (`.github/workflows/prover-asm-proofs.yml`) and `formal/check-all.sh lean_prover_asm` (local). No check of the package is left to a person by hand.

In this tree neither runs `formal/Bridge/rustc/build-transcript.sh --check`, `scripts/transcript-kat.sh --check` or the `pin` part of `run/test-gates-mutation-transcript.sh`: they compile #1205's `crates/fiat_shamir_prover/src/state.rs`, which this tree does not have ([`README.md`](README.md)). The lists below are #1205's, and those three items of them do not run.

### CI: `prover-asm-proofs.yml`

One job, which `lean.yml` calls (job `lean-prover-asm-formalization`, on every push to `main` and on each pull request that changes a file the job reads, as `.github/scripts/affected.py` selects it: the package, `formal/Bridge`, `formal/Spec`, `formal/Proofs/elf`, `formal/Proofs/fast`, `formal/Proofs/lean_sig_asm`, `crates/keccak256`, `crates/fiat_shamir_prover`, `crates/verifier`, and the root `Cargo.toml`, `Cargo.lock` and `.cargo/config.toml`, which the known answers' helper is built under, among them). It runs, in order:

1. `formal/Bridge/rustc/build-transcript.sh --check`, by `.github/actions/proved-assembly` with the toolchain file `formal/Bridge/rustc/rust-toolchain.toml`;
2. the scanner tests `formal/tools/test-statement-scan.sh` and `formal/tools/test-lakefile-scan.sh`, then `escape-scan.py` on `formal/Bridge`, `formal/Proofs/elf`, `formal/Proofs/fast`, `formal/Proofs/lean_sig_asm` and `formal/Proofs/lean_prover_asm`, `lakefile-scan.py` and `statement-scan.py --codeowners .github/CODEOWNERS formal`;
3. `formal/tools/test-axiom-footprint.sh`, `formal/tools/test-kernel-replay.sh` and `formal/tools/test-fast-check.sh`;
4. `lake build` of `formal/Bridge`, then of the package's default targets, the witnesses among them, and of `print-transcript-code-{arm,x64}` and `check-transcript-kat`, then `formal/tools/fast-check.sh` (no executable reaches the statement's slow Keccak);
5. the axiom footprint of every declaration of `NativeProver`, `NativeRustcProver{X64,Arm}`, `ProverAsm.Transcript` and `ProverAsm.Witness`, in the package and in `formal/Bridge`, a run per architecture, and of the models' end lemmas and `heavy_decide`'s test with `native_decide`'s auxiliary axioms allowed (`--allow-native`): `run/axioms.sh`, which `check-all.sh` runs too;
6. `lakefile-scan.py` again, over the fetched packages;
7. `ingest/aligns.sh --check`, `ingest/shared.sh` and `ingest/faithful.sh`;
8. `run/test-gates-mutation-transcript.sh`;
9. `run/prover-check.sh`;
10. `run/empirical-check.sh --strict`, on the runner's x86-64 processor and under Unicorn;
11. `formal/tools/kernel-replay.sh formal/Bridge formal/Proofs/lean_prover_asm`, only when the caller asks (`lean.yml`'s nightly and manual runs).

A pull request whose every change to what the job reads is a source file of a model library (`ProverAsm/Model/<component>/`) runs a narrowed job (`affected.py`, `prover_asm_targets`): steps 2, 3 and 6, the build of the model libraries that hold a changed module or a module that imports one, and the axiom footprint of every declaration of those libraries with `--allow-native`. Every other change runs the full job.

`heavy_decide` is `native_decide` in this job. `.github/workflows/prover-asm-kernel.yml`, nightly and by hand, builds the package with it as `decide +kernel` (`formal/lake-build.py --kernel-checks`) and runs the axiom footprint of step 5 without `--allow-native` (`run/axioms.sh --kernel`); its summary lists the modules that fail in that mode and the slowest ones. It blocks no pull request.

No release workflow calls it: nothing that is released holds this code.

### `run/prover-check.sh`

- `scripts/transcript-kat.sh --check`: the committed known answers are what `crates/fiat_shamir_prover` prints;
- `check-transcript-kat` on them, with its summary line;
- for each architecture, the axioms of `theorems_hold`, of each entry point's contract and two end lemmas (`new_spec`, `new_correct`, `new_confined` and the nine others), of the four `hypotheses_hold_together`, of `theorems_apply` and of `stateBytes_exists`, by name, and no other axiom line.

### `run/test-gates-mutation-transcript.sh`

Six parts, each a gate that must fail on a real change:

- `pin`: `formal/Bridge/rustc/build-transcript.sh` rejects a one-token edit of `state.rs` (the tag of a sent scalar, the tag of a nonce, the challenge's first limb), and `build-transcript.sh --check` and `faithful.sh` one flipped instruction in each pinned file;
- `compare`: `compare.py` rejects, in the ingested program of each entry point on both architectures, an inserted instruction, a changed register, immediate or branch condition, a changed call target and, on AArch64, a changed relocation addend against the data a panic passes;
- `shared`: `shared.sh` rejects, on both architectures, one flipped instruction in `keccak_f`, an inserted instruction in `memset`, a changed first round constant, and a function with no instruction in both files;
- `aligns`: `aligns.sh --check` rejects, on both architectures, an alignment directive `memset` does not have, and on x86-64 one said to pad zero bytes;
- `kat`: `check-transcript-kat` rejects one flipped byte in a line of each kind;
- `statement`: `ProverAsm/Transcript/{X64,Arm}.lean` and the modules between them and the statement do not check against a changed statement that still elaborates: another sponge for an entry point, a changed constant or field of the layout, a result at another address, a smaller write set, a smaller stack, a region left out, another program placed, or a hypothesis replaced by `True`, with the one exception above.

### `formal/check-all.sh lean_prover_asm`

It runs `escape-scan.py` on `formal/Bridge` and the four projects the package builds, `lakefile-scan.py` with its test, `statement-scan.py`, `build-transcript.sh --check`, the builds of `formal/Bridge` and of the package, the executables, `lakefile-scan.py` again, `aligns.sh --check`, `shared.sh`, `faithful.sh`, `run/test-gates-mutation-transcript.sh`, `run/prover-check.sh`, `run/empirical-check.sh` without `--strict` (so a machine without `unicorn`, or one that is not Linux, skips those runs and passes), the axiom footprints with their test, `fast-check.sh`, and the kernel replay. Run for this project alone, it does not run `formal/tools/test-escape-scan.sh`, `formal/tools/test-statement-scan.sh` or `formal/tools/test-kernel-replay.sh`.

Whether a check is required for a merge, and whether a code-owner review is required, is a repository setting outside this tree.

## Pins

| Component | Fixed by | State |
| --- | --- | --- |
| `rustc` and the musl targets | `formal/Bridge/rustc/rust-toolchain.toml` | pinned, shared with the signature verifiers' assembly |
| Compiler flags, crate metadata, path remapping, entry crate | `formal/Bridge/rustc/build-transcript.sh` | pinned |
| Assembly | `formal/Bridge/rustc/SHA256SUMS-transcript`, checked by `build-transcript.sh --check` and by `faithful.sh` | pinned |
| The shared functions' assembly | `formal/Bridge/rustc/SHA256SUMS`, compared by `ingest/shared.sh` | pinned there |
| Known answers | `scripts/transcript_kat.txt`, checked by `scripts/transcript-kat.sh --check`; the helper's dependencies by `scripts/Cargo.lock` | pinned; the helper's compiler is the host's stable one |
| Kraken | `lakefile.toml`, at the commit of `formal/Proofs/elf` and `formal/Proofs/lean_sig_asm` | pinned by commit, on the fork `codygunton/kraken` (branch `leanvm/union-next3`: upstream `afdb3e72e` and branches not merged upstream, `formal/Proofs/elf/README.md`) |
| Lean and the Lean libraries | `lean-toolchain`, `lake-manifest.json` | pinned |
| `formal/Spec`, `formal/Bridge`, `formal/Proofs/elf`, `formal/Proofs/fast`, `formal/Proofs/lean_sig_asm` | path dependencies | move with the repository |
| `unicorn` | `prover-asm-proofs.yml`, at the version `sig-asm-proofs.yml` installs | pinned in CI only |
| `clang`, `llvm-readelf`, the linker, the runner image | the build environment | not pinned |

## If you build something else

| You change | What happens | What you have |
| --- | --- | --- |
| `state.rs`, `crates/keccak256/src`, `formal/Bridge/rustc/mem.rs` or `formal/Bridge/rustc/transcript.rs` so that the pinned assembly changes | `build-transcript.sh --check` fails until the assembly, `SHA256SUMS-transcript` and the proofs change together | no machine-code theorem until repaired (`.agents/skills/formal-prover-asm-repair/SKILL.md`) |
| Rust that leaves the pinned assembly as it is | every check passes | the theorems as they are |
| `state.rs` so that the steps change and the assembly with them | also `transcript-kat.sh --check`, then `check-transcript-kat` | as the first row; the specification is the verifier's, so a step that no longer follows it has no proof |
| `keccak256` so that `keccak_f` changes | also `ingest/shared.sh` here, and `formal/Bridge/rustc/build.sh --check` | no machine-code theorem in either package until `formal/Proofs/lean_sig_asm` is repaired first |
| The compiler version or its flags | `build-transcript.sh --check` and `build.sh --check` fail | no machine-code theorem until repaired |
| A workspace `cargo build` of the prover (`target-cpu=native`, `std`, `verifier::E`, the CPU tiers) | the Rust crate, not the proved assembly | tested Rust, no machine-code theorem |
| A program that links `formal/Bridge/rustc/asm/transcript-*.s` and calls the entry points | nothing in this repository checks its link (the empirical check's driver is the one such program, and it is run, not checked) | the instructions if the link keeps them, and the theorems if the caller also meets the hypotheses above |

## Open gaps

- No prover runs the proved code: no prover or binding links it, no linked-ELF checker reads a file for it, and no witness is on a linked layout. The theorems are about the pinned assembly, and the provers run other instructions compiled from the same source.
- Each theorem is about one call. No theorem composes calls or relates a prover's transcript to the verifier's.
- The state at `[u64; 3]` is related to the state at `verifier::E` by a test, and no `Scalar` implementation is proved.
- The pinned assembly is run on one transcript of known answers, not compared with Kraken step by step, and on AArch64 only under an emulator in CI. The assembler, the linker and the loader are trusted.
- The shared functions are those of `formal/Proofs/lean_sig_asm` by a comparison of text, not by a proof.
- No statement covers the trap paths, and the 24 bytes after the tag of an absent challenge are unspecified in every post-state.
- `transcript_keccak_f` is exported and has no statement.
- `-Z inline-mir=no` is an unstable option of the pinned compiler.
- Not covered: `grind`'s search (`dyn Search`, the batched `keccak256::first_nonce`, the choice of the smallest nonce; only the step after the search, `absorb_nonce`, is an entry point), `ProverState`'s transport (its `Vec`, `add_scalar`, the proof's bytes), `merkle.rs`, `from_label`, `sample_vec`, every SIMD path and every thread.
- One hypothesis is read by no proof: `CallHyps.ret` on AArch64.
- The witnesses' layouts are synthetic, and each has one entry state per entry point.
- Six lemmas are stated again here because `formal/Proofs/lean_sig_asm` keeps them `private` or in modules that import a verifier's proofs. Making them importable there would remove the copies.
- The two architectures read `observe` on the state's bytes through different definitions, each proved against the statement's sponge and not against the other.
- The kernel replay runs nightly and by hand, not on a pull request.
- The AArch64 pin moves with a line number of `state.rs`.
- The Kraken pin is on a personal fork, and `clang`, `llvm-readelf` and the linker are not pinned.
