# Machine-code proofs of the prover's Fiat-Shamir transcript

`formal/Proofs/lean_prover_asm` proves that the x86-64 and AArch64 assembly that the pinned `rustc` emits for the prover's Fiat-Shamir state (`FiatShamirState` of `crates/fiat_shamir_prover/src/state.rs`, at a scalar's three limbs) computes the transitions of the verifier's duplex sponge (`LeanVM.Protocol.Compile.Sponge`, `formal/Spec/Verifier/Transcript.lean`) on the state's bytes in memory, and writes nothing else outside its stack frame. Four entry points are proved on each architecture: `transcript_new`, `transcript_observe`, `transcript_sample` and `transcript_absorb_nonce`. The proofs are over the instruction semantics of [Kraken](https://github.com/codygunton/kraken) and the `Host` infrastructure of `formal/Bridge` and `formal/Proofs/elf`, and they call the contracts of `keccak_f`, `memcpy` and `memset` that `formal/Proofs/lean_sig_asm` proves.

[`TCB.md`](TCB.md) says what the theorems prove, what is checked, what is trusted, and what stands between the proved instructions and a prover that runs.

In this tree the source is gone: `crates/fiat_shamir_prover/src/state.rs` is #1205's split of the prover's state, and this tree's crate, `crates/prover/fiat_shamir_prover`, has no such file. The committed `formal/Bridge/rustc/asm/transcript-*.s`, whose hashes `SHA256SUMS-transcript` pins and `ingest/faithful.sh` checks, and the committed known answers `scripts/transcript_kat.txt` are what the proofs and the checks read. `build-transcript.sh`, `scripts/transcript-kat.sh` and the `pin` part of `run/test-gates-mutation-transcript.sh` cannot run, and neither `formal/check-all.sh lean_prover_asm` nor CI runs them (`formal/check-all.sh` says why). Below, a mention of `state.rs` or of those scripts describes the build as #1205 made it.

The transcript is the first block of the package. Each block has a directory `Transcript/` in every library.

## The entry points

`formal/Bridge/rustc/transcript.rs` exports the four functions over caller memory, each a call of the crate's code on a state of 240 bytes:

| Entry point | Crate | Sponge the state stands for after the call |
| --- | --- | --- |
| `transcript_new(fs, iv, public_input)` | `FiatShamirState::new` | `seeded iv publicInput` |
| `transcript_observe(fs, x)` | `observe` | `observed sponge x` |
| `transcript_sample(fs, out)` | `sample` | `(sampled sponge).2`, with the challenge `(sampled sponge).1` at `out` |
| `transcript_absorb_nonce(fs, nonce)` | `absorb_nonce`, the step that ends a grind | `nonceBound sponge nonce` |

`duplex` and `absorb` are not exported: rustc inlines them into the four. A fifth export, `transcript_keccak_f`, has no statement ([`TCB.md`](TCB.md), "The build").

## Statements

The statement files are in `formal/Bridge/ProverAsm/Statement/Transcript/`. They import no proof (`formal/tools/statement-scan.py` checks it), and they and their local import closure are `formal/Bridge/` and `formal/Spec/`, whose owners `.github/CODEOWNERS` names.

| File | Defines |
| --- | --- |
| `Spec.lean` | `seeded`, `observed`, `sampled` and `nonceBound`: the verifier's `seedInput`, `absorb`, `squeeze` and `absorbNonce` at `keccakF1600` |
| `Layout.lean` | `StateBytes bytes sponge`, the 240 bytes of a state of a sponge, with `stateSize` 240, `scalarSize` 24, `digestSize` 32, `lanesOffset` 32 and `lanesSize` 200 |
| `X64.lean`, `Arm.lean` | for each entry point its hypotheses (`NewHyps`, `ObserveHyps`, `SampleHyps`, `AbsorbNonceHyps`, over `CallHyps`, `ReadOnlyBuf`, `WritableBuf` and `StateAt`), its regions (`newRegions`, `observeRegions`, `sampleRegions`, `absorbNonceRegions`), its stack budget, its run (`NewRuns` and the three others, each to `Returns`), and its two statements (`NewCorrect`, `NewConfined` and the six others); the record `Theorems` of the eight; `roundConstsBytes`, the read-only data in rustc's assembly that the loader places (`tableAt`); on AArch64 `RetOutside` and the code each call runs (`newCodes` and the three others) |

Their local import closure includes `Spec.Verifier.Transcript` of `formal/Spec` and, in `formal/Bridge` (modules `Bridge.*`), `Bridge.Elf.{X64,Arm}.{Basic,Data}`, `Bridge.Elf.ReadRegions`, `Bridge.Elf.X64.Spec.Got`, `Bridge.Elf.Arm.{Host,Spec.Mem}`, `Bridge.NativeRustc{X64,Arm}.Rodata.Names` (the `.rodata` label `roundConstantsLabel`), the shared programs `Bridge.NativeRustc{X64,Arm}.Code.Common.{Program,Memcpy,KeccakF}` and, on x86-64, `Memset`, and the ingested entry points `Bridge.NativeRustcProver{X64,Arm}.Transcript.Code.{New,Observe,Sample,AbsorbNonce}`.

A `Correct` statement says: in any Kraken `Host` that places the entry point's program and those of its callees (`keccak_f`, for `transcript_new` also `memcpy`, and on x86-64 `memset`), from any entry state that meets the hypotheses, every execution returns to the caller with the state at the first argument a state of the sponge named above, every byte outside the state, the output and the stack frame as at entry, and the callee-saved registers kept. A `Confined` statement is the same run from the entry state with every byte outside the declared regions unmapped.

`StateBytes` describes the next permutation's input, not the sponge's state: the tag of `ground` at byte 0 (`1` when a grind's challenge waits, else `0`), its three limbs at 8 (any 24 bytes when none waits), the 25 lanes of `duplexInput sponge` at 32, and the count of waiting scalars at 232, at most `rateScalars`.

## Theorems

| Theorem | Module | States |
| --- | --- | --- |
| `ProverAsm.Transcript.X64.theorems_hold`, `ProverAsm.Transcript.Arm.theorems_hold` | `ProverAsm/Transcript/{X64,Arm}.lean` | `ProverAsm.Statement.Transcript.{X64,Arm}.Theorems` |
| `new_correct`, `new_confined`, `observe_correct`, `observe_confined`, `sample_correct`, `sample_confined`, `absorb_nonce_correct`, `absorb_nonce_confined` | `NativeRustcProver{X64,Arm}/Transcript/Proof/{New,Observe,Sample,AbsorbNonce}.lean` | the eight fields of `Theorems`, each from its entry point's contract (`new_spec`, `observe_spec`, `sample_spec`, `absorb_nonce_spec`) |
| `ProverAsm.Witness.{X64,Arm}.new_hypotheses_hold_together`, `observe_hypotheses_hold_together`, `sample_hypotheses_hold_together`, `absorb_nonce_hypotheses_hold_together` | `ProverAsm/Witness/{X64,Arm}.lean` (library `ProverAsmWitness`) | on one `Host`, the programs of each entry point are placed and an entry state meets its hypotheses |
| `ProverAsm.Witness.{X64,Arm}.theorems_apply` | `ProverAsm/Witness/{X64,Arm}.lean` | every field of `theorems_hold` applies to those entry states |
| `ProverAsm.Witness.stateBytes_exists` | `ProverAsm/Witness/Layout.lean` | every sponge with at most `rateScalars` scalars waiting has bytes that are a state of it |

`#guard_msgs` on `#print axioms` pins `theorems_hold`, the four `hypotheses_hold_together` and `theorems_apply` of each architecture to `propext`, `Classical.choice` and `Quot.sound`, and `stateBytes_exists` to `propext`.

## How the proofs go

- `NativeProver/Transcript/Model.lean` writes the steps of `state.rs` on the three values the state keeps (the lanes, the count, the challenge a grind drew), and `Holds` says which sponge they stand for. `holds_seeded`, `holds_observed`, `holds_sampled` and `holds_nonceBound` prove that each step keeps it, on the sponge the statement names. `Layout.lean` relates `Holds` to `StateBytes` (`stateBytes_of_holds`, `holds_of_stateBytes`), and `Bytes.lean` reads each step as a write on the 240 bytes.
- `formal/Bridge/NativeRustcProver{X64,Arm}/Transcript/Code/` holds the four programs, ingested from `formal/Bridge/rustc/asm/transcript-{x86_64,aarch64}.s` during elaboration.
- `NativeRustcProver{X64,Arm}/Transcript/Proof/` holds three modules for each entry point, here for `transcript_observe`: `ObserveExec.lean`, its blocks run by the symbolic executor of `formal/Proofs/elf`; `ObserveInv.lean`, its contract (`ObservePre`, `ObservePost`) and what its states keep between blocks; `Observe.lean`, the contract proved (`observe_spec`) from those of its callees, and the two end lemmas. On x86-64 `transcript_new` has `NewState.lean` too, the state it builds in its frame. `Frame.lean` gives each `Confined` from the contract and each `Correct` from its `Confined` (`returns_of_post`, `returns_of_frame`), `Rodata.lean` gives `keccak_f`'s round constants from the statement's (`rcAt_of_callHyps`), and `Common.lean` holds the facts about bytes and loads that two entry points share.

## What a caller establishes

Every hypothesis reads the arguments from the registers at entry. `Mapped` says that the bytes are data memory, `NoWrap` that they do not wrap around the address space, and `Apart` that two ranges are disjoint. `ReadOnlyBuf` is a buffer that holds given bytes, does not wrap and is apart from the stack; `WritableBuf` is a mapped buffer that does not wrap and is apart from the stack and from the round constants. `StateAt` says that the 240 bytes at an address are a state of a sponge.

| Hypotheses | x86-64 (`formal/Bridge/ProverAsm/Statement/Transcript/X64.lean`) | AArch64 (`formal/Bridge/ProverAsm/Statement/Transcript/Arm.lean`) |
| --- | --- | --- |
| `CallHyps` | `StackOk` for the entry point's budget; the return address in the 8 bytes at RSP; the 192 bytes of the round constants at their label, `ReadOnlyBuf` | `StackOk` for the budget; the round constants as on x86-64; `RetOutside`: the return address in X30 is at no directive of the functions the call runs |
| `NewHyps` | `CallHyps`; `fs` (RDI) a `WritableBuf` of 240 bytes; the digests at RSI and RDX, `ReadOnlyBuf` of 32 bytes each; `GotAt` for the GOT slots of `memset` and `memcpy`, apart from the stack and `fs` | as on x86-64 in X0, X1 and X2, without `GotAt` |
| `ObserveHyps` | `CallHyps`; `fs` (RDI) a `WritableBuf` and `StateAt` a sponge whose `ground` is `none`; the scalar at RSI, a `ReadOnlyBuf` of 24 bytes, `Apart` from `fs` | as on x86-64 in X0 and X1 |
| `SampleHyps` | `CallHyps`; `fs` (RDI) a `WritableBuf` and `StateAt` a sponge; `out` (RSI) a `WritableBuf` of 24 bytes, `Apart` from `fs` | as on x86-64 in X0 and X1 |
| `AbsorbNonceHyps` | `CallHyps`; `fs` (RDI) a `WritableBuf` and `StateAt` a sponge whose `ground` is `none`; the nonce in RSI | as on x86-64 in X0 and X1 |

The stack budgets, in bytes below the entry stack pointer, with `keccak_f`'s (x86-64: its 288 bytes and its return address; AArch64: 192 bytes):

| Budget | x86-64 | AArch64 |
| --- | --- | --- |
| `newStackSize` | 624 | 528 |
| `observeStackSize` | 336 | 240 |
| `sampleStackSize` | 320 | 224 |
| `absorbNonceStackSize` | 320 | 224 |

- `transcript_observe` and `transcript_absorb_nonce` require that no grind's challenge waits (`noGround`). The code traps otherwise (`absorb`'s `assert!`), and the statements say nothing of a trap.
- `StateBytes` bounds the waiting scalars by `rateScalars`, four. Every state the four entry points leave meets the bound, and with it the code never reaches its call of `slice_index_fail`. The statements say nothing of a state with a larger count ([`TCB.md`](TCB.md), "The statement").
- The digests of `transcript_new` may overlap each other and the state: the code reads both before it writes the state. The second argument of `transcript_observe` and of `transcript_sample` is apart from the state.
- The AArch64 run ends when the program counter reaches the return address in X30, so an end statement that should mean that the function ran also assumes `RetOutside`, as those of the signature verifiers do.

## Trusted parts

| Part | Where | Role |
| --- | --- | --- |
| Statement files and their closure | above | say what is proved; read, not proved |
| Specification | `formal/Spec/Verifier/Transcript.lean` | the verifier's `Sponge`, `seedInput`, `absorb`, `squeeze`, `absorbNonce`; `keccakF1600` |
| Layout | `formal/Bridge/ProverAsm/Statement/Transcript/Layout.lean` | `StateBytes`: which 240 bytes are a state of a sponge |
| Assembly ingestion | `formal/Bridge/RustcIngest/` (Lean meta code) | turns `formal/Bridge/rustc/asm/*.s` into the Kraken programs during elaboration |
| Kraken's parsers and printers | `Kraken/{X64,AArch64}/Parser*` in the pinned Kraken | the parsers turn assembly text into `Program` values; `ingest/faithful.sh` uses the printers |
| Kraken's semantics | `Kraken/{X64,AArch64}/Semantics.lean` in the pinned Kraken | `step1`, the meaning of each instruction |
| The shared functions' proofs | `formal/Proofs/lean_sig_asm` (`keccakF_spec`, `Mem.Memcpy.memcpy_spec`, `Mem.Memset.memset_spec`) | proved there, on the programs the statements place; `ingest/shared.sh` checks that this assembly's copies are the same instructions, by comparing text |
| Lean kernel, compiler, runtime | the toolchain | check the theorems; run `check-transcript-kat` and the printers |

## What is proved: one configuration

A theorem here is about the instructions of one exact build. Five things fix it, and changing any of them can change the emitted instructions:

| Input | Value | Where it is fixed |
| --- | --- | --- |
| Source | `crates/fiat_shamir_prover/src/state.rs` and `crates/keccak256/src` at the checked-out commit | repository |
| Entry crate | `formal/Bridge/rustc/transcript.rs`, with `state.rs` as a module at `FiatShamirState<[u64; 3]>`, and `formal/Bridge/rustc/mem.rs`, in one LTO module with `keccak256` | `formal/Bridge/rustc/` |
| Compiler | the pinned `rustc` channel | `formal/Bridge/rustc/rust-toolchain.toml` |
| Flags | those of `formal/Bridge/rustc/build.sh` (plain `rustc`, edition 2024, `opt-level=3`, `codegen-units=1`, `lto=fat`, `panic=abort`, `-C llvm-args=-align-all-functions=4` on x86-64, no debug assertions or overflow checks, target CPU `x86-64` or `generic`, SSE/SSE2 and NEON disabled, crates without `std`), and on the entry crate `-Z inline-mir=no` under `RUSTC_BOOTSTRAP=1` | `formal/Bridge/rustc/build-transcript.sh` |
| Targets | `x86_64-unknown-linux-musl` and `aarch64-unknown-linux-musl`, each proved separately | `formal/Bridge/rustc/build-transcript.sh` |

The prover's own build is none of these: it compiles `state.rs` at `verifier::E` with the workspace's flags ([`TCB.md`](TCB.md), "The build").

## Reproducible assembly and hash pinning

`formal/Bridge/rustc/SHA256SUMS-transcript` pins the SHA-256 hashes of the two assembly files that the proofs read, `formal/Bridge/rustc/asm/transcript-{x86_64,aarch64}.s`.

```sh
formal/Bridge/rustc/build-transcript.sh          # writes asm/transcript-*.s, and fails unless the hashes match SHA256SUMS-transcript
formal/Bridge/rustc/build-transcript.sh --check  # rebuilds in two fresh trees at different depths, checks SHA256SUMS-transcript and asm/transcript-*.s
formal/Bridge/rustc/build-transcript.sh --pin    # writes asm/transcript-*.s and SHA256SUMS-transcript, after an intentional change
formal/Proofs/lean_prover_asm/ingest/aligns.sh   # writes asm/transcript-*.aligns, the alignment directives the ingestion reads (--check: fails when one is stale)
formal/Proofs/lean_prover_asm/ingest/shared.sh   # keccak_f, memcpy, memset and the round constants are those of the signature verifiers' assembly
formal/Proofs/lean_prover_asm/ingest/faithful.sh # each ingested entry point, printed and assembled, is rustc's
```

Only `--pin` writes `SHA256SUMS-transcript`, so any change to a pinned file fails `build-transcript.sh --check` until the assembly, `SHA256SUMS-transcript` and the proofs change together. The AArch64 file also holds the panic location of `absorb`'s `assert!` (the path of `state.rs` from `formal/Bridge/rustc`, the line and the column), so a Rust edit above that line changes it and moves no proved instruction. `formal/Bridge/rustc/build.sh` pins the signature verifiers' assembly in the same `asm/`, and each script leaves the other's files alone.

After an intentional change, follow `.agents/skills/formal-prover-asm-repair/SKILL.md`.

## How to run the gates

From the repository root:

```sh
formal/check-all.sh lean_prover_asm
```

It runs the scanners, `formal/Bridge/rustc/build-transcript.sh --check`, the builds of `formal/Bridge` and of the package with the witnesses and the executables, `formal/tools/fast-check.sh` (no executable reaches the statement's slow Keccak), `ingest/aligns.sh --check`, `ingest/shared.sh`, `ingest/faithful.sh`, `run/test-gates-mutation-transcript.sh`, `run/prover-check.sh` (the known answers and the axioms of the end theorems and the witnesses), `run/empirical-check.sh` (the pinned assembly run on the known answers, skipping the runs the machine cannot make), the axiom footprint of every module, and `formal/tools/kernel-replay.sh` on `formal/Bridge` and the package. It needs `rustup`, `cargo`, `clang` with the two musl targets and `llvm-readelf`; the empirical check also an LLVM linker (`ld.lld`, or the toolchain's `rust-lld`) and, for its emulated runs, `python3` with `unicorn`.

From `formal/Proofs/lean_prover_asm`:

```sh
lake build                               # every library, the witnesses among them, with warnings as errors
run/prover-check.sh                      # the known answers, then the axioms of the end theorems and the witnesses
run/axioms.sh                            # the axiom footprint of every checked declaration (--kernel: of the kernel-mode build)
run/test-gates-mutation-transcript.sh    # each gate fails on a real change (parts: pin, compare, shared, aligns, kat, statement)
run/empirical-check.sh                   # the pinned assembly, linked with run/replay-kat.c, reproduces the known answers (--strict: no run skipped)
scripts/transcript-kat.sh --check        # scripts/transcript_kat.txt is what crates/fiat_shamir_prover prints
```

`.github/workflows/prover-asm-proofs.yml` runs the same checks in one job, `lean-prover-asm-formalization` of `lean.yml`, with `run/empirical-check.sh --strict` (x86-64 on the runner's processor, both architectures under Unicorn), and the kernel replay on scheduled and manual runs only.

The package requires `formal/Proofs/lean_sig_asm`, `formal/Proofs/elf`, `formal/Proofs/fast`, `formal/Bridge` and `formal/Spec` by path, and Kraken and Mathlib at the commits `formal/Proofs/lean_sig_asm` pins.

## What the theorems do not cover

- **The prover as it runs**: no prover and no binding links or calls these entry points. The theorems are about the pinned assembly's instructions at a layout, and the prover's build compiles other instructions from the same source. The one program that links them is the test driver of `run/empirical-check.sh`.
- **A transcript**: each theorem is about one call. No theorem composes calls, and none says that a prover's transcript is the one the verifier replays.
- **The scalar type**: the code is compiled at three `u64` limbs. A crate test, not a proof, relates that state to the one over `verifier::E`, and no `Scalar` implementation is proved.
- **The rest of `fiat_shamir_prover`**: `grind`'s search for a nonce, `ProverState` and the proof's bytes, `merkle.rs`, `from_label`, `sample_vec`.
- **Vectorized or `std` builds, threads**: only the pinned configuration above is proved, and one call at a time.
- **Other compiler versions or flags**.
- **`transcript_keccak_f`**: exported, with no statement.
- **The trap paths**: a call of `transcript_observe` or `transcript_absorb_nonce` with a grind's challenge waiting, and any call on bytes that are no state.

[`TCB.md`](TCB.md) gives each of these with its reason.
