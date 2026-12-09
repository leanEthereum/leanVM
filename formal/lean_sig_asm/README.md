# Machine-code proofs of the leanSPHINCS verifier

`formal/lean_sig_asm` proves, for the x86-64 and AArch64 assembly that the pinned `rustc` emits for the signature verifiers, the contracts of the functions that `lean_sphincs::verify` and `lean_xmss::verify` share: `memcpy`, `memset`, `keccak_f`, `Hasher::update`, `Hasher::finalize` and `keccak256::hash` (below). The proofs are over the instruction semantics of [Kraken](https://github.com/kevaundray/kraken) and the `Host` infrastructure of `formal/elf`.

## Status of the leanSPHINCS verifier's proof

The machine-code proof of the leanSPHINCS verifier itself (`sphincs_verify` and the two bindings wrappers, with the statements and theorems described below under "Statements" and "Theorems") is about the previous Rust, the 128-bit leanSPHINCS. It is not current for this branch, and it is not built or checked: its sources stay in the tree (`SphincsAsm/`, `Native/Sphincs/`, `NativeRustc/Sphincs/`, `NativeRustc{Arm,X64}/{Sphincs,SphincsVerify,LayerRead,Wrapper}`, the executables under `cli/` that import them), `lakefile.toml` builds none of them and `formal/check-all.sh` checks none of them.

- The Linux bindings link the assembly pinned here (`rustc/asm/*.s`), which is compiled from the 144-bit Rust. Its machine code is not proved until the proof of the verifier is redone for it.
- What is proved and checked is the shared functions below, the ingestion of the assembly (`wrappers.sh --check`, `faithful.sh`) and the reproducibility of the pinned assembly (`build.sh --check`).
- Everything below that speaks of the theorems of `SphincsAsm` or of the linked-ELF checkers describes that previous proof.

[`TCB.md`](TCB.md) says what the theorems prove, what is checked, what is trusted, and which shipped artifact holds the proved bytes, for the same previous proof.

## Statements (the previous verifier, not built)

The statement files are in `SphincsAsm/Statement/`. They import no proof (`formal/tools/statement-scan.py` checks it), and `.github/CODEOWNERS` names the owners of each file in their local import closure.

| File | Defines |
| --- | --- |
| `Decode.lean` | `pkSize`, `msgSize`, `sigSize` |
| `X64.lean`, `Arm.lean` | `VerifyCorrect`, `VerifyConfined`, `WrapperBoolConfined`, `WrapperBoolCorrect`, `WrapperCheckedInvalid`, `WrapperCheckedInvalidCorrect`, `WrapperCheckedValidConfined`, `WrapperCheckedValidCorrect`, `sphincsStackSize`, `wrapperStackSize`, and the record `Theorems` of all of them; `roundConstsBytes` and `layerHeightsBytes`, the tables in rustc's assembly that the loader places (`tableAt`) |
| `BinaryX64.lean`, `BinaryArm.lean` | `WrapperMode`, `sphincs{X64,Arm}ElfSpecFor`, `WrapperTheoremsOn`, and `LinkedElfVerifyConfined mode`: the conclusions of `VerifyConfined` and of the selected wrappers' confined theorems on the `Host` built from any layout that `verify{X64,Arm}Elf` accepts |

Their local import closure includes `Elf.{X64,Arm}.{Basic,Data,Restrict,Spec.*}`, `Elf.Arm.Host`, `Elf.{X64,Arm}.BinaryBridge`, `Elf.Binary.*`, `Elf.ElfWitness`, `Native.Sphincs.Layout` (`checkedErrorCode`), `NativeRustc{X64,Arm}.Rodata.Names` (the `.rodata` labels and `deadLabels`), and the ingested programs `NativeRustc{X64,Arm}.{Code,Wrapper.Code}.*`.

## Theorems (the previous verifier, not built)

| Theorem | Module | States |
| --- | --- | --- |
| `SphincsAsm.X64.theorems_hold`, `SphincsAsm.Arm.theorems_hold` | `SphincsAsm/{X64,Arm}.lean` | `SphincsAsm.Statement.{X64,Arm}.Theorems` |
| `verify_confined_implies_correct`, `verify_correct_implies_confined`, `verifyConfined_iff_verifyCorrect` | `SphincsAsm/{X64,Arm}.lean` | `VerifyConfined` and `VerifyCorrect` are equivalent |
| `SphincsAsm.{X64,Arm}.linkedElfVerifyConfined` | `SphincsAsm/{X64,Arm}.lean` | `LinkedElfVerifyConfined mode` for every `mode`, a layout instance: its proof does not use the ELF bytes |
| `SphincsAsm.Witness.{X64,Arm}.hypotheses_hold_together` | `SphincsAsm/Witness/{X64,Arm}.lean` (library `SphincsAsmWitness`) | the hypotheses of the theorems hold together on the `Host` of one real linked library's layout |

`#guard_msgs` on `#print axioms` pins `theorems_hold`, `verify_confined_implies_correct`, `verifyConfined_iff_verifyCorrect`, `linkedElfVerifyConfined` and `hypotheses_hold_together` to `propext`, `Classical.choice` and `Quot.sound`.

## The shared functions: what is proved

Each function meets its contract (`Spec entry Pre Post`) wherever its code is placed in the program (`Placed`), on each architecture:

| function | x86-64 (`NativeRustcX64`) | AArch64 (`NativeRustcArm`) |
| --- | --- | --- |
| `memcpy` | `Mem.Memcpy.memcpy_spec` | `Mem.Memcpy.memcpy_spec` |
| `memset` | `Mem.Memset.memset_spec` | `Mem.Memset.memset_spec` |
| `keccak_f` | `keccakF_spec` | `keccakF_spec` |
| `Hasher::update` | `Hasher.Update.update_spec` | `Hasher.Update.update_spec` |
| `Hasher::finalize` | `Hasher.Finalize.finalize_spec` | `Hasher.Finalize.finalize_spec` |
| `keccak256::hash` | `Hasher.Hash.hash_spec` | `Hasher.Hash.hash_spec` |

`update_spec` takes the contracts of `memcpy` and `keccak_f` as hypotheses, `finalize_spec` takes those and, on x86-64, the contract of `memset`, and `hash_spec` takes all three. `callees` (`Callees.lean`) closes them: from the six `Placed` facts alone, it gives `Callees`, the six contracts each at its function's entry. `hash_spec` says that the 32 bytes at the output become `Keccak.hashBytes`, the statement's Keccak-256 (`keccak256`) of the input. rustc compiles `keccak256::hash` for its callers' lengths, all shorter than a block: one padded block, right for lengths below 135 on AArch64 (it reads both pad bytes before it writes either) and below 136 on x86-64, which `HashPre` asks.

- `Common.rc_data` (`Rodata.lean`): the table at `roundConstantsLabel` in the data of the shared functions' program (`Common.rodata`, ingested from rustc's assembly) is Keccak's round constants (`rcBytes`), checked by the kernel. `RcAt.of_table` derives `RcAt` from that table (`rcTable`) at its label, so a loader that places rustc's data meets it.
- `Common.<Fn>.code_noZmmsDf` (x86-64): no shared function writes the vector registers or the direction flag, which the contracts do not mention; `Eventually.lift_stripZmmsDf` (`Elf.X64.Frame`) turns this into their preservation.

The root modules `NativeRustcX64.lean` and `NativeRustcArm.lean` pin the axioms of `callees`, `Common.rc_data` and `RcAt.of_table` to Lean's standard ones.

## The shared functions: what a caller establishes

A call meets the callee's precondition. Every precondition reads the arguments from the registers at entry. `Mapped` says that the bytes are data memory, `NoWrap` that they do not wrap around the address space, and `Apart` that two ranges are disjoint. The stack budgets are the constants `keccakFStack`, `updateStack`, `finalizeStack` and `hashStack` of `Spec/Keccak.lean`. `RcAt` says that the 192 bytes of the round constants are at their label and apart from the stack. `HasherHolds` says that the 344 bytes at `h` are a hasher that has absorbed some input.

| contract | x86-64 (`Elf/X64/Spec/Mem.lean`, `NativeRustcX64/Spec/Keccak.lean`) | AArch64 (`Elf/Arm/Spec/Mem.lean`, `NativeRustcArm/Spec/Keccak.lean`) |
| --- | --- | --- |
| `MemcpyPre` | the return address at RSP mapped (`StackOk m 0`); `dst` and `src` `Mapped` and `NoWrap` over `n`, `Apart` from each other; `dst` `Apart` from the return address | `dst` and `src` `Mapped` and `NoWrap` over `n`, `Apart` from each other |
| `MemsetPre` | `StackOk m 0`; `dst` `Mapped` and `NoWrap` over `n`, `Apart` from the return address | `dst` `Mapped` and `NoWrap` over `n` |
| `KeccakFPre` | `StackOk m keccakFStack`; `RcAt`; the 200-byte state `Mapped`, `NoWrap`, `Apart` from the stack and from the round constants | `StackOk m keccakFStack` (SP 16-byte aligned); `RcAt`; the state as on x86-64 |
| `UpdatePre` | `StackOk m updateStack`; `RcAt`; `HasherHolds` at `h`; `h` (344 bytes) and `data` (`n` bytes) `Mapped`, `NoWrap`, `Apart` from each other and from the stack; `h` `Apart` from the round constants; `GotAt` for `memcpy`'s GOT slot, apart from the stack and `h` | as on x86-64, without `GotAt` |
| `FinalizePre` | `StackOk m finalizeStack`; `RcAt`; `HasherHolds` at `h`; `h` (344 bytes) and `out` (32 bytes) `Mapped`, `NoWrap`, `Apart` from each other and from the stack; `out` `Apart` from the round constants; `GotAt` for the GOT slots of `memcpy` and `memset`, apart from the stack, `out` and `h` | as on x86-64, without `GotAt` |
| `HashPre` | the length `n` below 136; `StackOk m hashStack`; `RcAt`; `data` (`n` bytes) and `out` (32 bytes) `Mapped`, `NoWrap`, `Apart` from the stack; `GotAt` for the GOT slots of `memcpy` and `memset`, apart from the stack | `n` below 135; the rest as on x86-64, without `GotAt` |

- `memcpy`'s contract needs `dst` and `src` disjoint, so it does not cover `dst = src`.
- `HashPre` does not separate `out` from `data` or the round constants: `keccak256::hash` writes the output after its last read of both.
- The AArch64 `Spec` ends when the program counter reaches the return address in X30, so it holds before the function returns when X30 points into the function's own code: at step 0 when X30 is the entry, and after a few steps when it is a later instruction. An end theorem that should mean that the function ran also assumes that the return address lies outside the placed code; `retOf m ≠ entry` excludes only step 0.

## Trusted parts

| Part | Where | Role |
| --- | --- | --- |
| Statement files and their closure | above | say what is proved; read, not proved |
| Specification | `formal/Statement/LeanSphincs.lean`, `Native/Sphincs/Layout.lean` | `Sphincs.verifyWithKeccak`, `checkedErrorCode` |
| Assembly ingestion | `formal/elf/RustcIngest/` (Lean meta code, about 1,100 lines: `wc -l formal/elf/RustcIngest/*.lean`) | turns `rustc/asm/*.s` into the Kraken programs during elaboration |
| Kraken's parsers and printers | `Kraken/{X64,AArch64}/Parser*` in the pinned Kraken (about 6,000 lines without tests) | the parsers turn assembly text into `Program` values, through `implemented_by` an `unsafe` function; `rustc/ingest/faithful.sh` uses the printers |
| Kraken's semantics | `Kraken/{X64,AArch64}/Semantics.lean` in the pinned Kraken | `step1`, the meaning of each instruction |
| Linked-ELF checkers | `cli/CheckLinkedElf{X64,Arm}.lean`, `formal/elf/Elf/Binary/`, `formal/elf/Elf/{X64,Arm}/BinaryBridge.lean` | compiled Lean that checks a linked file against the proved programs; checked by tests, not proved |
| Lean kernel, compiler, runtime | the toolchain | check the theorems; run the checkers |

## What is proved: one configuration

A theorem here is about the instructions of one exact build. Five things fix it, and changing any of them can change the emitted instructions:

| Input | Value | Where it is fixed |
| --- | --- | --- |
| Source | `crates/keccak256/src`, `crates/lean_xmss/src`, `crates/lean_sphincs/src` at the checked-out commit | repository |
| Entry crate | `rustc/signatures.rs` with `sphincs.rs`, `xmss.rs`, `mem.rs`, `runtime.rs`: both signature verifiers in one LTO module; `rustc/wrapper.rs` for the wrappers | `rustc/` |
| Compiler | the pinned `rustc` channel | `rustc/rust-toolchain.toml` |
| Flags | plain `rustc`, edition 2024, `opt-level=3`, `codegen-units=1`, `lto=fat`, `panic=abort`, `-C llvm-args=-align-all-functions=4` (x86-64), no debug assertions or overflow checks, target CPU `x86-64` or `generic`, SSE/SSE2 and NEON disabled, crates without `std` | `rustc/build.sh` |
| Targets | `x86_64-unknown-linux-musl` and `aarch64-unknown-linux-musl`, each proved separately | `rustc/build.sh` |

The entry crate is pinned as a whole because fat LTO compiles `sphincs_verify` and `xmss_verify` in one module: dropping `xmss_verify` from `signatures.rs` changes the instructions of the shared callees (`Hasher::update` and `Hasher::finalize`).

## Reproducible assembly and hash pinning

`rustc/SHA256SUMS` pins the SHA-256 hashes of the four assembly files that the proofs read: `rustc/asm/signatures-{x86_64,aarch64}.s` and `rustc/asm/wrapper-{x86_64,aarch64}.s`. They stay committed for offline, container and source-distribution builds of the bindings.

```sh
formal/lean_sig_asm/rustc/build.sh          # writes asm/*.s, and fails unless the hashes match SHA256SUMS
formal/lean_sig_asm/rustc/build.sh --check  # rebuilds in two fresh trees at different depths, checks SHA256SUMS and asm/*.s
formal/lean_sig_asm/rustc/build.sh --pin    # writes asm/*.s and SHA256SUMS, after an intentional change
```

- Only `--pin` writes `SHA256SUMS`, so any change to a pinned file fails `build.sh --check` until the assembly, `SHA256SUMS`, the wrappers and the proofs change together. The pinned file also holds `xmss_verify` and source line numbers of panic locations, so a Rust edit that moves no proved instruction can still change it.
- `bindings/proved_sphincs/build.rs` assembles the committed `asm/*.s`, runs `build.sh` when they are missing, and checks them against `SHA256SUMS` before it assembles them.

After an intentional change, follow `.agents/skills/formal-sig-asm-repair/SKILL.md`.

## How to run the gates

From the repository root:

```sh
formal/check-all.sh elf lean_sig_asm
```

- `formal/check-all.sh elf lean_sig_asm` runs the scanners, `rustc/build.sh --check`, the builds of `formal/elf` and `formal/lean_sig_asm`, `rustc/ingest/wrappers.sh --check`, `rustc/ingest/faithful.sh`, the axiom checks, and `formal/tools/kernel-replay.sh` on both projects. It needs `rustup` and `clang`.
- `formal/tools/kernel-replay.sh formal/elf formal/lean_sig_asm` runs the kernel replay alone, after a build: `leanchecker` adds every module of both projects, and of their Kraken closure, again through the kernel.
- `run/` holds the empirical checks of the previous leanSPHINCS proof (`empirical-check.sh` and the scripts it calls, which build the executables that `lakefile.toml` no longer defines). Nothing runs them now.

`.github/workflows/sig-asm-proofs.yml` runs the gate and the scanner tests in one job.

## What the previous verifier's theorems do not cover

- **Non-Linux targets**: macOS, Windows and other architectures compile the Rust crate (`proved_sphincs::USING_PROVED_ASM` is `false`).
- **Vectorized or `std` builds**: workspace Cargo builds (`target-cpu=native` in `.cargo/config.toml`) and the crates' `std` feature are not the proved assembly.
- **Other compiler versions or flags**: only the pinned configuration above is proved.
- **Linked files**: the theorems are about the programs at a layout. `check-linked-elf-{x64,arm}` checks that a linked file holds them at the layout it reports; no theorem is about the file's bytes ([`TCB.md`](TCB.md)).
- **Operations other than `verify`**: key generation, signing and the serialization writers.

The theorems take the key, the message and the signature as the byte types of `formal/Statement/LeanSphincs.lean` (`Sphincs.PublicKey`, `HashSig.Message`, `Sphincs.Signature`), so the statement reads their fields with its own readers. `cli/CheckSphincsBytesKat.lean` checks `Sphincs.verifyWithKeccak` on bytes against the fixed-size EthLib vectors and `known_answer.hex`.
