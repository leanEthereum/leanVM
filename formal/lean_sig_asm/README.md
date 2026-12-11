# Machine-code proofs of the leanSPHINCS verifier

`formal/lean_sig_asm` proves that the x86-64 and AArch64 assembly that the pinned `rustc` emits for `lean_sphincs::verify` (`sphincs_verify`), and for the two bindings wrappers `sphincs_verify_bool` and `sphincs_verify_checked`, returns the verdict of `Sphincs.verifyWithKeccak` (`formal/Statement/LeanSphincs.lean`) on raw wire bytes. The proofs are over the instruction semantics of [Kraken](https://github.com/kevaundray/kraken) and the `Host` infrastructure of `formal/elf`.

[`TCB.md`](TCB.md) says what the theorems prove, what is checked, what is trusted, and which shipped artifact holds the proved bytes.

## Statements

The statement files are in `SphincsAsm/Statement/`. They import no proof (`formal/tools/statement-scan.py` checks it), and `.github/CODEOWNERS` names the owners of each file in their local import closure.

| File | Defines |
| --- | --- |
| `Decode.lean` | `pkSize`, `msgSize`, `sigSize` |
| `X64.lean`, `Arm.lean` | `VerifyCorrect`, `VerifyConfined`, `WrapperBoolConfined`, `WrapperBoolCorrect`, `WrapperCheckedInvalid`, `WrapperCheckedInvalidCorrect`, `WrapperCheckedValidConfined`, `WrapperCheckedValidCorrect`, `sphincsStackSize`, `wrapperStackSize`, and the record `Theorems` of all of them; `roundConstsBytes`, `oneByteBytes` and, on AArch64, `frameBytes`, the read-only data in rustc's assembly that the loader places (`tableAt`); `pkSize` 36, `msgSize` 36 and `sigSize` 9930 are in `Decode.lean` |
| `BinaryX64.lean`, `BinaryArm.lean` | `WrapperMode`, `sphincs{X64,Arm}ElfSpecFor`, `WrapperTheoremsOn`, and `LinkedElfVerifyConfined mode`: the conclusions of `VerifyConfined` and of the selected wrappers' confined theorems on the `Host` built from any layout that `verify{X64,Arm}Elf` accepts |

| `BytesArm.lean`, `FileArm.lean`, `EncArm.lean` | AArch64 `sphincs_verify` on a machine whose code is bytes: `closedSpec`, `TablesInMemory`, `VerifyConfinedRunOn`, `LoadedVerifyConfined` (any code memory that holds bytes the strict matcher accepts); `TablesFromFile`, `FileVerifyConfined` and `FileBytesVerifyConfined` (the memory of a loaded static executable that passes `strictFileOk`, with the tables taken from the file); and the same three for the machine that decodes by the encoding relation `Encodes` (`LoadedVerifyConfinedEnc`, `FileVerifyConfinedEnc`, `FileBytesVerifyConfinedEnc`) |

Their local import closure includes `Elf.{X64,Arm}.{Basic,Data,Restrict,Spec.*}`, `Elf.Arm.Host`, `Elf.{X64,Arm}.BinaryBridge`, `Elf.Arm.{ByteMachine,Loader,Encoding,EncMachine}`, `Elf.Binary.*`, `Elf.ElfWitness`, `Native.Sphincs.Layout` (`checkedErrorCode`), `NativeRustc{X64,Arm}.Rodata.Names` (the `.rodata` labels `roundConstantsLabel` and `oneByteLabel`, on AArch64 `frameLabel`, and `deadLabels`), and the ingested programs `NativeRustc{X64,Arm}.{Code,Wrapper.Code}.*`.

## Theorems

| Theorem | Module | States |
| --- | --- | --- |
| `SphincsAsm.X64.theorems_hold`, `SphincsAsm.Arm.theorems_hold` | `SphincsAsm/{X64,Arm}.lean` | `SphincsAsm.Statement.{X64,Arm}.Theorems` |
| `verify_confined_implies_correct`, `verify_correct_implies_confined`, `verifyConfined_iff_verifyCorrect` | `SphincsAsm/{X64,Arm}.lean` | `VerifyConfined` and `VerifyCorrect` are equivalent |
| `SphincsAsm.{X64,Arm}.linkedElfVerifyConfined` | `SphincsAsm/{X64,Arm}.lean` | `LinkedElfVerifyConfined mode` for every `mode`, a layout instance: its proof does not use the ELF bytes |
| `SphincsAsm.Witness.{X64,Arm}.hypotheses_hold_together` | `SphincsAsm/Witness/{X64,Arm}.lean` (library `SphincsAsmWitness`) | the hypotheses of the theorems hold together on the `Host` of one real linked library's layout |
| `SphincsAsm.BytesArm.loadedVerifyConfined`, `SphincsAsm.FileArm.{fileVerifyConfined,fileBytesVerifyConfined}`, `SphincsAsm.EncArm.{loadedVerifyConfinedEnc,fileVerifyConfinedEnc,fileBytesVerifyConfinedEnc}` | `SphincsAsm/{BytesArm,FileArm,EncArm}.lean` | the statements of `Statement/{BytesArm,FileArm,EncArm}.lean`: AArch64 `sphincs_verify`, for static executables in strict mode ([`TCB.md`](TCB.md), "AArch64: the bytes of a static executable") |
| `SphincsAsm.FileArm.tablesFromFile_iff`, `strictFileOk_of_checkLinkedElfArm` | `SphincsAsm/FileArm.lean` | for a file that passes `strictFileOk`, the tables as the loader left them are the tables in memory; `checkLinkedElfArm closedSpec` accepting gives `strictFileOk` |
| `SphincsAsm.Witness.{BytesArm,FileArm}.hypotheses_hold_together`, `Witness.FileArm.verifyConfinedFileOn`, `Witness.EncArm.verifyConfinedFileEncOn` | `SphincsAsm/Witness/{BytesArm,FileArm,EncArm}.lean` and the files below them (library `SphincsAsmWitness`) | the hypotheses of those statements hold together on one static AArch64 link of `sphincs_verify`, and the contracts on it |

`#guard_msgs` on `#print axioms` pins `theorems_hold`, `verify_confined_implies_correct`, `verifyConfined_iff_verifyCorrect`, `linkedElfVerifyConfined`, `hypotheses_hold_together` and each theorem of the three rows above to `propext`, `Classical.choice` and `Quot.sound`.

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

## leanXMSS's verifier

`xmss_verify` (`rustc/xmss.rs`, all of `lean_xmss` inlined) on the 36-byte key, the 36-byte message and the 1894-byte signature returns `LeanXmss.verifyWithKeccak` of the bytes, and does so with every byte unmapped outside its stack, its inputs, the round constants, (on AArch64) the framed context that the digest's input copies from `.rodata`, and (on x86-64) the two GOT slots. The statements are `VerifyCorrect` and `VerifyConfined` in `XmssAsm/Statement/{X64,Arm}.lean`: modules of definitions that import no proof (`tools/statement-scan.py`), and what a reader checks. `XmssAsm/{X64,Arm}.lean` prove them (`theorems_hold`) from `XmssVerifier.verify_correct` and `verify_confined` in `NativeRustc{X64,Arm}/Xmss.lean`. The AArch64 theorems assume a return address in X30 other than the entry.

`xmss_verify_bool` and `xmss_verify_checked` (`rustc/xmss_wrapper.rs`, pinned as `asm/xmss-wrapper-*.s`) have the theorems the leanSPHINCS wrappers have, as fields of the same `Theorems` records: `WrapperBoolConfined`, `WrapperCheckedInvalid` (a rejected pointer or length returns its code of `checkedErrorCode` and reads no input), `WrapperCheckedValidConfined`, and their `Correct` forms. The proofs are `NativeRustc{X64,Arm}/Wrapper/Xmss/Proof.lean`. The wrappers need 16 bytes of stack more than `xmss_verify`.

`XmssAsm.{X64,Arm}.linkedElfVerifyConfined` proves `LinkedElfVerifyConfined mode` for every wrapper mode (`XmssAsm/Statement/Binary{X64,Arm}.lean`): on the `Host` built from a layout that `verify{X64,Arm}Elf` accepts against `xmss{X64,Arm}ElfSpecFor mode`, the conclusions of `VerifyConfined` and of the confined theorems of the wrappers of `mode` hold. `XmssAsm/Witness/Arm.lean` (library `XmssAsmWitness`) shows that the hypotheses of `VerifyCorrect` hold together on the layout of a linked AArch64 ELF without wrappers. `check-linked-elf-xmss-{x64,arm}` (`--wrappers all|bool|checked|none`, `all` without the option) accept linked files of each architecture, without and with the wrappers (`run/xmss-check.sh`); there is no x86-64 witness yet (`TCB.md`).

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
| Entry crate | `rustc/signatures.rs` with `sphincs.rs`, `xmss.rs`, `mem.rs`, `runtime.rs`: both signature verifiers in one LTO module; `rustc/wrapper.rs` and `rustc/xmss_wrapper.rs` for the wrappers | `rustc/` |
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
(cd bindings && cargo build --release -p lean-pq-native)
formal/lean_sig_asm/run/empirical-check.sh --callers native,go
```

- `formal/check-all.sh elf lean_sig_asm` runs the scanners, `rustc/build.sh --check`, the builds of `formal/elf` and `formal/lean_sig_asm` with the witnesses, `rustc/ingest/wrappers.sh --check`, `rustc/ingest/faithful.sh`, the axiom checks, and `formal/tools/kernel-replay.sh` on both projects. It needs `rustup` and `clang`.
- `formal/tools/kernel-replay.sh formal/elf formal/lean_sig_asm` runs the kernel replay alone, after a build: `leanchecker` adds every module of both projects, and of their Kraken closure, again through the kernel.
- `run/empirical-check.sh` runs the checks on concrete inputs and binaries: the known-answer vectors, live snapshots and kernel-checked witnesses, the x86-64 CPU comparisons, the AArch64 lockstep against Unicorn, the linked-ELF checkers and their tests, the gate mutation tests, and Kraken's own tests. It needs `clang`, `llvm`, `gdb`, Go, and Python's `unicorn` package; `--callers python,node` also needs the Python and Node.js bindings built.

`.github/workflows/sig-asm-proofs.yml` runs all three, and the scanner tests, in one job.

## What the theorems do not cover

- **Non-Linux targets**: macOS, Windows and other architectures compile the Rust crate (`proved_sphincs::USING_PROVED_ASM` is `false`).
- **Vectorized or `std` builds**: workspace Cargo builds (`target-cpu=native` in `.cargo/config.toml`) and the crates' `std` feature are not the proved assembly.
- **Other compiler versions or flags**: only the pinned configuration above is proved.
- **Linked files**: the theorems are about the programs at a layout. `check-linked-elf-{x64,arm}` checks that a linked file holds them at the layout it reports; no theorem is about the file's bytes ([`TCB.md`](TCB.md)).
- **Operations other than `verify`**: key generation, signing and the serialization writers.

The theorems take the key, the message and the signature as the byte types of `formal/Statement/LeanSphincs.lean` (`Sphincs.PublicKey`, `HashSig.Message`, `Sphincs.Signature`), so the statement reads their fields with its own readers.
