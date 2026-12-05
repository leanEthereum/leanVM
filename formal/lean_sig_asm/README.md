# Machine-code proofs of the leanSPHINCS verifier

`formal/lean_sig_asm` proves that the x86-64 and AArch64 assembly that the pinned `rustc` emits for `lean_sphincs::verify` (`sphincs_verify`), and for the two bindings wrappers `sphincs_verify_bool` and `sphincs_verify_checked`, returns the verdict of `Sphincs.verifyWithKeccak` (`formal/Statement/LeanSphincs.lean`) on raw wire bytes. The proofs are over the instruction semantics of [Kraken](https://github.com/kevaundray/kraken) and the `Host` infrastructure of `formal/elf`.

[`TCB.md`](TCB.md) says what the theorems prove, what is checked, what is trusted, and which shipped artifact holds the proved bytes.

## Statements

The statement files are in `SphincsAsm/Statement/`. They import no proof (`formal/tools/statement-scan.py` checks it), and `.github/CODEOWNERS` names the owners of each file in their local import closure.

| File | Defines |
| --- | --- |
| `Decode.lean` | `pkSize`, `msgSize`, `sigSize`; `DecodePkInj`, `DecodeMsgInj`, `DecodeSigInj`, `DecodePkEncodePk`, `DecodeMsgEncodeMsg`, `DecodeSigEncodeSig`, collected in `DecodeTheorems` |
| `SufCmaBytes.lean` | `byteSufCmaScheme`, `ByteLeanSphincsStronglyUnforgeable`, and `ByteSufCmaLift`: `Sphincs.LeanSphincsStronglyUnforgeable` implies the same bound over raw wire bytes |
| `X64.lean`, `Arm.lean` | `VerifyCorrect`, `VerifyConfined`, `WrapperBoolConfined`, `WrapperBoolCorrect`, `WrapperCheckedInvalid`, `WrapperCheckedInvalidCorrect`, `WrapperCheckedValidConfined`, `WrapperCheckedValidCorrect`, `sphincsStackSize`, `wrapperStackSize`, and the record `Theorems` of all of them with `rcData`, `lhData`, `decode` and `byteSufCmaLift` |
| `BinaryX64.lean`, `BinaryArm.lean` | `WrapperMode`, `sphincs{X64,Arm}ElfSpecFor`, `WrapperTheoremsOn`, and `LinkedElfVerifyConfined mode`: the conclusions of `VerifyConfined` and of the selected wrappers' confined theorems on the `Host` built from any layout that `verify{X64,Arm}Elf` accepts |

Their local import closure includes `Elf.{X64,Arm}.{Basic,Data,Restrict,Spec.*}`, `Elf.Arm.Host`, `Elf.{X64,Arm}.BinaryBridge`, `Elf.Binary.*`, `Elf.ElfWitness`, `Native.Sphincs.Layout` (the decoders and `checkedErrorCode`), `NativeRustc{X64,Arm}.Rodata.Names` (the `.rodata` labels and `deadLabels`), and the ingested programs `NativeRustc{X64,Arm}.{Code,Wrapper.Code}.*`.

## Theorems

| Theorem | Module | States |
| --- | --- | --- |
| `SphincsAsm.X64.theorems_hold`, `SphincsAsm.Arm.theorems_hold` | `SphincsAsm/{X64,Arm}.lean` | `SphincsAsm.Statement.{X64,Arm}.Theorems` |
| `verify_confined_implies_correct`, `verify_correct_implies_confined`, `verifyConfined_iff_verifyCorrect` | `SphincsAsm/{X64,Arm}.lean` | `VerifyConfined` and `VerifyCorrect` are equivalent |
| `SphincsAsm.{X64,Arm}.linkedElfVerifyConfined` | `SphincsAsm/{X64,Arm}.lean` | `LinkedElfVerifyConfined mode` for every `mode`, a layout instance: its proof does not use the ELF bytes |
| `SphincsAsm.Witness.{X64,Arm}.hypotheses_hold_together` | `SphincsAsm/Witness/{X64,Arm}.lean` (library `SphincsAsmWitness`) | the hypotheses of the theorems hold together on the `Host` of one real linked library's layout |

`#guard_msgs` on `#print axioms` pins `theorems_hold`, `verify_confined_implies_correct`, `verifyConfined_iff_verifyCorrect`, `linkedElfVerifyConfined` and `hypotheses_hold_together` to `propext`, `Classical.choice` and `Quot.sound`.

## Trusted parts

| Part | Where | Role |
| --- | --- | --- |
| Statement files and their closure | above | say what is proved; read, not proved |
| Specification | `formal/Statement/LeanSphincs.lean`, `Native/Sphincs/Layout.lean` | `Sphincs.verifyWithKeccak`, the wire decoders, `checkedErrorCode` |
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
(cd bindings && cargo build --release -p lean-pq-native)
formal/lean_sig_asm/run/empirical-check.sh --callers native,go
```

- `formal/check-all.sh elf lean_sig_asm` runs the scanners, `rustc/build.sh --check`, the builds of `formal/elf` and `formal/lean_sig_asm` with the witnesses, `rustc/ingest/wrappers.sh --check`, `rustc/ingest/faithful.sh`, the axiom checks, and `formal/tools/kernel-replay.sh` on both projects. It needs `rustup` and `clang`.
- `formal/tools/kernel-replay.sh formal/elf formal/lean_sig_asm` runs the kernel replay alone, after a build: `leanchecker` adds every module of both projects, and of their Kraken closure, again through the kernel.
- `run/empirical-check.sh` runs the checks on concrete inputs and binaries: the known-answer vectors, live snapshots and kernel-checked witnesses, the x86-64 CPU comparisons, the AArch64 lockstep against Unicorn, the linked-ELF checkers and their tests, the gate mutation tests, and Kraken's own tests. It needs `clang`, `llvm`, `gdb`, Go, and Python's `unicorn` package; `--callers python,node` also needs the Python and Node.js bindings built.

`.github/workflows/sphincs-asm-proofs.yml` runs all three, and the scanner tests, in one job.

## What the theorems do not cover

- **Non-Linux targets**: macOS, Windows and other architectures compile the Rust crate (`proved_sphincs::USING_PROVED_ASM` is `false`).
- **Vectorized or `std` builds**: workspace Cargo builds (`target-cpu=native` in `.cargo/config.toml`) and the crates' `std` feature are not the proved assembly.
- **Other compiler versions or flags**: only the pinned configuration above is proved.
- **Linked files**: the theorems are about the programs at a layout. `check-linked-elf-{x64,arm}` checks that a linked file holds them at the layout it reports; no theorem is about the file's bytes ([`TCB.md`](TCB.md)).
- **Operations other than `verify`**: key generation, signing and the serialization writers.

The raw-byte decoders (`decodePk`, `decodeMsg`, `decodeSig` in `Native/Sphincs/Layout.lean`) are part of the statement. `Native/Sphincs/DecodeInj.lean` proves them injective on the canonical lengths (32, 32 and 7740 bytes), and `cli/CheckSphincsBytesKat.lean` checks them against the fixed-size EthLib vectors and `known_answer.hex`.
