# Machine-code proofs of the leanVM verifier

`formal/Proofs/lean_vm_asm` proves verdict correctness and memory confinement for the pinned x86-64 and AArch64 assembly of `leanvm_verify(ctx)`. The pinned `rustc` emits that assembly from `Bridge/rustc_vm/vm/`, a port of `crates/verifier` that uses neither the standard library nor an allocator for verification. Under the caller and placement premises, if the entry checks pass, the assembly returns the verdict of `verifyWith` (`formal/Spec/Verifier/Lib.lean`) for the proof's bytes, bytecode and public input. At return, memory agrees with entry memory outside the working area and stack frame. The theorems assume the caller prepares the bytecode with `NativeVm.Model.prepare`.

[`TCB.md`](TCB.md) says what the theorems prove, what is checked, what is trusted, and how to check the shipped artifact.

## Statements

The statement files are in `formal/Bridge/VmAsm/Statement/`. They import no proof (`formal/tools/statement-scan.py` checks it), and they and their local import closure are `formal/Bridge/`, whose owners `.github/CODEOWNERS` names.

| File | Defines |
| --- | --- |
| `Sizes.lean` | `ctxWords`, `workWords`, `leanvmStackSizeX64` |
| `FunctionsX64.lean`, `FunctionsArm.lean` | `vmFunctions`, `AllPlaced` |
| `X64.lean`, `Arm.lean` | `VerifyCorrect`, `VerifyConfined`, `Theorems` |
| `BinaryX64.lean`, `BinaryArm.lean` | the linked-ELF specification and `LinkedElfVerifyConfined` |

Their local import closure, all in `formal/Bridge` (modules `Bridge.*`), is what a reader of the statement reads beside `formal/Spec/`: `Bridge.Elf.{X64,Arm}.{Basic,Data,Spec.*}`, `Bridge.Elf.Arm.Host`, `Bridge.Elf.ReadRegions`, `Bridge.Elf.{X64,Arm}.BinaryBridge`, `Bridge.Elf.Binary.*`, `Bridge.Elf.ElfWitness`, `Bridge.Elf.Infix`, `Bridge.NativeVm.Entry` (the caller's contract `EntryPre`) with `Bridge.NativeVm.Entry.Data`, `Bridge.NativeVm.Model.Program.Prepare` (`prepare`), `Bridge.NativeVm.Model.Field.ScaledParams`, `Bridge.NativeVm.Transcript.Layout`, `Bridge.NativeRustcVm.Mem.Basic` (the memory predicates), `Bridge.NativeRustcVm{X64,Arm}.Rodata.Names` (the `.rodata` labels), the ingested programs `Bridge.NativeRustcVm{X64,Arm}.Code.Vm.*` but `Code.Vm.Offsets`, and the ingestion `Bridge.RustcIngest.*` that elaborates them. The proofs and the executables alone read the generated `Bridge.NativeRustcVm{X64,Arm}.Code`, `Code.Vm.Offsets` and `Code.VmAlign`. The assembly in `vmFunctions`, the read-only data in `tableBytes` and the acceptance predicate `verifyWith` are part of what the theorems state.

## Review boundary

Read the statement and its imports above. Also review what binds the theorems to the statement and what connects the proved code to a running binary:

- `VmAsm/{X64,Arm}.lean` and `VmAsm/Witness/`: the end theorems, axiom checks and witnesses that the premises hold together. `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` select Lean and Kraken's instruction semantics.
- `cli/`, `ingest/`, `run/` and `gen/`: the linked-ELF checkers, ingestion checks, empirical checks and table generator. Review changes in the shared ELF decoders `formal/Bridge/Elf/Binary/Decode{X64,Arm}.lean` and in `formal/Bridge/RustcIngest/`.
- `formal/Bridge/rustc_vm/vm/src/program.rs` prepares the program outside the proved assembly; `formal/Bridge/rustc_vm/build.sh` reproduces the pins. `bindings/proved_vm/` and `bindings/proved_build/` construct the call context and build the pinned objects. `bindings/rust/src/aggregate.rs` and `crates/aggregation/src/proof.rs` route the verification call.
- `.github/workflows/{vm-asm-proofs,bindings-ci,bindings-release}.yml` and `formal/tools/{statement-scan,escape-scan,lakefile-scan}.py` run or define the gates. The release workflow selects the checker flags for the shipped binaries.

For this boundary review, the kernel checks the model and proofs in `NativeVm/`, `NativeRustcVm/`, `NativeRustcVm{X64,Arm}/` and `VmAsm/{X64,Arm}/Of.lean`.

## Theorems

| Theorem | Module | States |
| --- | --- | --- |
| `NativeRustcVm{X64,Arm}.VmVerifier.verify_correct` | `VmAsm/{X64,Arm}.lean` | `VmAsm.Statement.{X64,Arm}.VerifyCorrect` |
| `NativeRustcVm{X64,Arm}.VmVerifier.verify_confined` | `VmAsm/{X64,Arm}.lean` | `VmAsm.Statement.{X64,Arm}.VerifyConfined` |
| `VmAsm.X64.theorems_hold`, `VmAsm.Arm.theorems_hold` | `VmAsm/{X64,Arm}.lean` | `VmAsm.Statement.{X64,Arm}.Theorems`, the two above |
| `VmAsm.{X64,Arm}.verifyConfined_iff_verifyCorrect` | `VmAsm/{X64,Arm}.lean` | `VerifyConfined` and `VerifyCorrect` are equivalent |
| `VmAsm.{X64,Arm}.linkedElfVerifyConfined` | `VmAsm/{X64,Arm}.lean` | `LinkedElfVerifyConfined`, a layout instance whose proof does not check the ELF's instruction bytes |
| `VmAsm.Witness.{X64,Arm}.hypotheses_hold_together` | `VmAsm/Witness/{X64,Arm}.lean` (the [witness library](lakefile.toml)) | the hypotheses hold together on one host and one entry state, without exhibiting an accepting proof |
| `NativeVm.Equiv.verify_eq` | `NativeVm/Equiv/Verify.lean` | the model on prepared words returns `verifyWith`'s verdict |

`#guard_msgs` on `#print axioms` pins the first five rows to `propext`, `Classical.choice` and `Quot.sound`. The gate checks all seven rows.

## What is here

| Path (from the repository root when it starts with `formal/`, from `formal/Proofs/lean_vm_asm` otherwise) | Holds |
| --- | --- |
| `formal/Bridge/rustc_vm/vm/src/` | the Rust that is compiled: `leanvm_verify`, and `prepare` for callers with an allocator. `gen/Data.lean` writes `src/data.rs` from the model |
| `formal/Bridge/rustc_vm/vm/asm/`, `formal/Bridge/rustc_vm/SHA256SUMS` | the pinned assembly and its hashes (`formal/Bridge/rustc_vm/build.sh --pin` writes them, `--check` reproduces them) |
| `formal/Bridge/rustc_vm/ingest/` | the ingestion's inputs: the stable function names (`vm-names.txt`) and the x86-64 alignment list |
| `formal/Bridge/NativeVm/` | the caller's contract (`Entry.lean`, with the working area's sizes in `Entry/Data.lean`), the prepared program (`Model/Program/Prepare.lean`), the transcript's layout and the scaled field parameters the statement names |
| `formal/Bridge/NativeRustcVm/Mem/Basic.lean` | the memory predicates the statement names |
| `formal/Bridge/NativeRustcVmX64/`, `formal/Bridge/NativeRustcVmArm/` | the ingested code (`Code/`, generated) and the `.rodata` labels (`Rodata/Names.lean`) |
| `formal/Bridge/VmAsm/Statement/` | the statements |
| `ingest/` | the generated wrappers' check (`wrappers.sh`) and the comparison of the ingested programs with rustc's assembly (`faithful.sh`) |
| `NativeVm/` | the Lean model the Rust mirrors (`Model/`), its equivalence with the statement's verifier (`Equiv/`) and its lemmas |
| `NativeRustcVm/` | representation and framing lemmas both architectures share, with the sizes and offsets of the working area's structures; the proofs write them as numerals by name, `lit% busBytes` (`NativeVm/Literal.lean`) |
| `NativeRustcVmX64/`, `NativeRustcVmArm/` | the proofs, function by function |
| `VmAsm/` | the root theorems and the witnesses |
| `cli/` | the linked-ELF checkers `check-linked-elf-vm-{x64,arm}`, the printers and the wrapper generators |
| `run/` | the assembled verifier against `crates/verifier` on fixtures (`check.sh`), the live checks of a linked library (`empirical-check.sh`), the mutation test of the gates, and `timing.sh` |
| `gen/` | the generator of `vm/src/data.rs` (`Data.lean`) |

## Checks

From the repository root:

```sh
formal/check-all.sh lean_vm_asm
formal/Proofs/lean_vm_asm/run/check.sh --arch arm
(cd bindings && cargo build --release -p lean-pq-native)
formal/Proofs/lean_vm_asm/run/empirical-check.sh
```

`formal/check-all.sh lean_vm_asm` is the local gate; it replays every module through the kernel unless `CHECK_ALL_REPLAY=0`. CI (`.github/workflows/vm-asm-proofs.yml`) does not call it: it runs the gate's checks as its own steps, plus the scanners' tests and `run/empirical-check.sh`, and replays through the kernel only when its `replay` input is set, in `lean.yml`'s nightly and manual runs. After a change to the Rust, the compiler or Kraken, follow `.agents/skills/formal-vm-asm-repair`.
