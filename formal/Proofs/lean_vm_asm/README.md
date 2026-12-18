# Machine-code proofs of the leanVM verifier

`formal/Proofs/lean_vm_asm` proves verdict correctness and memory confinement for the pinned x86-64 and AArch64 assembly of `leanvm_verify(ctx)`. The pinned `rustc` emits that assembly from `Bridge/rustc_vm/vm/`, a port of `crates/verifier` that uses neither the standard library nor an allocator for verification. Under the caller and placement premises, if the entry checks pass, the assembly returns the verdict of `verifyWith` (`formal/Spec/Verifier/Lib.lean`) for the proof's bytes, bytecode and public input. At return, memory agrees with entry memory outside the working area and stack frame. The theorems assume the caller prepares the bytecode with `NativeVm.Model.prepare`.

[`TCB.md`](TCB.md) says what the theorems prove, what is checked, what is trusted, and how to check the shipped artifact.

## Statements

The statement files are in `formal/Bridge/VmAsm/Statement/`. They import no proof (`formal/tools/statement-scan.py` checks it), and `.github/CODEOWNERS` names the owners of each file in their local import closure.

| File | Defines |
| --- | --- |
| `Sizes.lean` | `ctxWords`, `workWords`, `leanvmStackSizeX64` |
| `FunctionsX64.lean`, `FunctionsArm.lean` | `vmFunctions`, `AllPlaced` |
| `X64.lean`, `Arm.lean` | `Pre`, `verdict`, `Returns`, `VerifyCorrect`, `VerifyConfined`, `Theorems` |
| `BinaryX64.lean`, `BinaryArm.lean` | the linked-ELF specification and `LinkedElfVerifyConfined` |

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

| Path | Holds |
| --- | --- |
| `Bridge/rustc_vm/vm/` | the Rust that is compiled: `leanvm_verify`, and `prepare` for callers with an allocator. `gen/Data.lean` writes `src/data.rs` from the model |
| `Bridge/rustc_vm/vm/asm/`, `Bridge/rustc_vm/SHA256SUMS` | the pinned assembly and its hashes (`Bridge/rustc_vm/build.sh --pin` writes them, `--check` reproduces them) |
| `Bridge/rustc_vm/ingest/` | the generated wrappers' check (`wrappers.sh`) and the comparison of the ingested programs with rustc's assembly (`faithful.sh`) |
| `NativeVm/` | the Lean model the Rust mirrors (`Model/`), the caller's contract (`Entry.lean`) and the model's equivalence with the statement's verifier (`Equiv/`) |
| `NativeRustcVm/` | representation and framing lemmas both architectures share |
| `NativeRustcVmX64/`, `NativeRustcVmArm/` | the ingested code (`Code/`, generated) and the proofs, function by function |
| `VmAsm/` | the statements, the root theorems and the witnesses |
| `cli/` | the linked-ELF checkers `check-linked-elf-vm-{x64,arm}`, the printers and the wrapper generators |
| `run/` | the assembled verifier against `crates/verifier` on fixtures (`check.sh`), the live checks of a linked library (`empirical-check.sh`), the mutation test of the gates, and `timing.sh` |

## Checks

From the repository root:

```sh
formal/check-all.sh lean_vm_asm
formal/Proofs/lean_vm_asm/run/check.sh --arch arm
(cd bindings && cargo build --release -p lean-pq-native)
formal/Proofs/lean_vm_asm/run/empirical-check.sh
```

`formal/check-all.sh lean_vm_asm` is the gate CI runs (`.github/workflows/vm-asm-proofs.yml`), with its kernel replay in nightly and manual runs only. After a change to the Rust, the compiler or Kraken, follow `.agents/skills/formal-vm-asm-repair`.
