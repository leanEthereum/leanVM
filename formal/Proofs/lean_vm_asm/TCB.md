# What the leanVM machine-code proofs trust

This page separates the Lean theorems about `leanvm_verify` from the checks and assumptions needed to apply them to a linked verifier. **Proved** means a Lean theorem, under Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. **Checked** means a program checks a concrete input or artifact. **Trusted** means the theorems do not establish that part of the argument.

## What is proved

`NativeRustcVm{X64,Arm}.VmVerifier.verify_correct` and `verify_confined` prove the statement's `VerifyCorrect` and `VerifyConfined` in [`Bridge/VmAsm/Statement/X64.lean`](../../Bridge/VmAsm/Statement/X64.lean) or [`Bridge/VmAsm/Statement/Arm.lean`](../../Bridge/VmAsm/Statement/Arm.lean), and `VmAsm.{X64,Arm}.theorems_hold` collects them into the `Theorems` record. `verifyCorrect` applies to any Kraken `Host` that places every function in the architecture's `vmFunctions` list (`AllPlaced`), and to every entry state meeting its premises. The entry starts at `leanvm_verify`. Its context address is in `rdi` on x86-64 and `X0` on AArch64. The ten context words supply the proof address and byte count, prepared program address and word count, four public input words, and working area address and word count.

- The verifier returns to the address at entry `rsp` on x86-64, with `rsp` eight bytes higher. On AArch64 it returns to the value in entry `X30`, with `SP` unchanged.
- It puts `0` in `rax` or `X0` if `CountsOk` or `AreasOk` fails. These checks require the proof byte count and prepared program word count to be below `2^32`, the working area to have at least `workWords` words, the working area and program addresses to be nonzero and eight-byte aligned, and the proof address to be nonzero unless the proof is empty. When the checks pass, the return value is `1` exactly when `verifyWith`, using `keccakF1600`, accepts the proof bytes for the original bytecode and public input, and is `0` otherwise.
- At return, data memory agrees with entry memory outside the first `workWords` (100196) words of the working area and the declared stack frame below entry `rsp` or `SP`. Mapped bytes stay mapped. The callee-saved registers are preserved; x86-64 also preserves `zmms` and `df`.

`verifyConfined` gives the same return contract when every byte outside the declared regions is initially absent from data memory. Those regions are the context, proof, prepared program, working area over its supplied count, stack and read-only tables, plus the return-address word and `memcpy` and `memset` global offset table (GOT) slots on x86-64. `VmAsm.{X64,Arm}.verifyConfined_iff_verifyCorrect` proves equivalence with `VerifyCorrect`. The non-vacuity theorems `VmAsm.Witness.{X64,Arm}.hypotheses_hold_together` exhibit a host and an entry state that satisfy the placement, caller premises and entry checks together. They do not exhibit an accepting proof.

`VmAsm.{X64,Arm}.linkedElfVerifyConfined` proves the layout instance in [`Bridge/VmAsm/Statement/BinaryX64.lean`](../../Bridge/VmAsm/Statement/BinaryX64.lean) or [`Bridge/VmAsm/Statement/BinaryArm.lean`](../../Bridge/VmAsm/Statement/BinaryArm.lean). Given an accepted ELF64 byte array and layout, the theorem constructs a Kraken `Host` from the proved programs and the layout, at unshifted ELF virtual addresses. It identifies each table's label address and gives `VerifyConfinedOn` for that host, still under the caller premises. The proof uses only structural acceptance. The checks that the file's bytes decode to these programs, and meet the read-only data, segment and x86-64 GOT requirements, are executable checks and are not used in the proof.

## From a binding call to the CPU

| Layer | Status | Boundary |
| --- | --- | --- |
| Binding, caller and aggregation | Trusted | The machine proof starts at `leanvm_verify` with a state meeting the premises of `VerifyCorrect`. It does not show that a caller reaches that entry, initializes the context correctly, or performs the other checks of `AggregateProof::verify`. |
| `leanvm_verify` and its placed callees | Proved | `VerifyCorrect` and `VerifyConfined` describe Kraken executions, not a Rust source program. |
| Verifier specification | Trusted | `verifyWith` in `formal/Spec/Verifier/Lib.lean` defines acceptance. `NativeVm.Equiv.verify_eq` connects the verifier model on prepared words to that specification. |
| Statement and proof checking | Trusted and checked | Lean's kernel checks the theorems. The statement scan checks the boundary of `Bridge/VmAsm/Statement/` and its import closure, the files a reader must read beside `formal/Spec/` ([`README.md`](README.md), "Statements"); nothing under `formal/Proofs/` is in it. The root modules and the axiom footprint check pin the axioms. |
| Symbolic execution and framing | Proved | The symbolic soundness and memory framing lemmas in `formal/Proofs/elf/Elf/{X64,Arm}/` justify proof steps against Kraken's `step1`. |
| Assembly ingestion | Checked | `formal/Bridge/RustcIngest/` and Kraken's parsers turn the pinned assembly into Lean programs. `ingest/faithful.sh` prints and assembles those programs, then compares code, relocations and referenced data with the assembled pinned input. It trusts the printer, assembler and comparison script. It does not compare the panic entries. |
| Compiler and assembler | Checked | `Bridge/rustc_vm/build.sh --check` checks that the Rust sources and pinned compiler settings reproduce the committed assembly. The machine proof does not assume that `rustc` preserves Rust semantics. |
| Linked-ELF checkers | Checked | `check-linked-elf-vm-x64` and `check-linked-elf-vm-arm` use the pure Lean parser and decoders in `formal/Bridge/Elf/Binary/`. The correctness of decoding and the transfer from file bytes to CPU execution are not proved. The items "SIMD and floating-point state" and "CPU features and `MXCSR`" of [`../lean_sig_asm/TCB.md`](../lean_sig_asm/TCB.md) say which encodings the x86-64 decoder reads and which CPU features it assumes. |
| Kraken semantics, loader, CPU and operating system | Trusted | The theorems reason about Kraken's instruction semantics and memory. The loader must put the checked code, tables and any GOT slots at the expected addresses. The linked statement does not model loading, address randomization, page permissions, faults or concurrent writes. |

### Proof escapes

The escape and Lake file scans reject known ways to bypass the kernel as written in the source or configuration. Kernel replay (`formal/tools/kernel-replay.sh`) checks compiled declarations again with `leanchecker`, including the project's Kraken import closure. It can catch a skipped kernel check that the source scans miss. The compiled ELF checkers still rely on the Lean compiler and runtime.

## Hypotheses and who meets them

| Hypothesis | Who meets it | What it requires |
| --- | --- | --- |
| `AllPlaced` | Linker and loader | Every listed function is placed in the host. The ELF bridge proves this for its constructed host from a structurally accepted layout. The executable checker compares the file's instructions with the placed programs. |
| `EntryPre` and the bytecode's length | Caller | A nonzero, eight-byte aligned context points to mapped, non-wrapping regions with the stated contents and counts. The proof ends strictly below `2^64`. The context is apart from the other regions, and the working area is apart from the proof and program. The proof and program may share read-only bytes. The bytecode length is below `2^64`, and the prepared words must be exactly `NativeVm.Model.prepare bytecode`. |
| `StackOk` and return address | Caller and platform | x86-64: 18768 bytes below entry `rsp` and the eight-byte return address at `rsp` are mapped and do not wrap. AArch64: entry `SP` is 16-byte aligned, 19344 bytes below it are mapped and do not wrap, and `X30` points outside every placed verifier function (`retOutside`). |
| Tables, region separation and x86-64 `GotAt` | Caller, linker and loader | Each declared table holds its specified bytes and lies apart from the stack. Nonempty caller regions lie apart from the stack span and tables. On x86-64 the two GOT slots hold the corresponding callee addresses and meet the `GotAt` separation conditions. |

## Assumptions outside the model

- **Preparation and bytecode validation.** The program's Fiat-Shamir initial value, bytecode count and encoded blocks are inputs. The theorem assumes the caller supplies the output of the Lean `prepare`. It does not prove that the caller's Rust preparation or cache produces those words, or that the bytecode has a valid leanISA encoding.
- **Aggregation.** This is a verifier verdict for proof bytes, one bytecode and a public input. It does not prove that a wrapper decoded the aggregate, chose the intended guest and public input, bound the claims, or checked the root's deferred bytecode claim. The machine proof does not discharge the protocol assumptions in [`formal/LIMITATIONS.md`](../LIMITATIONS.md).
- **Memory and the operating system.** The caller must supply real readable memory and writable working area and stack. Model mapping is not a hardware permission check. The model has no signals or concurrent modifications of the caller's memory.
- **Artifact and call selection.** The default checker requires a call or jump from outside the proved code to the verifier and rejects duplicate copies of the entry that it detects. This does not show that an exported binding calls that entry at run time, or that any call meets the premises of `VerifyCorrect`.

### Machine state that the postcondition does not constrain

The final stack-frame and working-area bytes may differ from their entry values. Apart from the verdict and the specified saved state, the theorems do not constrain caller-saved registers or arithmetic flags. AArch64 does not preserve `X18` by this contract, and its SIMD and floating-point state are outside the model. The memory conclusion is at return, not a claim about all intermediate states. `Eventually` puts no bound on instruction count and implies no constant-time property.

## Which shipped artifact holds the proved bytes

Check the final linked Linux ELF, not just the object or archive that enters the link. Run `check-linked-elf-vm-x64` on x86-64 or `check-linked-elf-vm-arm` on AArch64. Use the AArch64 checker without `--allow-aarch64-adrp-relax` when checking for the proved instructions. A relaxed file may pass that optional check while containing instruction pairs different from those in the theorem. A package name or a successful link is not evidence that a shipped artifact contains or calls the proved verifier.

## Where each check runs

`formal/check-all.sh lean_vm_asm` is the local gate: source and statement scans, assembly reproduction, build and witness checks, faithful ingestion, axiom checks and kernel replay, which `CHECK_ALL_REPLAY=0` leaves out. In CI, the `lean-vm-asm-formalization` job in `.github/workflows/lean.yml` calls `.github/workflows/vm-asm-proofs.yml`, which does not call `check-all.sh`: it runs the gate's checks as its own steps, plus the scanners' tests and `run/empirical-check.sh`. It runs the kernel replay only when its `replay` input is set, in `lean.yml`'s nightly and manual runs. `run/empirical-check.sh` checks fixtures and a linked x86-64 native library, observes one entry with the caller probe, and generates Lean facts about a captured live layout, memory and ABI. The live witness checks those facts, not a CPU execution trace or equality of the captured program to `prepare bytecode`.

## Pins

| Component | Fixed by |
| --- | --- |
| `rustc` and its targets and flags | `Bridge/rustc_vm/rust-toolchain.toml` and `Bridge/rustc_vm/build.sh` |
| Pinned assembly | `Bridge/rustc_vm/SHA256SUMS` for `Bridge/rustc_vm/vm/asm/vm-x86_64.s` and `Bridge/rustc_vm/vm/asm/vm-aarch64.s` |
| Kraken, Lean and Lean packages | `formal/Proofs/elf/lakefile.toml`, `lean-toolchain` and `lake-manifest.json` |
| Verifier specification | The repository's `formal/Spec/` and `formal/Bridge/` path dependencies |

## If you build something else

Changing the Rust, compiler or flags can change the pinned assembly. If the programs differ, the theorem does not apply to that output. The hardware carry-less product build is outside the proved assembly. If only the linker or its flags differ, check the final file again. A Rust fallback or a build for another target does not inherit these theorems.

## Open gaps

- No theorem connects arbitrary linked file bytes to CPU semantics or proves the loader's behavior. The linked theorem uses the unshifted layout and the modeled instructions.
- The verifier theorem does not prove the correctness of preparation, bindings or aggregation. A live snapshot is evidence about one call, not a proof of those layers.
