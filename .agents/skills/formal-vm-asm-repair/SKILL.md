---
name: formal-vm-asm-repair
description: Repair the x86-64 and AArch64 machine-code proofs of the leanVM verifier in formal/Proofs/lean_vm_asm after changes to the verifier, its pinned compiler or assembly, or Kraken. Use when lean-vm-asm-formalization, VM assembly ingestion, kernel replay, the linked-ELF checkers or the VM empirical checks fail.
---

# Repair the machine-code proofs of the leanVM verifier

`formal/Proofs/lean_vm_asm` proves the baseline assembly that the pinned rustc emits from `formal/Bridge/rustc_vm/vm/src/`, not arbitrary Rust output. `formal/Bridge/rustc_vm/SHA256SUMS` pins both files in `formal/Bridge/rustc_vm/vm/asm/`. The build's `--hw-clmul` variant is outside the proof. Paths below are relative to `formal/Proofs/lean_vm_asm` unless shown from the repository root.

**Done means:** both architectures pass `formal/check-all.sh lean_vm_asm` with the kernel enabled, their linked-ELF checkers and non-vacuity witnesses pass, and the empirical checks pass. The end theorems use only `propext`, `Classical.choice` and `Quot.sound`.

## 1. Find the first change

Run `formal/Bridge/rustc_vm/build.sh --check` from the repository root. A mismatch after an intended source or compiler change calls for `formal/Bridge/rustc_vm/build.sh --pin`. Compare the old and new assembly by function on both targets: distinguish changes to instruction selection, frame slots, and argument registers from changes to Rust semantics. When the pin already reproduces, diagnose the first failing ingestion, proof, or binary check without repinning.

For assembly changes, run `formal/Proofs/lean_vm_asm/ingest/wrappers.sh` and `formal/Proofs/lean_vm_asm/ingest/faithful.sh`. Use `formal/Bridge/rustc_vm/ingest/vm-names.txt` for stable function names. The wrapper generator owns `formal/Bridge/NativeRustcVm{X64,Arm}/Code.lean`, `Code/`, `Rodata/Names.lean` and the x86-64 alignment list in `formal/Bridge/rustc_vm/ingest/`; do not hand-edit them. A new instruction or directive that ingestion cannot read belongs in `formal/Bridge/RustcIngest/` (the generator in `formal/Proofs/elf/RustcIngest/`) and, if it affects the linked binary, in the corresponding ELF decoder and its tests.

## 2. Keep the ABI and the trusted boundary

`leanvm_verify(ctx)` reads ten 64-bit words. Words 0 and 1 are the proof address and byte count; 2 and 3 are the prepared program address and word count; 4 through 7 are the public input; 8 and 9 are the working area address and word count. The prepared program is `NativeVm.Model.prepare bytecode`, not raw bytecode or an arbitrary buffer proved valid by the entry. Track the caller's memory obligations, alignment, disjointness and non-wrapping bounds in `NativeVm.Entry.EntryPre` and the machine premises of `VmAsm.Statement.{X64,Arm}.VerifyCorrect`. The verdict includes rejection by the entry's count and pointer checks.

Keep the trusted theorem statements and their hypotheses unchanged in a repair. In particular, do not add caller obligations, weaken the verdict, enlarge the allowed read or write regions to hide an access, or drop ABI preservation. If the machine no longer meets its contract, report the discrepancy rather than changing the theorem to make the proof pass. An intentional change to what is proved is separate and follows `formal-statements`.

Treat `formal/Bridge/VmAsm/Statement/` and its import closure as the trusted boundary. They must not import proof or symbolic-execution modules; local files in the closure need `.github/CODEOWNERS` coverage. Check `formal/Bridge/VmAsm/Statement/Functions{X64,Arm}.lean` against the generated function inventories and the linked-binary specs: `AllPlaced` must cover the entry and every function it can call, including the memory helpers. Match the inventories to the actual assembly; never drop a live symbol or add a premise supplying a missing callee proof. The linked-ELF bridge must derive placement and the read-only table addresses from the accepted layout, not assume them separately.

## 3. Repair leaves before callers

Build the layers in order, `(cd formal/Bridge && lake build)`, `(cd formal/Proofs/elf && lake build)`, `(cd formal/Proofs/lean_sig_asm && lake build)`, then `cd formal && python3 -I lake-build.py Proofs/lean_vm_asm` (add `--keep-going` to see every failure of one layer). To check one module, run `lake build MODULE` in `formal/Proofs/lean_vm_asm`. Keep the kernel on. Repair in dependency order:

1. If verifier semantics moved, bring the model (`formal/Proofs/lean_vm_asm/NativeVm/Model/`, its field and program in `formal/Bridge/NativeVm/Model/`) and `NativeVm/Equiv/` back into agreement with `formal/Spec/Verifier/`. If the tables or a constant moved, write the port's `vm/src/data.rs` again from the model (`formal/Proofs/lean_vm_asm/gen/Data.lean` gives the two commands) before pinning the assembly. Preserve the exact verdict equivalence (`NativeVm.Equiv.verify_eq`), including proof consumption, the prepared-program relation and the final bytecode check.
2. Repair common representation and framing lemmas in `NativeRustcVm/`. Reconcile buffer sizes, field offsets and stack bounds with the committed code; do not make competing copies of the same layout in architecture proofs.
3. Repair leaf contracts and then the architecture proofs in `NativeRustcVm{X64,Arm}/`: memory, field and Keccak primitives; transcript, arrays and program evaluation; then layout, sumcheck, bus, tables, Keccak GKR, ring and WHIR in their import order. Read the actual call sites and regenerate symbolic block certificates before rewriting the callers. Shared memory and Keccak-f proofs live in `formal/Proofs/lean_sig_asm`; repair a shared primitive at its owner.
4. Recompose `Top/VerifyExecution/`, the outer entries and `Top/Assembly/` or `Top/Assembly.lean`. Finish at `VmAsm.{X64,Arm}.theorems_hold`, the confinement equivalence and `linkedElfVerifyConfined`; their axiom pins must still pass.
5. Refresh a stale witness from a real accepted ELF, not from invented addresses. `VmAsm.Witness.X64.Layout` comes from the linked native bindings library; `VmAsm.Witness.Arm.Layout` comes from the linked AArch64 harness. Use `check-linked-elf-vm-x64` and `check-linked-elf-vm-arm` to recover and check the new layouts, then rebuild `VmAsmWitness`. Its `hypotheses_hold_together` theorems must still witness placement and the caller hypotheses together.

## 4. Run the gate

Run from the repository root:

```sh
formal/check-all.sh lean_vm_asm
formal/Proofs/lean_vm_asm/run/check.sh --arch arm
(cd bindings && cargo build --release -p lean-pq-native)
formal/Proofs/lean_vm_asm/run/empirical-check.sh
```

The formal gate checks the pins, wrappers, faithful ingestion, trusted imports and owners, both proof trees, the linked-ELF checkers and witnesses, the axiom footprints and kernel replay. On x86-64 Linux, `run/empirical-check.sh` runs fixture and mutation comparisons against `crates/verifier`, checks the linked native bindings ELF and its live call into the proved entry, checks the stack budget and replays the captured caller state in Lean. `run/check.sh --arch arm` tests the AArch64 assembly on that host or through QEMU user mode. Run the linked-ELF checker for the architecture of any changed release ELF with its caller check enabled. None of the empirical checks replace the theorem or justify changing its hypotheses.
