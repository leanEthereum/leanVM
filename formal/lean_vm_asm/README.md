# Machine-code proofs of the leanVM verifier

`formal/lean_vm_asm` holds the leanVM part of [#837](https://github.com/leanEthereum/leanVM/pull/837) (at `df4acb9ce9`), without its leanXMSS and leanSPHINCS parts, which `formal/lean_sig_asm` and `formal/elf` replace. It is a Lake package (`lakefile.toml`); its code libraries `NativeRustcVm{X64,Arm}Code` build, the proofs do not yet, and no gate builds it.

## What is here

| Path | Holds | State |
| --- | --- | --- |
| `rustc/vm/` | `leanvm_verify`, a `no_std`, allocation-free verifier, and its tests against `crates/verifier` | follows `main`'s proof format and `crates/verifier`'s verdicts |
| `rustc/vm/asm/`, `rustc/SHA256SUMS` | the assembly `rustc/build.sh` writes from it for x86-64 and AArch64 | current, reproducible (`rustc/build.sh --check`) |
| `run/check.sh`, `run/harness.rs`, `run/reference/` | the assembled verifier against `crates/verifier`, on fixtures and altered copies, with guard pages | current on x86-64, AArch64 needs `qemu-aarch64-static` |
| `run/timing.sh` | times the crate as cargo compiles it, the assembly, and `crates/verifier` | current |
| `NativeVm/` | the Lean model the Rust mirrors, and `NativeVm/Equiv`, its equivalence with `Statement/Verifier` | #837's: the proof format and the program argument below are not in it |
| `NativeRustcVm/`, `NativeRustcVmX64/`, `NativeRustcVmArm/` | the proofs about #837's assembly | #837's: about assembly that `rustc/vm/asm/` no longer holds, importing `NativeRustc{X64,Arm}` modules that now live in `formal/lean_sig_asm` and `formal/elf` |
| `rustc/ingest/vm-names.txt`, `rustc/vm/gen/Data.lean` | the function names the ingestion reads, and the generator of `rustc/vm/src/data.rs` | #837's |

## What the Rust does that #837's did not

- It reads the proof as `crates/verifier` does: scalars from the front, each Merkle opening pruned and read from the back, no decoding pass and no decoded area.
- A level-0 leaf is its row behind the zero words of the lanes the commitment leaves out (`LayoutW::stack_lanes`).
- The bus's bytecode claim is checked last.
- It takes the program prepared once (`native_vm::prepare`, as `crates/verifier`'s `Bytecode::new`): the Fiat-Shamir IV and the bytecode grouped by block and value. The verifier trusts those words as it trusted the bytecode's, so an end theorem has to assume, or a separate proof has to show, that they are `prepare`'s of the bytecode.

The context is 10 words (`rustc/vm/src/lib.rs`).

## Checks

```sh
formal/lean_vm/scripts/export-verifier-fixtures-rust.sh /tmp/vmfix
(cd formal/lean_vm_asm/rustc/vm && VM_FIXTURES=/tmp/vmfix cargo test --release)
formal/lean_vm_asm/rustc/build.sh --check
CHECK_VM_FIXTURES=/tmp/vmfix formal/lean_vm_asm/run/check.sh
formal/lean_vm_asm/run/timing.sh /tmp/vmfix
```

`run/timing.sh` says how to export aggregation proofs as fixtures.
