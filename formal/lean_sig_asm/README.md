# lean_sig_asm

Proofs of rustc's machine code, on x86-64 and AArch64, for the six functions that the leanXMSS and leanSPHINCS verifiers share: `memcpy`, `memset`, `keccak_f`, `Hasher::update`, `Hasher::finalize` and `keccak256::hash`, and for leanXMSS's verifier `xmss_verify`. The assembly is rustc's, pinned by `rustc/SHA256SUMS` and read into Lean by `../elf`'s assembly ingestion (`RustcIngest.Core`).

## What is proved

Each function meets its contract (`Spec entry Pre Post`) wherever its code is placed in the program (`Placed`), on each architecture:

| function | x86-64 (`NativeRustcX64`) | AArch64 (`NativeRustcArm`) |
| --- | --- | --- |
| `memcpy` | `Mem.Memcpy.memcpy_spec` | `Mem.Memcpy.memcpy_spec` |
| `memset` | `Mem.Memset.memset_spec` | `Mem.Memset.memset_spec` |
| `keccak_f` | `keccakF_spec` | `keccakF_spec` |
| `Hasher::update` | `Hasher.Update.update_spec` | `Hasher.Update.update_spec` |
| `Hasher::finalize` | `Hasher.Finalize.finalize_spec` | `Hasher.Finalize.finalize_spec` |
| `keccak256::hash` | `Hasher.Hash.hash_spec` | `Hasher.Hash.hash_spec` |

`update_spec` takes the contracts of `memcpy` and `keccak_f` as hypotheses, and `finalize_spec` and `hash_spec` take those and the contract of `memset` (`finalize_spec` only on x86-64). `callees` (`Callees.lean`) closes them: from the six `Placed` facts alone, it gives `Callees`, the six contracts each at its function's entry.

- `Common.rc_data` (`Rodata.lean`): the table at `roundConstantsLabel` in the data of the shared functions' program (`Common.rodata`, ingested from rustc's assembly) is Keccak's round constants (`rcBytes`), checked by the kernel. `RcAt.of_table` derives `RcAt` from that table (`rcTable`) at its label, so a loader that places rustc's data meets it.
- `Common.<Fn>.code_noZmmsDf` (x86-64): no shared function writes the vector registers or the direction flag, which the contracts do not mention; `Eventually.lift_stripZmmsDf` (`Elf.X64.Frame`) turns this into their preservation.

The root modules `NativeRustcX64.lean` and `NativeRustcArm.lean` pin the axioms of `callees`, `Common.rc_data`, `RcAt.of_table` and the leanXMSS end theorems to Lean's standard ones.

## leanXMSS's verifier

`xmss_verify` (`rustc/xmss.rs`, all of `lean_xmss` inlined) on the 36-byte key, the 36-byte message and the 1894-byte signature returns `LeanXmss.verifyWithKeccak` of the bytes (`XmssVerifier.verify_correct`), and does so with every byte outside its stack, its inputs, the round constants, (on AArch64) the framed context `FRAME` that the digest's input copies from `.rodata`, and (on x86-64) the two GOT slots unmapped (`XmssVerifier.verify_confined`), in `NativeRustcX64/Xmss.lean` and `NativeRustcArm/Xmss.lean`. The proof is by regions of the function (`XmssVerify/{Parse,Digest,Codeword,Chains,Leaf,Fold}`), composed in `XmssVerify/End.lean`, against the byte model `NativeRustc.Xmss` (`verify_decode_bytes`) and the decoders `Native.Xmss` (`verifyWithKeccak_mk`). The AArch64 theorems assume a return address in X30 other than the entry (below).

## What a caller establishes

A call meets the callee's precondition. Every precondition reads the arguments from the registers at entry. `Mapped` says that the bytes are data memory, `NoWrap` that they do not wrap around the address space, and `Apart` that two ranges are disjoint. The stack budgets are the constants `keccakFStack`, `updateStack`, `finalizeStack` and `hashStack` of `Spec/Keccak.lean`. `RcAt` says that the 192 bytes of the round constants are at their label and apart from the stack. `HasherHolds` says that the 344 bytes at `h` are a hasher that has absorbed some input.

| contract | x86-64 (`Elf/X64/Spec/Mem.lean`, `NativeRustcX64/Spec/Keccak.lean`) | AArch64 (`Elf/Arm/Spec/Mem.lean`, `NativeRustcArm/Spec/Keccak.lean`) |
| --- | --- | --- |
| `MemcpyPre` | the return address at RSP mapped (`StackOk m 0`); `dst` and `src` `Mapped` and `NoWrap` over `n`, `Apart` from each other; `dst` `Apart` from the return address | `dst` and `src` `Mapped` and `NoWrap` over `n`, `Apart` from each other |
| `MemsetPre` | `StackOk m 0`; `dst` `Mapped` and `NoWrap` over `n`, `Apart` from the return address | `dst` `Mapped` and `NoWrap` over `n` |
| `KeccakFPre` | `StackOk m keccakFStack`; `RcAt`; the 200-byte state `Mapped`, `NoWrap`, `Apart` from the stack and from the round constants | `StackOk m keccakFStack` (SP 16-byte aligned); `RcAt`; the state as on x86-64 |
| `UpdatePre` | `StackOk m updateStack`; `RcAt`; `HasherHolds` at `h`; `h` (344 bytes) and `data` (`n` bytes) `Mapped`, `NoWrap`, `Apart` from each other and from the stack; `h` `Apart` from the round constants; `GotAt` for `memcpy`'s GOT slot, apart from the stack and `h` | as on x86-64, without `GotAt` |
| `FinalizePre` | `StackOk m finalizeStack`; `RcAt`; `HasherHolds` at `h`; `h` (344 bytes) and `out` (32 bytes) `Mapped`, `NoWrap`, `Apart` from each other and from the stack; `out` `Apart` from the round constants; `GotAt` for the GOT slots of `memcpy` and `memset`, apart from the stack, `out` and `h` | as on x86-64, without `GotAt` |
| `HashPre` | `StackOk m hashStack`; `RcAt`; `n < 136`; `data` (`n` bytes) and `out` (32 bytes) `Mapped`, `NoWrap`, `Apart` from each other and from the stack; `out` `Apart` from the round constants; `GotAt` for the GOT slots of `memcpy` and `memset`, apart from the stack and `out` | `n < 135`: the code reads the block's last byte before it writes the first padding byte at `n`; `data` and `out` `Mapped`, `NoWrap`, `Apart` from the stack; without `GotAt` |

- `memcpy`'s contract needs `dst` and `src` disjoint, so it does not cover `dst = src`.
- The AArch64 `Spec` ends when the program counter reaches the return address in X30, so it holds before the function returns when X30 points into the function's own code: at step 0 when X30 is the entry, and after a few steps when it is a later instruction. An end theorem that should mean that the function ran also assumes that the return address lies outside the placed code; `retOf m ≠ entry` excludes only step 0.

## Checks

From the repository's root:

```sh
(cd formal && ./check-all.sh elf lean_sig_asm)   # all of the below, and the kernel replay of both projects
formal/lean_sig_asm/rustc/build.sh --check       # the assembly is rustc's for this commit's Rust
formal/lean_sig_asm/rustc/ingest/wrappers.sh --check
formal/lean_sig_asm/rustc/ingest/faithful.sh     # the ingested code assembles to rustc's object code
(cd formal/elf && lake build)
(cd formal/lean_sig_asm && lake build)
formal/lean_sig_asm/run/xmss-check.sh           # not in check-all.sh: leanXMSS's known answers, linked ELFs, kernel-checked witnesses
```
