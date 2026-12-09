---
name: formal-sig-asm-repair
description: Bring leanVM's machine-code proofs of the leanSPHINCS verifier (`formal/elf` and `formal/lean_sig_asm`) back to green after a change to `keccak256`, `lean_sphincs`, `lean_xmss`, `rustc/*.rs`, the pinned compiler, or Kraken. Use when `rustc/build.sh --check`, `wrappers.sh --check`, `faithful.sh`, `kernel-replay.sh`, `empirical-check.sh`, `lean-sig-asm-formalization`, or `check-linked-elf-{x64,arm}` fails.
---

# Repair the machine-code proofs of leanSPHINCS

The theorems in `formal/lean_sig_asm` are about the exact x86-64 and AArch64 assembly that the pinned `rustc` (`formal/lean_sig_asm/rustc/rust-toolchain.toml`) emits from `crates/keccak256`, `crates/lean_xmss`, `crates/lean_sphincs`, `rustc/signatures.rs` and `rustc/wrapper.rs`. `rustc/SHA256SUMS` pins that assembly. A change that alters a pinned file fails `rustc/build.sh --check` until the assembly, `SHA256SUMS`, the generated wrappers and the affected proofs change together.

Status: the `SphincsAsm` proof is about the previous (128-bit) assembly and is out of the Lean build. The Linux bindings link the 144-bit assembly that `SHA256SUMS` pins, reproducible from the Rust (`rustc/build.sh --check`), whose machine-code proof is being redone. The lakefile does not build `check-linked-elf-{x64,arm}`, and no workflow runs them or `run/assert-proved-entry.sh`: `bindings-ci.yml` and `bindings-release.yml` keep `rustc/build.sh --check` and `bindings/native/scripts/check-proved-objects.sh`. Once the proof is redone, restore the checkers' targets, their steps in those two workflows and `linked-elf-checkers-aarch64.yml` (`git log -S check-linked-elf -- .github` finds the commit that removed them), and the text in `bindings/` that says the linked code is proved.

Never weaken a theorem in `SphincsAsm/Statement/` to make a proof pass. Never bypass `SHA256SUMS`, `escape-scan.py`, `lakefile-scan.py`, `statement-scan.py --codeowners .github/CODEOWNERS formal`, or the kernel replay.

**Done means:** every command of step 5 passes, and the axiom checks print only `[propext, Classical.choice, Quot.sound]`.

## 1. Diagnose what moved

Run the reproducibility check first:

```bash
formal/lean_sig_asm/rustc/build.sh --check
```

If it passes, the assembly did not move: go to step 3 to diagnose a Lean, dependency or linked-ELF failure.

If it fails, see which functions changed:

```bash
formal/lean_sig_asm/rustc/build.sh --pin
git diff --stat formal/lean_sig_asm/rustc/asm/
```

Classify the diff before you touch a proof:

- **No proved function moved** (for example, only `xmss_verify`, a panic location's line number, or an anonymous constant label moved): regenerate the wrappers, run `faithful.sh` and `lake build`, and commit the new assembly and `SHA256SUMS`.
- **A callee moved** (`keccak_f`, `Hasher::update`, `Hasher::finalize`, `memcpy`, `memset`): repair that callee's proof and keep its `Spec` contract, so that the callers need no change.
- **An entry moved** (`sphincs_verify`, `sphincs_verify_bool`, `sphincs_verify_checked`): re-index the moved stack slots, registers and block offsets in its proof, and check whether the stack bound (`sphincsStackSize`, `wrapperStackSize`) changed.
- **The ABI or the specification changed**: update the `# Safety` text in `rustc/*.rs` and `bindings/proved_sphincs/src/lib.rs`, `checkedErrorCode` in `Native/Sphincs/Layout.lean`, and the statement files under `SphincsAsm/Statement/`, which need a review by their owners in `.github/CODEOWNERS`.

`signatures.rs` compiles `sphincs_verify` and `xmss_verify` in one fat-LTO module. Do not drop `xmss_verify` from it: that changes the instructions of the shared callees (`Hasher::update`, `Hasher::finalize`).

## 2. Regenerate the wrappers and check ingestion

After `rustc/build.sh --pin`:

```bash
formal/lean_sig_asm/rustc/ingest/wrappers.sh
formal/lean_sig_asm/rustc/ingest/faithful.sh
```

`wrappers.sh` also writes `NativeRustc{X64,Arm}/Rodata/Names.lean`, with the `.rodata` labels and the dead-label list `deadLabels` of the linked-ELF specifications. If `faithful.sh` or `wrappers.sh` fails on a new instruction form or directive, read `formal/elf/RustcIngest/` and `formal/elf/Elf/Binary/Decode{X64,Arm}.lean`. Add decoder support and a `BinaryTest` case (`formal/elf/Elf/{X64,Arm}/BinaryTest.lean`) before you repair proofs.

### A new function or a changed module list

A Rust change can make rustc emit a function that the ingestion has not seen, for example `#[inline(never)]` on `lean_sphincs::verify` or a callee that is no longer inlined. `rustc/build.sh --pin` then succeeds, but `wrappers.sh` stops until the new symbol has a Lean name. Add a case for its mangled name to `shortName` in `formal/elf/RustcIngest/Core.lean`; the owners of `/formal/elf/RustcIngest/` in `.github/CODEOWNERS` review that change.

`wrappers.sh` rewrites `NativeRustc{X64,Arm}/Code/` and `Code.lean` from the generated module list: it adds the modules of new functions and deletes the stubs of functions that are gone. Reconcile its output with the project before you build:

- It also writes the XMSS modules (`Code/Xmss.lean`, `Code/Xmss/`, `Code/XmssAlign.lean`) and their imports in `Code.lean`, which this project does not build. Delete those files and those import lines; `wrappers.sh --check` ignores them while `Code/Xmss.lean` is absent.
- A new function's module is imported by no proof yet: import it where its caller's proof needs it, and prove its `Spec` as for a callee (step 3).
- A deleted module's importers fail to build: remove the imports and the proofs about the function that is gone.
- Run `wrappers.sh --check` until it prints `ingestion wrappers up to date`.

## 3. Repair the proofs by layer

Build in order to find the first failing module:

```bash
(cd formal/elf && lake build)
(cd formal/lean_sig_asm && lake build)
```

To see every failure of one run, build with `cd formal && python3 -I lake-build.py lean_sig_asm --keep-going`. It reports the failed modules of one layer only: a module that imports a failed one is blocked, not built, so its errors appear once its imports build. Repair the reported modules and build again.

Repair order:

1. The callees: `NativeRustc{X64,Arm}/Mem/`, `NativeRustc{X64,Arm}/KeccakF/`, `NativeRustc{X64,Arm}/Hasher/`. Keep their `Spec` statements whenever possible.
2. The entry: `NativeRustc{X64,Arm}/SphincsVerify/` and `NativeRustc{X64,Arm}/Sphincs.lean`; then the wrappers, `NativeRustc{X64,Arm}/Wrapper/Proof.lean`.
3. The root modules `SphincsAsm/{X64,Arm}.lean`. Their `#guard_msgs` on `#print axioms` must still show the three axioms.
4. The non-vacuity witnesses `SphincsAsm/Witness/{X64,Arm}.lean` (library `SphincsAsmWitness`, not a default target: build it with `lake build SphincsAsmWitness`). Their layouts `lay` are those of a real linked library; after a change of the assembly, take the new layout from `check-linked-elf-x64` on a fresh x86-64 `bindings/target/release/liblean_pq_native.so` and from `check-linked-elf-arm` on a fresh AArch64 build. On an x86-64 host, `cargo build` gives an x86-64 library only; build the AArch64 one with `cargo zigbuild` (needs `zig`, `cargo install cargo-zigbuild` and `rustup target add aarch64-unknown-linux-gnu`):

```bash
(cd bindings && LEAN_PQ_LINK_RELAX=allow cargo zigbuild --release -p lean-pq-native --target aarch64-unknown-linux-gnu)
(cd formal/lean_sig_asm && lake build check-linked-elf-x64 check-linked-elf-arm)
formal/lean_sig_asm/.lake/build/bin/check-linked-elf-x64 bindings/target/release/liblean_pq_native.so
formal/lean_sig_asm/.lake/build/bin/check-linked-elf-arm --allow-aarch64-adrp-relax bindings/target/aarch64-unknown-linux-gnu/release/liblean_pq_native.so
```

Zig rejects the `-Wl,--no-relax` that `bindings/native/build.rs` adds, so `LEAN_PQ_LINK_RELAX=allow` drops it, and Zig's linker may relax `adrp` pairs, which the checker accepts only with `--allow-aarch64-adrp-relax`.

## 4. Before you delete a declaration

A declaration that no Lean file names can still be used. `run/elf_witness.py` writes Lean that the empirical check compiles, and that Lean names lemmas of this package (for example `sphincsStackSize_eq`). A reachability analysis of the Lean sources, such as `formal/tools/Unused.lean`, does not see those uses. Before you delete a declaration, search the generators for its name:

```bash
rg -n 'NAME' formal/lean_sig_asm/run formal/lean_sig_asm/cli formal/lean_sig_asm/rustc/ingest
```

## 5. Run the full gate

```bash
formal/check-all.sh elf lean_sig_asm
formal/tools/test-statement-scan.sh
bash formal/tools/test-lakefile-scan.sh
bash formal/tools/test-axiom-footprint.sh
formal/tools/test-kernel-replay.sh
(cd bindings && cargo build --release -p lean-pq-native)
formal/lean_sig_asm/run/empirical-check.sh --callers native,go
```

`formal/check-all.sh elf lean_sig_asm` runs `rustc/build.sh --check`, the three scanners, the builds with the witnesses, `wrappers.sh --check`, `faithful.sh`, the axiom checks, and `formal/tools/kernel-replay.sh` on both projects. `empirical-check.sh` runs the checks on concrete inputs and linked binaries, among them the linked-ELF checkers, `run/assert-proved-entry.sh`, the x86-64 CPU comparisons and the AArch64 lockstep against Unicorn (`run/lockstep-arm.sh`).

`empirical-check.sh` runs on an x86-64 Linux host and needs, besides `elan` and the pinned Rust toolchain: `clang` (it builds the drivers and assembles `rustc/asm/signatures-aarch64.s`), `rust-lld` from the Rust toolchain, `llvm-objdump`, `llvm-objcopy` and `llvm-strip` (or the toolchain's copies), `gdb` with its Python support (`capture_live_snapshot.py`, `assert-proved-entry.sh`), `python3` with the package `unicorn` (`lockstep_arm.py`), and `go` for the caller `go`. The callers `python` and `node` also need `uv` with the dev environment of `bindings/python`, and `node` with the addon built under `bindings/node`.

If a run fails only because the instruction sites that it does not execute changed, read the new list before you accept it: `diff_kraken_cpu.py`, `diff_callees_cpu.py` and `lockstep-arm.sh` take `--update-sites`, and `fuzz_kraken_x64.py` takes `--update-forms`. They rewrite the lists in `run/sites/`.

If you add a statement file or a module to the local import closure of `SphincsAsm/Statement/`, add its path to `.github/CODEOWNERS` so that `statement-scan.py --codeowners .github/CODEOWNERS formal` passes.
