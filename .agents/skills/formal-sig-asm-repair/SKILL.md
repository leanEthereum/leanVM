---
name: formal-sig-asm-repair
description: Bring leanVM's machine-code proofs of the leanSPHINCS and leanXMSS verifiers (`formal/Proofs/elf` and `formal/Proofs/lean_sig_asm`, on their statement `formal/Bridge`) back to green after a change to `keccak256`, `lean_sphincs`, `lean_xmss`, `rustc/*.rs`, the pinned compiler, or Kraken. Use when `rustc/build.sh --check`, `wrappers.sh --check`, `faithful.sh`, `kernel-replay.sh`, `empirical-check.sh`, `lean-sig-asm-formalization`, or `check-linked-elf-{x64,arm}` fails.
---

# Repair the machine-code proofs of leanSPHINCS and leanXMSS

The theorems in `formal/Proofs/lean_sig_asm` are about the exact x86-64 and AArch64 assembly that the pinned `rustc` (`formal/Bridge/rustc/rust-toolchain.toml`) emits from `crates/keccak256`, `crates/lean_xmss`, `crates/lean_sphincs`, `rustc/signatures.rs` and `rustc/wrapper.rs`. `rustc/SHA256SUMS` pins that assembly. A change that alters a pinned file fails `rustc/build.sh --check` until the assembly, `SHA256SUMS`, the generated wrappers and the affected proofs change together. The pinned compiler, `crates/keccak256` and `rustc/mem.rs` are also inputs of the assembly of the prover's transcript, which `rustc/build-transcript.sh` builds and `formal/Proofs/lean_prover_asm` proves: a change to one of them that moves that assembly is repaired there too, by `.agents/skills/formal-prover-asm-repair/SKILL.md`, after this project builds.

Never weaken a theorem in `formal/Bridge/SphincsAsm/Statement/` or `formal/Bridge/XmssAsm/Statement/` to make a proof pass. Never bypass `SHA256SUMS`, `escape-scan.py`, `lakefile-scan.py`, `statement-scan.py --codeowners .github/CODEOWNERS formal`, or the kernel replay.

**Done means:** every command of step 5 passes, and the axiom checks print only `[propext, Classical.choice, Quot.sound]`.

## 1. Diagnose what moved

Run the reproducibility check first:

```bash
formal/Bridge/rustc/build.sh --check
```

If it passes, the assembly did not move: go to step 3 to diagnose a Lean, dependency or linked-ELF failure.

If it fails, see which functions changed:

```bash
formal/Bridge/rustc/build.sh --pin
git diff --stat formal/Bridge/rustc/asm/
```

Classify the diff before you touch a proof:

- **No proved function moved** (for example, only `sphincs_verify`, a panic location's line number, or an anonymous constant label moved): regenerate the wrappers, run `faithful.sh` and `lake build`, and commit the new assembly and `SHA256SUMS`.
- **A callee moved** (`keccak_f`, `Hasher::update`, `Hasher::finalize`, `memcpy`, `memset`): repair that callee's proof and keep its `Spec` contract, so that the callers need no change. `formal/Proofs/lean_prover_asm` places the programs of `keccak_f`, `memcpy` and `memset` and calls their contracts: after their repair here, follow `.agents/skills/formal-prover-asm-repair/SKILL.md`.
- **An entry moved** (`sphincs_verify`, `sphincs_verify_bool`, `sphincs_verify_checked`): re-index the moved stack slots, registers and block offsets in its proof, and check whether the stack bound (`sphincsStackSize`, `wrapperStackSize`) changed. The leanXMSS wrappers `xmss_verify_bool` and `xmss_verify_checked` are in their own unit, `rustc/xmss_wrapper.rs` and `asm/xmss-wrapper-*.s`, so that `wrapper-*.s`, which `bindings/proved_sphincs` assembles, does not change with them; their code modules are `formal/Bridge/NativeRustc{X64,Arm}/Wrapper/Code/Xmss{Bool,Checked}.lean`, written by hand, and their proofs `NativeRustc{X64,Arm}/Wrapper/Xmss/{Exec,Proof}.lean`. A change of `xmssStackSize` changes their `wrapperStackSize` (`16 + xmssStackSize`).
- **The ABI or the specification changed**: update the `# Safety` text in `formal/Bridge/rustc/*.rs` and `bindings/proved_sphincs/src/lib.rs`, `checkedErrorCode` in `formal/Bridge/Native/Sphincs/Layout.lean` (leanXMSS's is in `formal/Bridge/XmssAsm/Statement/Sizes.lean`), and the statement files under `formal/Bridge/SphincsAsm/Statement/` and `formal/Bridge/XmssAsm/Statement/`, which need a review by their owners in `.github/CODEOWNERS`.

`signatures.rs` compiles `sphincs_verify` and `xmss_verify` in one fat-LTO module. Do not drop `xmss_verify` from it: that changes the instructions of the shared callees (`Hasher::update`, `Hasher::finalize`).

## 2. Regenerate the wrappers and check ingestion

After `rustc/build.sh --pin`:

```bash
formal/Proofs/lean_sig_asm/ingest/wrappers.sh
formal/Proofs/lean_sig_asm/ingest/faithful.sh
```

`wrappers.sh` also writes `formal/Bridge/NativeRustc{X64,Arm}/Rodata/Names.lean`, with the `.rodata` labels and the dead-label list `deadLabels` of the linked-ELF specifications. If `faithful.sh` or `wrappers.sh` fails on a new instruction form or directive, read `formal/Bridge/RustcIngest/` and `formal/Bridge/Elf/Binary/Decode{X64,Arm}.lean`. Add decoder support and a `BinaryTest` case (`formal/Proofs/elf/Elf/{X64,Arm}/BinaryTest.lean`) before you repair proofs.

### A new function or a changed module list

A Rust change can make rustc emit a function that the ingestion has not seen, for example `#[inline(never)]` on `lean_sphincs::verify` or a callee that is no longer inlined. `rustc/build.sh --pin` then succeeds, but `wrappers.sh` stops until the new symbol has a Lean name. Add a case for its mangled name to `shortName` in `formal/Bridge/RustcIngest/Core.lean`; the owners of `/formal/Bridge/` in `.github/CODEOWNERS` review that change.

`wrappers.sh` rewrites `formal/Bridge/NativeRustc{X64,Arm}/Code/` and `Code.lean` from the generated module list: it adds the modules of new functions and deletes the stubs of functions that are gone. Reconcile its output with the project before you build:

- It writes the leanXMSS modules too (`Code/Xmss.lean`, `Code/Xmss/`, `Code/XmssAlign.lean`) with their imports in `Code.lean`. The leanXMSS proof builds on them: keep them, and `wrappers.sh --check` compares them.
- A new function's module is imported by no proof yet: import it where its caller's proof needs it, and prove its `Spec` as for a callee (step 3).
- A deleted module's importers fail to build: remove the imports and the proofs about the function that is gone.
- Run `wrappers.sh --check` until it prints `ingestion wrappers up to date`.

## 3. Repair the proofs by layer

Build in order to find the first failing module:

```bash
(cd formal/Bridge && lake build)
(cd formal/Proofs/elf && lake build)
(cd formal/Proofs/lean_sig_asm && lake build)
```

To see every failure of one run, build with `cd formal && python3 -I lake-build.py Proofs/lean_sig_asm --keep-going`. It reports the failed modules of one layer only: a module that imports a failed one is blocked, not built, so its errors appear once its imports build. Repair the reported modules and build again.

Repair order:

1. The callees: `NativeRustc{X64,Arm}/Mem/`, `NativeRustc{X64,Arm}/KeccakF/`, `NativeRustc{X64,Arm}/Hasher/`. Keep their `Spec` statements whenever possible.
2. The entry: `NativeRustc{X64,Arm}/SphincsVerify/` and `NativeRustc{X64,Arm}/Sphincs.lean`; then the wrappers, `NativeRustc{X64,Arm}/Wrapper/Proof.lean`.
3. The root modules `SphincsAsm/{X64,Arm}.lean`. Their `#guard_msgs` on `#print axioms` must still show the three axioms.
4. The non-vacuity witnesses `SphincsAsm/Witness/{X64,Arm}.lean` (library `SphincsAsmWitness`, not a default target: build it with `lake build SphincsAsmWitness`). Their layouts `lay` are those of a real linked library; after a change of the assembly, take the new layout from `check-linked-elf-x64` on a fresh x86-64 `bindings/target/release/liblean_pq_native.so` and from `check-linked-elf-arm` on a fresh AArch64 build. On an x86-64 host, `cargo build` gives an x86-64 library only; build the AArch64 one with `cargo zigbuild` (needs `zig`, `cargo install cargo-zigbuild` and `rustup target add aarch64-unknown-linux-gnu`):

```bash
(cd bindings && LEAN_PQ_LINK_RELAX=allow cargo zigbuild --release -p lean-pq-native --target aarch64-unknown-linux-gnu)
(cd formal/Proofs/lean_sig_asm && lake build check-linked-elf-x64 check-linked-elf-arm)
formal/Proofs/lean_sig_asm/.lake/build/bin/check-linked-elf-x64 bindings/target/release/liblean_pq_native.so
formal/Proofs/lean_sig_asm/.lake/build/bin/check-linked-elf-arm --allow-aarch64-adrp-relax bindings/target/aarch64-unknown-linux-gnu/release/liblean_pq_native.so
```

Zig rejects the `-Wl,--no-relax` that `bindings/native/build.rs` adds, so `LEAN_PQ_LINK_RELAX=allow` drops it, and Zig's linker may relax `adrp` pairs, which the checker accepts only with `--allow-aarch64-adrp-relax`.

## 3a. leanXMSS: one function, proved by region

`xmss_verify` is one function with all of `lean_xmss` inlined, so its proof has no entry-and-callee split of its own: every change to `crates/lean_xmss`, and any change to `crates/keccak256` that the inliner sees, moves the whole function. Expect a different frame size, different registers and different stack offsets across the function even after a Rust edit that changes no behaviour (removing `th_hasher` from `keccak256` did this), and plan the repair as a re-index of every region, not as a local fix.

First find out how much moved. Compare the function in the new and the old pinned file, ignoring the numbering of local labels:

```bash
git diff --stat formal/Bridge/rustc/asm/
git show HEAD:formal/Bridge/rustc/asm/signatures-x86_64.s | awk '/^xmss_verify:/,/\.size\txmss_verify/' | sed -E 's/\.LBB[0-9]+_/.LBB_/g' >/tmp/old.s
awk '/^xmss_verify:/,/\.size\txmss_verify/' formal/Bridge/rustc/asm/signatures-x86_64.s | sed -E 's/\.LBB[0-9]+_/.LBB_/g' >/tmp/new.s
diff /tmp/old.s /tmp/new.s | head
```

If `xmss_verify` is the same and only another function moved, the leanXMSS proof needs the regenerated wrappers and a build, nothing else. If it differs, repair in this order, one architecture at a time (`NativeRustc{X64,Arm}/XmssVerify/`):

1. `Basic.lean`, `Frame.lean`, `Blocks.lean`, `Calls.lean`, `Epilogue.lean`: the map of the function. Read the new prologue for the frame size, the saved registers and their slots, then the block list (`b0`, `b1`, ...) of `Code/Xmss/XmssVerify`, and rewrite the docstring map of `Basic.lean` before any proof: the regions below are stated against it.
2. The regions, each a directory with `Exec`, `Spec` and its loops: `Parse`, `Digest`, `Codeword`, `Chains`, `Leaf`, `Fold`. Each is independent of the others given the frame, so they can be repaired in parallel. On x86-64, `Parse`, `Digest` and `Fold` have a `State.lean` that names the stack offsets and registers the region uses, and `Parse` and `Digest` an `Env.lean` that names the memory regions; fix those first and the `Exec` and `Spec` errors that remain are the real ones.
3. `Compose.lean` and `End.lean`, which join the regions, then `NativeRustc{X64,Arm}/Xmss.lean`. If the stack bound changed, `xmssStackSize_eq` there states the new number.
4. `formal/Bridge/XmssAsm/Statement/{X64,Arm}.lean`: `xmssStackSize` is a literal in the statement, so a changed bound is a statement change that the owners in `.github/CODEOWNERS` review. `run/check-stack-budget.py` then fails until the copies it lists (`XMSS_COPIES`: the headers, `bindings/README.md`, the Rust doc comments and `TCB.md`) hold the new values. On AArch64 the statement also names the label of the framed context (`framedContextLabel`) and its size; an anonymous-constant label that moved changes it. Then `XmssAsm/{X64,Arm}.lean`, whose `#guard_msgs` on `#print axioms` must still show the three axioms.

A change of the scheme itself (a hash input, an address layout, a size) starts earlier: `formal/Spec/Schemes/LeanXmss.lean` is the specification, and `formal/Proofs/lean_sig_asm/NativeRustc/Xmss/{Spec,Codeword,Verify,Model,SigMem}.lean` is the byte model the regions are proved against: the Rust functions over bytes (`Model.lean`), each equal to the statement's (`Spec.lean`, `Codeword.lean`), the verification on raw bytes (`Verify.lean`) and the parsed signature in rustc's layout (`SigMem.lean`). Repair those and `check-xmss-bytes-kat` before the regions: a region proved against a wrong byte model is wasted.

The callee contracts are shared with leanSPHINCS. On AArch64 `keccak256::hash`'s contract holds for inputs shorter than 135 bytes (`HashPre`); a change that makes `xmss_verify` call it on a longer input needs a new proof of `hash`, not a wider hypothesis.

After the build, `formal/Proofs/lean_sig_asm/run/xmss-check.sh` links `xmss_verify` into a static ELF for each architecture, checks a generated witness of the two end theorems on its layout, and runs the compiled checker of `LinkedElfVerifyConfined` (`check-linked-elf-xmss-{x64,arm}`) on it. It needs `clang` with the two musl targets, `rust-lld` and `llvm-objcopy`; `check-all.sh lean_sig_asm` and `sig-asm-proofs.yml` run it. The generated witnesses leave out the `.p2align` directives that pad zero bytes, as the ingestion does (`rustc/asm/*.aligns`); the compiled checkers run on both architectures, on x86-64 on a shared library it links with a read-only GOT. `wrappers.sh` writes `rustc/asm/xmss-wrapper-*.aligns` with the other `.aligns` files. `lay` in `XmssAsm/Witness/{X64,Arm}.lean` is the layout of its `libxmss_wrap_all_{x86_64,aarch64}.so` that `check-linked-elf-xmss-{x64,arm} --wrappers all` finds; on x86-64 it holds the instruction sizes too, which `checkLinkedElfX64 (xmssX64ElfSpecFor .all)` returns. `xmss-check.sh` compares the two with `run/check-witness-layout-{x64,arm}.lean`, which prints the layout it finds when they differ. If a re-pin moves the code, copy that layout there and rebuild `XmssAsmWitness`.

## 4. Before you delete a declaration

A declaration that no Lean file names can still be used. `run/elf_witness.py` writes Lean that the empirical check compiles, and that Lean names lemmas of this package (for example `sphincsStackSize_eq`). A reachability analysis of the Lean sources, such as `formal/tools/Unused.lean`, does not see those uses. Before you delete a declaration, search the generators for its name:

```bash
rg -n 'NAME' formal/Proofs/lean_sig_asm/run formal/Proofs/lean_sig_asm/cli formal/Proofs/lean_sig_asm/ingest
```

## 5. Run the full gate

```bash
formal/check-all.sh elf lean_sig_asm
formal/tools/test-statement-scan.sh
bash formal/tools/test-lakefile-scan.sh
bash formal/tools/test-axiom-footprint.sh
formal/tools/test-kernel-replay.sh
bash formal/tools/test-fast-check.sh
(cd bindings && cargo build --release -p lean-pq-native)
formal/Proofs/lean_sig_asm/run/empirical-check.sh --callers native,go
```

`formal/check-all.sh elf lean_sig_asm` runs `rustc/build.sh --check`, the three scanners, the builds with the witnesses and the executables' roots, `wrappers.sh --check`, `faithful.sh`, the axiom checks, `formal/tools/fast-check.sh` (every executable runs the statement's Keccak through `formal/Proofs/fast`'s fast forms: the model's modules import `Fast.Keccak` through `Native/Keccak/Lanes.lean`, and `check-sphincs-bytes-kat` copies the statement's definitions it runs), and `formal/tools/kernel-replay.sh` on `formal/Bridge` and both projects. `empirical-check.sh` runs the checks on concrete inputs and linked binaries, among them the linked-ELF checkers, `run/assert-proved-entry.sh`, the x86-64 CPU comparisons and the AArch64 lockstep against Unicorn (`run/lockstep-arm.sh`).

`empirical-check.sh` runs on an x86-64 Linux host and needs, besides `elan` and the pinned Rust toolchain: `clang` (it builds the drivers and assembles `rustc/asm/signatures-aarch64.s`), `rust-lld` from the Rust toolchain, `llvm-objdump`, `llvm-objcopy` and `llvm-strip` (or the toolchain's copies), `gdb` with its Python support (`capture_live_snapshot.py`, `assert-proved-entry.sh`), `python3` with the package `unicorn` (`lockstep_arm.py`), and `go` for the caller `go`. The callers `python` and `node` also need `uv` with the dev environment of `bindings/python`, and `node` with the addon built under `bindings/node`.

If a run fails only because the instruction sites that it does not execute changed, read the new list before you accept it: `diff_kraken_cpu.py`, `diff_callees_cpu.py` and `lockstep-arm.sh` take `--update-sites`, and `fuzz_kraken_x64.py` takes `--update-forms`. They rewrite the lists in `run/sites/`.

A statement file or a module that the statement files import belongs in `formal/Bridge/`, whose owners `.github/CODEOWNERS` names, so that `statement-scan.py --codeowners .github/CODEOWNERS formal` passes.
