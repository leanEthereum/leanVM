---
name: formal-sig-asm-repair
description: Bring leanVM's machine-code proofs of the leanSPHINCS and leanXMSS verifiers (`formal/elf` and `formal/lean_sig_asm`) back to green after a change to `keccak256`, `lean_sphincs`, `lean_xmss`, `rustc/*.rs`, the pinned compiler, or Kraken. Use when `rustc/build.sh --check`, `wrappers.sh --check`, `faithful.sh`, `kernel-replay.sh`, `empirical-check.sh`, `lean-sig-asm-formalization`, or `check-linked-elf-{x64,arm}` fails.
---

# Repair the machine-code proofs of leanSPHINCS and leanXMSS

The theorems in `formal/lean_sig_asm` are about the exact x86-64 and AArch64 assembly that the pinned `rustc` (`formal/lean_sig_asm/rustc/rust-toolchain.toml`) emits from `crates/keccak256`, `crates/lean_xmss`, `crates/lean_sphincs`, `rustc/signatures.rs` and `rustc/wrapper.rs`. `rustc/SHA256SUMS` pins that assembly. A change that alters a pinned file fails `rustc/build.sh --check` until the assembly, `SHA256SUMS`, the generated wrappers and the affected proofs change together.

Never weaken a theorem in `SphincsAsm/Statement/` or `XmssAsm/Statement/` to make a proof pass. Never bypass `SHA256SUMS`, `escape-scan.py`, `lakefile-scan.py`, `statement-scan.py --codeowners .github/CODEOWNERS formal`, or the kernel replay.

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

- **No proved function moved** (for example, only `sphincs_verify`, a panic location's line number, or an anonymous constant label moved): regenerate the wrappers, run `faithful.sh` and `lake build`, and commit the new assembly and `SHA256SUMS`.
- **A callee moved** (`keccak_f`, `Hasher::update`, `Hasher::finalize`, `memcpy`, `memset`): repair that callee's proof and keep its `Spec` contract, so that the callers need no change.
- **An entry moved** (`sphincs_verify`, `sphincs_verify_bool`, `sphincs_verify_checked`): re-index the moved stack slots, registers and block offsets in its proof, and check whether the stack bound (`sphincsStackSize`, `wrapperStackSize`) changed. The leanXMSS wrappers `xmss_verify_bool` and `xmss_verify_checked` are in their own unit, `rustc/xmss_wrapper.rs` and `asm/xmss-wrapper-*.s`, so that `wrapper-*.s`, which `bindings/proved_sphincs` assembles, does not change with them; their code modules are `Wrapper/Code/Xmss{Bool,Checked}.lean`, written by hand, and their proofs `NativeRustc{X64,Arm}/Wrapper/Xmss/{Exec,Proof}.lean`. A change of `xmssStackSize` changes their `wrapperStackSize` (`16 + xmssStackSize`).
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

- It writes the leanXMSS modules too (`Code/Xmss.lean`, `Code/Xmss/`, `Code/XmssAlign.lean`) with their imports in `Code.lean`. The leanXMSS proof builds on them: keep them, and `wrappers.sh --check` compares them.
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

5. The witness of the AArch64 byte-machine statements, `SphincsAsm/Witness/{BytesArm,FileArm,EncArm}.lean` with the directories `BytesArm/` and `EncArmWords/` and `EncArmForms.lean` (library `SphincsAsmWitness`). It holds the bytes of one static link of `sphincs_verify`, so a change of any of the nine functions fails its build. No gate writes it again: do it by hand.

   ```bash
   cd formal/lean_sig_asm && lake build run-bytes-arm enc-dump
   # The static link, as section 4 of run/empirical-check.sh makes it; keep the file.
   clang --target=aarch64-unknown-linux-musl -c rustc/asm/signatures-aarch64.s -o /tmp/sig_arm.o
   llvm-objcopy --keep-global-symbol=sphincs_verify --set-symbol-visibility=sphincs_verify=hidden /tmp/sig_arm.o
   printf 'int sphincs_verify(void*,void*,void*); int _start(void){return sphincs_verify(0,0,0);}\n' \
     | clang --target=aarch64-unknown-linux-musl -x c -c - -o /tmp/main_arm.o
   "$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | awk '/^host:/{print $2}')/bin/rust-lld" \
     -flavor gnu --no-relax -o /tmp/arm_test /tmp/main_arm.o /tmp/sig_arm.o
   # Prints the layout: the nine code addresses, then the three tables and the six dead labels.
   .lake/build/bin/run-bytes-arm --rejects /tmp/arm_test
   python3 -I run/bytes_arm_witness.py /tmp/arm_test CODE_ADDRS RODATA_ADDRS SphincsAsm/Witness/BytesArm
   python3 -I run/enc_objdump_arm.py /tmp/arm_test CODE_ADDRS --report run/enc_objdump_arm.report.txt \
     --forms SphincsAsm/Witness/EncArmForms.lean --words SphincsAsm/Witness/EncArmWords
   ```

   `CODE_ADDRS` and `RODATA_ADDRS` are the two lists `run-bytes-arm` prints, comma-separated in decimal. The two scripts hold the number of directives and of instructions of each function (`FNS` in `bytes_arm_witness.py`, the table at the top of `enc_objdump_arm.py`): bring them in step with the new programs first. Four files are written by hand and hold values of the link: in `Witness/BytesArm.lean` the three table addresses; in `Witness/FileArm.lean` the headers `ehdr` and `phdrs`, the segments `textSeg` and `roSeg`, the size of `elfGap0` in `headers`, and the table addresses and sizes in `tables_seg`, `tables_slice` and `file_rodataOk`; `Witness/EncArm.lean` and `EncArmWords/Basic.lean` hold none. The linked bytes depend on the versions of `clang` and `rust-lld`, so another machine may give another file: the witness is of the link it was made from, whose hash is in `run/enc_objdump_arm.report.txt`.

## 3a. leanXMSS: one function, proved by region

`xmss_verify` is one function with all of `lean_xmss` inlined, so its proof has no entry-and-callee split of its own: every change to `crates/lean_xmss`, and any change to `crates/keccak256` that the inliner sees, moves the whole function. Expect a different frame size, different registers and different stack offsets across the function even after a Rust edit that changes no behaviour (removing `th_hasher` from `keccak256` did this), and plan the repair as a re-index of every region, not as a local fix.

First find out how much moved. Compare the function in the new and the old pinned file, ignoring the numbering of local labels:

```bash
git diff --stat formal/lean_sig_asm/rustc/asm/
git show HEAD:formal/lean_sig_asm/rustc/asm/signatures-x86_64.s | awk '/^xmss_verify:/,/\.size\txmss_verify/' | sed -E 's/\.LBB[0-9]+_/.LBB_/g' >/tmp/old.s
awk '/^xmss_verify:/,/\.size\txmss_verify/' formal/lean_sig_asm/rustc/asm/signatures-x86_64.s | sed -E 's/\.LBB[0-9]+_/.LBB_/g' >/tmp/new.s
diff /tmp/old.s /tmp/new.s | head
```

If `xmss_verify` is the same and only another function moved, the leanXMSS proof needs the regenerated wrappers and a build, nothing else. If it differs, repair in this order, one architecture at a time (`NativeRustc{X64,Arm}/XmssVerify/`):

1. `Basic.lean`, `Frame.lean`, `Blocks.lean`, `Calls.lean`, `Epilogue.lean`: the map of the function. Read the new prologue for the frame size, the saved registers and their slots, then the block list (`b0`, `b1`, ...) of `Code/Xmss/XmssVerify`, and rewrite the docstring map of `Basic.lean` before any proof: the regions below are stated against it.
2. The regions, each a directory with `State`, `Env`, `Exec`, `Spec` and its loops: `Parse`, `Digest`, `Codeword`, `Chains`, `Leaf`, `Fold`. Each is independent of the others given the frame, so they can be repaired in parallel. A region's `State.lean` names the stack offsets and registers it uses; fix those first and the `Exec` and `Spec` errors that remain are the real ones.
3. `Compose.lean` and `End.lean`, which join the regions, then `NativeRustc{X64,Arm}/Xmss.lean`. If the stack bound changed, `xmssStackSize_eq` there states the new number.
4. `XmssAsm/Statement/{X64,Arm}.lean`: `xmssStackSize` is a literal in the statement, so a changed bound is a statement change that the owners in `.github/CODEOWNERS` review. On AArch64 the statement also names the label of the framed context (`framedContextLabel`) and its size; an anonymous-constant label that moved changes it. Then `XmssAsm/{X64,Arm}.lean`, whose `#guard_msgs` on `#print axioms` must still show the three axioms.

A change of the scheme itself (a hash input, an address layout, a size) starts earlier: `formal/Statement/LeanXmss.lean` is the specification, `Native/Xmss/{Fields,Layout}.lean` decode the wire bytes, and `NativeRustc/Xmss/` is the byte model the regions are proved against (`Spec.lean`, `Codeword.lean`, `Verify.lean`). Repair those and `check-xmss-bytes-kat` before the regions: a region proved against a wrong byte model is wasted.

The callee contracts are shared with leanSPHINCS. On AArch64 `keccak256::hash`'s contract holds for inputs shorter than 135 bytes (`HashPre`); a change that makes `xmss_verify` call it on a longer input needs a new proof of `hash`, not a wider hypothesis.

After the build, `formal/lean_sig_asm/run/xmss-check.sh` links `xmss_verify` into a static ELF for each architecture, checks a generated witness of the two end theorems on its layout, and runs the compiled checker of `LinkedElfVerifyConfined` (`check-linked-elf-xmss-{x64,arm}`) on it. It needs `clang` with the two musl targets, `rust-lld` and `llvm-objcopy`; `check-all.sh lean_sig_asm` and `sig-asm-proofs.yml` run it. It skips an architecture's generated witness when a placed function has a `.p2align` that pads zero bytes, and says which directives; the compiled checkers run on both architectures, on x86-64 on a shared library it links with a read-only GOT. `wrappers.sh` writes `rustc/asm/xmss-wrapper-*.aligns` with the other `.aligns` files. If the layout it prints for AArch64 differs from `lay` in `XmssAsm/Witness/Arm.lean` after a re-pin, copy the new addresses there and rebuild `XmssAsmWitness`.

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

If you add a statement file or a module to the local import closure of `SphincsAsm/Statement/` or `XmssAsm/Statement/`, add its path to `.github/CODEOWNERS` so that `statement-scan.py --codeowners .github/CODEOWNERS formal` passes.
