---
name: formal-sig-asm-repair
description: Bring leanVM's assembly-level signature verifier proofs (`formal/elf` and `formal/lean_sig_asm`) back to green after a change to `keccak256`, `lean_sphincs`, `lean_xmss`, `rustc/*.rs`, the pinned compiler, or Kraken. Use when `rustc/build.sh --check`, `wrappers.sh --check`, `faithful.sh`, `lean-sphincs-asm-formalization`, or `check-linked-elf-{x64,arm}` fails.
---

# Repair the assembly-level signature proofs

The theorems in `formal/lean_sig_asm` verify the exact x86-64 and AArch64 assembly emitted by the pinned `rustc` (`formal/lean_sig_asm/rustc/rust-toolchain.toml`) for `crates/keccak256`, `crates/lean_xmss`, `crates/lean_sphincs`, `rustc/signatures.rs`, and `rustc/wrapper.rs`. Any change that moves an instruction in those crates breaks `rustc/build.sh --check` until the assembly, `SHA256SUMS`, ingested wrappers, and affected proofs are updated together.

Never weaken a theorem in `SphincsAsm/Statement/` (or `XmssAsm/Statement/`) to make a proof pass. Never bypass `SHA256SUMS`, `escape-scan.py`, or `statement-scan.py --codeowners .github/CODEOWNERS formal`.

**Done means:** `rustc/build.sh --check`, `rustc/ingest/wrappers.sh --check`, `rustc/ingest/faithful.sh`, `lake build` in `formal/elf` and `formal/lean_sig_asm`, `escape-scan.py`, `lakefile-scan.py`, `statement-scan.py --codeowners .github/CODEOWNERS formal`, `empirical-check.sh --callers native,go`, and `check-linked-elf-{x64,arm}` all pass with standard axioms only (`[propext, Classical.choice, Quot.sound]`).

## 1. Diagnose what moved

Run the reproducibility check first:

```bash
formal/lean_sig_asm/rustc/build.sh --check
```

If it passes, the assembly did not move; jump to step 3 (`lake build`) to diagnose a Lean statement, dependency, or ELF-check failure.

If `build.sh --check` fails, inspect which functions actually changed:

```bash
formal/lean_sig_asm/rustc/build.sh --pin
git diff --stat formal/lean_sig_asm/rustc/asm/
```

Classify the diff before touching any proof:

- **No verified function moved** (for example, only an unreached function or an anonymous constant label moved): regenerate wrappers if needed, run `faithful.sh` and `lake build`, and commit the refreshed assembly and `SHA256SUMS`.
- **One callee moved** (`keccak_f`, `Hasher::update`, `Hasher::finalize`, `memcpy`, `memset`, `wots_leaf`, `LayerSignature::read`): repair that callee's proof and preserve its public `Spec` contract so callers need no edits.
- **Entry or wrapper function moved** (`sphincs_verify`, `sphincs_verify_bool`, `sphincs_verify_checked`, `xmss_verify`): re-index moved stack slots, registers, or block offsets in the affected entry proof, and check whether the proved stack budget (`sphincsStackSize` / `wrapperStackSize` / `xmssStackSize`) changed.
- **ABI or specification changed**: update the `# Safety` contract in `rustc/*.rs`, the decoders in `Native/*/Layout.lean` and `DecodeInj.lean`, and the statement files under `SphincsAsm/Statement/` (which require `CODEOWNERS` review).

Note on fat LTO: `signatures.rs` compiles `sphincs_verify` and `xmss_verify` in one LTO module. Do not drop `xmss_verify` from `signatures.rs`, because doing so changes the emitted instructions of shared callees (`Hasher::update`, `Hasher::finalize`).

## 2. Regenerate wrappers and check ingestion

After `rustc/build.sh --pin`:

```bash
formal/lean_sig_asm/rustc/ingest/wrappers.sh
formal/lean_sig_asm/rustc/ingest/faithful.sh
```

If `faithful.sh` or `wrappers.sh` fails on a new instruction form or directive, inspect `formal/elf/RustcIngest/` and `formal/elf/Elf/Binary/Decode{X64,Arm}.lean`. Add decoder support and kernel `BinaryTest` regressions before repairing proofs.

## 3. Repair proofs by layer

Build incrementally to isolate the first failing module:

```bash
(cd formal/elf && lake build)
(cd formal/lean_sig_asm && lake build)
```

Repair order:

1. Shared callees first (`NativeRustc{X64,Arm}/{Memcpy,Memset,KeccakF,Update,Finalize}`). Keep their `Spec` statements intact whenever possible.
2. Entry function (`SphincsVerify` / `XmssVerify`) and bindings wrappers (`Wrapper/Proof.lean`).
3. Root witnesses (`SphincsAsm/{X64,Arm}.lean`), verifying `#guard_msgs` on `#print axioms` stays `[propext, Classical.choice, Quot.sound]`.
4. Linked-ELF specs (`SphincsAsm/Statement/Binary{X64,Arm}.lean`) if stack sizes, `.rodata` tables, or unreachable panic labels changed.

## 4. Run the full gate

```bash
formal/lean_sig_asm/rustc/build.sh --check
formal/lean_sig_asm/rustc/ingest/wrappers.sh --check
formal/lean_sig_asm/rustc/ingest/faithful.sh
formal/tools/test-statement-scan.sh
python3 -I formal/tools/escape-scan.py formal/elf formal/lean_sig_asm
python3 -I formal/tools/lakefile-scan.py formal
python3 -I formal/tools/statement-scan.py --codeowners .github/CODEOWNERS formal
(cd bindings && cargo build --release -p lean-pq-native)
formal/lean_sig_asm/run/empirical-check.sh --callers native,go
```

If any new statement file or transitive statement dependency was added, add its path to `.github/CODEOWNERS` so `statement-scan.py --codeowners .github/CODEOWNERS formal` passes.
