# Assembly-level proofs of the signature verifiers

`formal/native` proves that the x86-64 and AArch64 assembly rustc emits for `lean_sphincs::verify` and `lean_xmss::verify` returns the statement's verdict (`Sphincs.verifyWithKeccak`, `LeanXmss.verifyWithKeccak`) on the bytes it is given, against [Kraken](https://github.com/AeneasVerif/kraken)'s instruction semantics. The end theorems are `NativeRustc{X64,Arm}.{SphincsVerifier,XmssVerifier}.{verify_correct,verify_confined}`.

This page says which program those theorems are about, how it is produced, and what they do not cover. `TCB.md` says what stands between them and a call from a binding: what is proved, checked, read and trusted, down to the linker and the loader.

## What is proved: one configuration

A theorem here is about the instructions of one build. Five things fix it, and a change to any of them can change the instructions:

| | value | where it is fixed |
| --- | --- | --- |
| Source | `crates/keccak256/src`, `crates/lean_xmss/src`, `crates/lean_sphincs/src` at the commit checked out | the repository |
| Entry crate | `rustc/signatures.rs` with `sphincs.rs`, `xmss.rs`, `mem.rs`, `runtime.rs`: both verifiers in one module | `rustc/` |
| Compiler | the channel in `rustc/rust-toolchain.toml` | `rustc/rust-toolchain.toml` |
| Flags | plain `rustc`, edition 2024, `opt-level=3`, one codegen unit, fat LTO, `panic=abort`, no debug assertions or overflow checks, target CPU `x86-64` or `generic`, SSE, SSE2 and NEON off, crates built without their `std` feature | `rustc/build.sh` |
| Target | `x86_64-unknown-linux-musl`, `aarch64-unknown-linux-musl`, each proved separately | `rustc/build.sh` |

The entry crate is on the list because the two verifiers are compiled as one module under fat LTO: with one of them left out, rustc emits different instructions for functions the other still uses (`Hasher::update`, `Hasher::finalize`, `wots_leaf`), so the two are proved together and cannot be split without proving those again.

## The assembly is generated, not committed

`rustc/asm/*.s` is `rustc/build.sh`'s output and is ignored by git. Write it before building the proofs:

```sh
formal/native/rustc/build.sh           # writes rustc/asm/signatures-{x86_64,aarch64}.s
formal/native/rustc/build.sh --check   # the same in two fresh trees, compared with rustc/SHA256SUMS
```

`rustc/SHA256SUMS` is committed. It is the pin: the hashes of the assembly the proofs in this commit were built against. So:

- the assembly always comes from the Rust of the commit checked out, and no stale copy can be proved or shipped;
- a change to the Rust, the compiler or the flags that changes an instruction fails `--check`, in CI and in the bindings' build script, until the proofs are brought up to date and the pin with them;
- the output does not depend on the host or on the checkout's path (`--check` builds it in two trees at different depths).

After a change that moves the assembly: run `build.sh`, then `rustc/ingest/wrappers.sh`, re-prove the functions whose blocks changed, run `rustc/ingest/faithful.sh`, and commit the new `SHA256SUMS` with the proofs.

## What the theorems do not cover

- **Other targets.** macOS, Windows and every other architecture. There the bindings run the ordinary Rust build of the crates.
- **Builds with vector instructions**, which is what cargo produces in this repository by default (`target-cpu=native` in `.cargo/config.toml`), and the crates' `std` feature, under which leanXMSS walks its chains in batches through the vector backends. None of that code is in the proved assembly.
- **Any other compiler version or flag set.**
- **The linked binary.** The proofs are about assembly: the assembler, the linker and the loader are trusted, and so are Kraken's semantics and parsers. `run/check-linked-elf.py` and `run/elf_witness.py` check a linked ELF against the model outside Lean.
- **What is not `verify`.** Key generation, signing, and the encodings' writers.

The input decoders (`Native/{Sphincs,Xmss}/Layout.lean`: `decodePk`, `decodeMsg`, `decodeSig`) are part of what the theorems say. They are proved injective on inputs of the fixed sizes, and checked on EthLib's vectors by `check-{sphincs,xmss}-bytes-kat`.
