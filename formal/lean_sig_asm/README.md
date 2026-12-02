# Assembly-level proofs of leanSPHINCS

`formal/lean_sig_asm` proves that the x86-64 and AArch64 assembly `rustc` emits for `lean_sphincs::verify` (`sphincs_verify`) returns the exact verdict of `Sphincs.verifyWithKeccak` (`formal/Statement/LeanSphincs.lean`) on raw canonical wire bytes, over [Kraken](https://github.com/kevaundray/kraken)'s instruction semantics (upstreaming as `AeneasVerif/kraken#274`) and the reusable `Host` verification infrastructure in `formal/elf`.

The statement-only boundary sits in `SphincsAsm/Statement/{Decode,X64,Arm}.lean` (enforced proof-free by `formal/tools/statement-scan.py`, with transitive statement dependencies `Elf.{X64,Arm}.{Host,Basic,Data,Restrict,Spec.*}`, `Native.Sphincs.Layout`, `NativeRustc{X64,Arm}.Rodata.Names`, and ingested `NativeRustc{X64,Arm}.Code.*` parsed by ~900 lines of trusted meta code in `formal/elf/RustcIngest/`). The root theorem witnesses `SphincsAsm.X64.theorems_hold` and `SphincsAsm.Arm.theorems_hold` prove `SphincsAsm.Statement.{X64,Arm}.Theorems` (`verifyCorrect`, `verifyConfined`, `.rodata` theorems `rcData` and `lhData`, and canonical byte-decoder injectivity `decodePkInj`, `decodeMsgInj`, `decodeSigInj`) under Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

See [`TCB.md`](TCB.md) for the full trusted computing base from a language binding's call down to the CPU. Adapted from `@dhsorens`'s configuration and TCB documentation in `#961` and `#969`.

## What is proved: one configuration

A theorem here is about the instructions of one exact build. Five things fix it, and changing any of them can change the emitted instructions:

| Input | Value | Where it is fixed |
| --- | --- | --- |
| Source | `crates/keccak256/src`, `crates/lean_xmss/src`, `crates/lean_sphincs/src` at the checked-out commit | Repository |
| Entry crate | `rustc/signatures.rs` with `sphincs.rs`, `xmss.rs`, `mem.rs`, `runtime.rs`: both signature verifiers compiled in one LTO module | `rustc/` |
| Compiler | Pinned `rustc` channel | `rustc/rust-toolchain.toml` |
| Flags | Plain `rustc`, edition 2024, `opt-level=3`, `codegen-units=1`, `lto=fat`, `panic=abort`, `-C llvm-args=-align-all-functions=4`, no debug assertions or overflow checks, target CPU `x86-64` or `generic`, SSE/SSE2 and NEON disabled, crates compiled without `std` | `rustc/build.sh` |
| Targets | `x86_64-unknown-linux-musl` and `aarch64-unknown-linux-musl`, each proved separately | `rustc/build.sh` |

The entry crate is pinned as a whole because fat LTO compiles `sphincs_verify` and `xmss_verify` in one module: dropping `xmss_verify` from `signatures.rs` changes `rustc`'s emitted instructions for shared callees (`Hasher::update` and `Hasher::finalize`), which would require re-proving those callees.

## Reproducible assembly and hash pinning

`rustc/SHA256SUMS` pins the exact SHA-256 hashes of the assembly that the Lean proofs verify. `rustc/asm/signatures-{x86_64,aarch64}.s` stay committed for frictionless offline, container, and source-distribution bindings builds, while CI and `rustc/build.sh` enforce byte-for-byte reproducibility against the checked-out Rust:

```sh
formal/lean_sig_asm/rustc/build.sh          # writes asm/*.s and fails unless hashes match SHA256SUMS
formal/lean_sig_asm/rustc/build.sh --check  # rebuilds in two fresh trees at different depths and checks SHA256SUMS and asm/*.s
formal/lean_sig_asm/rustc/build.sh --pin    # writes asm/*.s and updates SHA256SUMS after an intentional change
```

- Only `--pin` writes `SHA256SUMS`, so an accidental Rust, compiler, or flag change that alters an instruction fails CI (`build.sh --check`) until proofs and `SHA256SUMS` are updated together.
- `bindings/proved_sphincs/build.rs` supports hybrid mode: it assembles committed `asm/*.s` when present, invokes `build.sh` automatically if absent, and always verifies `SHA256SUMS` before assembling.

After an intentional change that moves an instruction: run `rustc/build.sh --pin`, run `rustc/ingest/wrappers.sh`, update any affected proofs, verify `rustc/ingest/faithful.sh` and `lake build`, and commit the updated assembly, `SHA256SUMS`, wrappers, and proofs together.

## What the theorems do not cover

- **Non-Linux targets**: macOS, Windows, and other architectures compile the ordinary Rust crate via Cargo (`proved_sphincs::USING_PROVED_ASM` is `false`).
- **Vectorized or `std` builds**: Default workspace Cargo builds (`target-cpu=native` in `.cargo/config.toml`) and the crates' `std` feature are not the proved assembly.
- **Other compiler versions or flag sets**: Only the exact pinned configuration above is proved.
- **Linking and loading**: The Lean theorems reason over Kraken `Host` assembly with per-function `Placed` hypotheses; `run/check-linked-elf.py` and `run/elf_witness.py` verify linked ELF binaries against a flat address-sorted `Host` outside Lean.
- **Operations outside `verify`**: Key generation, signing, and serialization writers are outside this proof.

The raw-byte decoders (`Native/Sphincs/Layout.lean`: `decodePk`, `decodeMsg`, `decodeSig`) are part of the statement (`SphincsAsm/Statement/Decode.lean`), proved injective on fixed canonical lengths (`32 B`, `32 B`, `7740 B`) in `Native/Sphincs/DecodeInj.lean`, and checked against all fixed-size EthLib and KAT vectors (`cli/CheckSphincsBytesKat.lean`).
