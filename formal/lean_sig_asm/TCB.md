# What the leanSPHINCS assembly-level proofs trust

[`README.md`](README.md) says which build `formal/lean_sig_asm` verifies and how it is produced. This page documents the trusted computing base between those Lean theorems and a verdict returned by a language binding: what is **proved** (a Lean theorem under `[propext, Classical.choice, Quot.sound]`), what is **checked** (a script or hardware test run on concrete inputs), what is **read** (trusted specification), and what is **trusted** with no check behind it. Adapted from `@dhsorens`'s `#969`.

## The claim

On x86-64 and AArch64, started at `sphincs_verify` with pointers to canonical wire buffers (`32 B` public key, `32 B` message, `7740 B` signature), every execution under Kraken's `Host` semantics terminates at the caller's return address and returns `1` iff `Sphincs.verifyWithKeccak` (`formal/Statement/LeanSphincs.lean`) accepts the decoded bytes, and `0` otherwise. Memory outside the callee's stack frame is unchanged, callee-saved registers are preserved, and unmapping every byte outside the declared stack, input, `.rodata`, and (on x86-64) GOT regions still succeeds (`SphincsAsm.{X64,Arm}.theorems_hold`).

## From a binding call to the CPU

| Layer | Role | Status | Evidence |
| --- | --- | --- | --- |
| Binding glue | Each language wrapper down to `proved_sphincs::verify_bytes`, which calls `sphincs_verify` and checks `== 1` | trusted | `bindings/rust/tests/sphincs_stress.rs` and per-language CI test suites |
| Specification | `Sphincs.verifyWithKeccak` in `formal/Statement/LeanSphincs.lean` | read | Shared with the cryptographic security proofs in `formal/lean_sphincs` |
| Wire decoders | `decodePk`, `decodeMsg`, `decodeSig` (`Native/Sphincs/Layout.lean`) | read + proved injective | Proved injective in `Native/Sphincs/DecodeInj.lean` (`SphincsAsm.{X64,Arm}.theorems_hold.decode`); checked against 23 fixed-size EthLib and KAT vectors (`check-sphincs-bytes-kat`) |
| Statement boundary | `SphincsAsm/Statement/{Decode,X64,Arm}.lean` (with dependencies `Elf.{X64,Arm}.{Host,Basic,Data,Restrict,Spec.*}`, `Native.Sphincs.Layout`, `NativeRustc{X64,Arm}.Rodata.Names`, `NativeRustc{X64,Arm}.Code.*`) and `SphincsAsm.{X64,Arm}.theorems_hold` | read + checked + proved | `formal/tools/statement-scan.py` enforces transitive proof/`Sym`-free imports and no axioms/theorems in statements; Lean kernel checks `theorems_hold` (including `rcData` and `lhData`) |
| Proved functions | `sphincs_verify`, `Hasher::update`, `Hasher::finalize`, `keccak_f`, `memcpy`, `memset` | proved | `SphincsAsm.{X64,Arm}.theorems_hold`, `#guard_msgs` on `#print axioms`, `escape-scan.py` (forbidding `sorry`, `axiom`, `native_decide`, `bv_decide`, dynamic environment escapes) |
| Symbolic executors | `Elf.{X64,Arm}.Sym` in `formal/elf` | proved | Proved sound against Kraken's operational step relation |
| `rustc` | Compiles Rust crates to assembly | not trusted for soundness | Proofs verify `rustc`'s assembly output directly; `rustc/build.sh --check` pins exact reproducibility |
| Kraken parser | `RustcIngest` (~900 lines of Lean meta code in `formal/elf/RustcIngest/`) parses `.s` text into Kraken `Program` definitions in `NativeRustc{X64,Arm}.Code.*` | trusted | `rustc/ingest/faithful.sh` prints parsed programs back, assembles them, and compares objects function-by-function against `rustc`'s assembly |
| Kraken semantics | Operational semantics of x86-64 and AArch64 instructions | trusted | On x86-64, `diff_kraken_cpu.py` and `diff_callees_cpu.py` compare every executed hardware instruction's PC, GPRs, and defined status flags (plus entry/exit stack and read-only memory) against Kraken via `ptrace`, and `fuzz_kraken_x64.py` runs a deterministic boundary-value sweep over all non-control-flow instruction forms on physical x86-64 silicon; on AArch64, `run-elf-arm` checks verdicts without hardware stepping |
| Assembler | `clang` assembles `signatures-{x86_64,aarch64}.s` into an object file (`-Wa,-mrelax-relocations=no` on x86-64) | trusted | x86-64 hardware stepping executes the assembled bytes on exercised paths; `check-linked-elf.py` checks final linked bytes against freshly assembled reference bytes |
| Symbol binding | `llvm-objcopy` renames `sphincs_verify` to `__leanvm_proved_sphincs_verify` (hidden) and localizes internal symbols so x86-64 GOT slots resolve only to proved `memcpy`/`memset` and consumer symbols named `sphincs_verify` cannot override the proved entry | trusted build step | `check-linked-elf.py` verifies `STB_LOCAL`, `R_X86_64_RELATIVE` (or local), and full-page `PT_GNU_RELRO` on writable GOT slots |
| Linker and loader | Places `.text`, `.rodata`, and GOT slots, maps segments, applies relocations (GNU `ld.bfd` requires `-Wl,--no-relax` on x86-64 for both executables and `-shared` links to prevent `R_X86_64_GOTPCREL` relaxation) | trusted | `check-linked-elf.py` checks linked bytes, `PT_DYNAMIC` relocations, `PF_X && !PF_W`, non-exec `PT_GNU_STACK`, and page-rounded `PT_GNU_RELRO`; `elf_witness.py` kernel-checks concrete `Host` instances (address-sorted with `.word` gap fillers) instantiating `SphincsAsm.{X64,Arm}.theorems_hold` |
| CPU and OS | Executes instructions and enforces page permissions | trusted | Standard hardware and kernel assumptions |
| Lean kernel and runtime | Kernel type-checks all theorems; Lean compiler and runtime execute any standalone Lean CLI tools | trusted | `lakefile-scan.py` forbids `debug.skipKernelTC` and `lakefile.lean`; `escape-scan.py` blocks environment escapes (`run_cmd`, `addDecl`, `setBool`) |

## Hypotheses and their owners

| Hypothesis | Owner | How it is discharged |
| --- | --- | --- |
| `Placed` (6 functions) | Linker and loader | `check-linked-elf.py` verifies exact linked `.text` bytes; `elf_witness.py` builds a kernel-checked `Host` |
| `GotSlotsOk` (x86-64 only: `memcpy`, `memset`) | `llvm-objcopy` + dynamic linker | Localized symbols + `R_X86_64_RELATIVE`/local GOT slots checked by `check-linked-elf.py` and `PT_GNU_RELRO` |
| `ReadOnlyBuf` for `.rodata` (`keccakRC`, `LAYER_HEIGHTS`) | Linker and loader | Exact `.rodata` bytes checked by `check-linked-elf.py` |
| `ReadOnlyBuf` for `pk`, `msg`, `sig` | Caller (`proved_sphincs` / FFI) | Fixed-size Rust references (`&[u8; 32]`, `&[u8; 7740]`); buffers may alias each other and need no disjointness from `.rodata` or GOT |
| `StackOk` (`22,304 B` x86-64, `22,192 B` AArch64) and return address | Platform ABI and caller | Documented in `rustc/sphincs.rs` `# Safety`; normal Linux thread stacks (8 MiB default) exceed 22 KiB |

## What the machine model omits

- **Code is not data**: Instruction fetch reads from `Host.exe`, separate from `DataMem`. In real binaries, non-writable code (`PF_X && !PF_W`, checked by `check-linked-elf.py`) is the runtime counterpart.
- **Single-threaded execution without signals or interrupts**: The model assumes no concurrent mutation of inputs, stack, or GOT during the call.
- **No SIMD or floating-point state**: The proved assembly is compiled with `-sse,-sse2` / `-neon` and uses general-purpose registers only.
- **Trapping panic and allocator handlers**: `rustc/runtime.rs` emits trap instructions; termination in `verify_correct` proves no trap is reachable on any valid input.

## Pins

| Component | Fixed by | State |
| --- | --- | --- |
| `rustc` and musl targets | `rustc/rust-toolchain.toml` | pinned |
| Compiler flags, crate metadata, path remapping, entry crate | `rustc/build.sh` | pinned |
| Assembly hashes | `rustc/SHA256SUMS` | pinned and enforced by `build.sh --check` in CI |
| Kraken | `formal/elf/lakefile.toml` and `formal/lean_sig_asm/lakefile.toml` | pinned by commit (`kevaundray/kraken`, upstreaming as AeneasVerif/kraken#274) |
| Lean and libraries | `lean-toolchain`, `lake-manifest.json` | pinned |
| `formal/Statement` | Path dependency | moves with the repository |
| `clang`, `llvm-objcopy`, `llvm-ar`, linker, CI runner image | Builder environment | **not pinned** (outputs gated by `check-linked-elf.py`) |

## Remaining gaps

- **AArch64 silicon comparison**: Kraken's AArch64 semantics are validated on concrete verdicts (`run-elf-arm`), not single-stepped against physical AArch64 hardware.
- **Unpinned post-`rustc` tools**: `clang`, `llvm-objcopy`, linkers, and CI runner images are not pinned (mitigated by `check-linked-elf.py`).
- **Human review policy (`CODEOWNERS`)**: Adding `.github/CODEOWNERS` over `formal/Statement/`, `formal/lean_sig_asm/SphincsAsm/Statement/`, `formal/tools/`, `SHA256SUMS`, and `.github/workflows/lean.yml` is left as a repository-admin configuration step.
- **Python/Node live snapshots in CI**: `empirical-check.sh --callers native,go` runs in CI; `--callers python,node` runs locally on demand.
- **`leanXMSS` bindings**: Only `leanSPHINCS` is proved and linked in this stack (`xmss_verify` remains in `signatures.rs` for fat-LTO stability).
