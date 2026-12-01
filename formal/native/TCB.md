# What the assembly-level proofs trust

`README.md` says which program the theorems of `formal/native` are about and how it is produced. This page says what stands between those theorems and a verdict a user's program receives: what is proved, what is only checked, what is read and not proved, and what is trusted with nothing behind it. It covers the path from a language binding's call down to the instructions the CPU runs.

Three words are used in one sense each. **Proved**: a Lean theorem whose axioms are `propext`, `Classical.choice` and `Quot.sound`. **Checked**: a script or test that ran and passed, on the inputs it was given. **Trusted**: neither.

## The claim

For leanSPHINCS and for leanXMSS, on x86-64 and on AArch64: started at the entry of `sphincs_verify` (`xmss_verify`) with pointers to a public key, a message and a signature of the scheme's fixed sizes, the machine reaches the caller's return address, and the result register holds 1 exactly when the statement's verifier (`Sphincs.verifyWithKeccak`, `LeanXmss.verifyWithKeccak` in `formal/Statement`) accepts the decoded bytes, and 0 otherwise. Memory outside the function's stack frame is unchanged, the callee-saved registers are unchanged, and the run reads nothing outside the regions the theorem lists (`verify_correct`, `verify_confined`).

"The machine" is Kraken's model of the instruction set. Everything below is about the distance between that sentence and a real call.

## From a caller to the CPU

| Layer | What it is | Status | Evidence |
| --- | --- | --- | --- |
| A binding's glue | each language's wrapper down to `proved_sphincs::verify_bytes`, which calls the entry and compares the result with 1 | trusted | the bindings' tests (`bindings/rust/tests/sphincs_stress.rs` and each language's suite) |
| The specification | `verifyWithKeccak` in `formal/Statement` | read | it is what the security statement of `formal/` is about |
| The decoders | `decodePk`, `decodeMsg`, `decodeSig` (`Native/{Sphincs,Xmss}/Layout.lean`): which key, message and signature the bytes stand for | read | proved injective (`DecodeInj.lean`); checked on EthLib's vectors (`check-{sphincs,xmss}-bytes-kat`) |
| The entry and every function it reaches | rustc's instructions for the entry, `LayerSignature::read`, `wots_leaf`, `Hasher::update`, `Hasher::finalize`, `keccak_f`, `memcpy`, `memset` | proved | the end theorems, pinned by `#guard_msgs` in `NativeRustc{X64,Arm}.lean` |
| The symbolic executor | `NativeRustc{X64,Arm}/Sym` | proved | sound against Kraken's step relation |
| rustc | turns the Rust into the assembly | not trusted for correctness | the proofs are about its output, whatever it did. It decides which program that is: see "Pins" |
| Kraken's parser | assembly text to Kraken instructions, during the Lean build (`RustcIngest`) | trusted | `rustc/ingest/faithful.sh` prints the parsed program back, assembles it, and compares the object with the assembled original, function by function. A parser and printer wrong in the same way would pass |
| Kraken's semantics | what each instruction does | trusted | on x86-64, `run/diff_kraken_cpu.py` and `run/diff_callees_cpu.py` single-step the linked code on the CPU and compare every register and written byte with Kraken's step, and `run/fuzz_kraken_x64.py` does it per instruction form. On AArch64 there is no comparison with hardware: `run-elf-arm` runs Kraken on the linked code and compares only the verdict with the expected one |
| The assembler | `clang` turns the assembly into an object | trusted | the x86-64 CPU comparison runs the assembled bytes, so a wrong encoding on a path it executes would show. Nothing checks the rest |
| Symbol binding | `llvm-objcopy --keep-global-symbol=<entry>` makes every other symbol local, so the two GOT slots can only resolve to the proved `memcpy` and `memset` | trusted build step | `run/check-linked-elf.py`: the entry is not in `.dynsym`, the reached `memcpy` and `memset` are `STB_LOCAL`, and in a shared object their GOT slots are filled by `R_X86_64_RELATIVE` |
| The linker | places each function and the read-only data, fills in relocations | trusted | `run/check-linked-elf.py`: every byte of the entry and its callees that is not a relocation equals the reference object's, and every relocation resolves to the proved callee or table. It needs `-Wa,-mrelax-relocations=no`, and `--no-relax` with GNU ld, or the linker rewrites proved instructions and the check fails |
| The loader and the process | maps the segments, fills the GOT, provides the stack | trusted | `run/elf_witness.py` builds the theorem's hypotheses for a linked ELF, or for a snapshot of a live process, and has Lean's kernel check them, so they are met by real binaries. `check-linked-elf.py` requires the code segment not writable, the stack not executable, and the GOT under `PT_GNU_RELRO` |
| The CPU and the kernel | run the instructions | trusted | |
| Lean | the kernel, the elaborator, Mathlib and the other libraries of `lake-manifest.json` | trusted | `formal/tools/escape-scan.py` forbids `sorry`, `native_decide` and the other ways around the kernel |

## The hypotheses, and who has to make them true

Every hypothesis of `verify_correct` has an owner outside the proof.

| Hypothesis | Says | Owner |
| --- | --- | --- |
| `PlacedIn`, one per function | the function's instructions, exactly as proved, are in a section of the loaded program, at any address | linker |
| `GotSlotsOk` (x86-64 only) | the GOT slots of `memcpy` and `memset` hold the addresses of the proved ones, and are apart from each other and from the stack | loader, after the symbol binding above |
| `ReadOnlyBuf` on the read-only data | the Keccak round constants (and leanSPHINCS's `LAYER_HEIGHTS`) are in memory at their labels | loader |
| `StackOk` and the return address | `sphincsStackSize` (`xmssStackSize`) bytes below the stack pointer are mapped, and on x86-64 the return address is at the stack pointer | calling convention, and the caller's remaining stack |
| `ReadOnlyBuf` on each input | the buffer is in memory, does not wrap the address space, and is apart from the stack frame | caller |

The inputs may overlap one another, need no alignment, and may hold any bytes. Nothing asks them to be apart from the GOT or the read-only data.

**The stack requirement is a caller obligation that no interface states.** The sizes are `sphincsStackSize` and `xmssStackSize` in `NativeRustc{X64,Arm}/{Sphincs,Xmss}.lean`, each with a theorem giving its value. They are derived from the instructions, so a change of compiler or source can move them, and the leanSPHINCS one is several pages. A caller with less stack left (a small thread stack, a deep recursion) is outside the theorem. The `# Safety` comment of each entry in `rustc/` should name the requirement; `xmss.rs` does.

## What the machine model leaves out

These are properties of the model the theorems are stated in. None is a hypothesis, so none can be read off a theorem's statement.

- **Code is not data.** A step fetches its instruction from a fixed program (`ElfHost.exe`); data memory is a separate map. A write cannot change an instruction in the model, and no hypothesis keeps the stack or an input apart from the code. On a real machine this is the code segment being mapped without write permission, which `check-linked-elf.py` requires of the binaries it is run on.
- **One thread, never interrupted.** The `# Safety` comments ask that the inputs "remain unchanged throughout the call". The theorems have no such hypothesis because nothing else runs in the model. Another thread writing to an input during the call, or a signal handler running on the same stack, is outside them.
- **General-purpose registers and memory only.** Kraken models no vector or floating-point state. The build switches SSE, SSE2 and NEON off, and a program using them would not parse, so the proved code touches none.
- **Assembly, not bytes.** A program is a list of instructions under labels, not their encoding. Instruction sizes are a parameter of the layout (`SectionLayout.instrSize`); the proofs hold for any.
- **Traps end nothing.** The panic and allocation-error handlers are trap instructions (`rustc/runtime.rs`). The theorems show every run returns, so no trap is reached on any input.

## Pins

What decides the instructions is in `README.md` ("What is proved: one configuration"), and `rustc/SHA256SUMS` holds the hash of the result: `rustc/build.sh` fails, in CI and in the bindings' build script, when the assembly it generates is not the pinned one. What else is fixed, and what is not:

| | Fixed by | State |
| --- | --- | --- |
| rustc and its two targets | `rustc/rust-toolchain.toml` | pinned |
| Flags, crate metadata, path remapping, the entry crate | `rustc/build.sh` | pinned |
| The assembly | `rustc/SHA256SUMS` | pinned, enforced |
| Kraken | `lakefile.toml`, by commit | pinned, to a fork (`kevaundray/kraken`) carrying the instructions and GOT model rustc's output needs, until AeneasVerif/kraken#274 is merged |
| Lean and its libraries | `lean-toolchain`, `lake-manifest.json` | pinned |
| The statement | `formal/Statement`, by path | moves with the repository: a change there is a change to what is proved |
| EthLib's test vectors | `crates/{lean_xmss,lean_sphincs}/tests/*/ethlib/sync.sh` | pinned by the commit `sync.sh` was last run with |
| `clang`, `llvm-objcopy`, `llvm-ar` | the builder's `PATH`, or `CLANG`, `LLVM_OBJCOPY`, `LLVM_AR` | **not pinned** |
| The linker | each binding's build (`lld`, GNU ld, `zig cc`) | **not pinned** |
| The CI image, `gdb`, Go, Python | `ubuntu-latest` and `apt-get` | **not pinned** |

The unpinned tools all act after the assembly. `check-linked-elf.py` checks what they produce, and that is the only thing tying a linked binary to the proofs: a binary it was not run on has no such tie.

## Where each check runs

| Check | Where |
| --- | --- |
| `rustc/build.sh --check`: the assembly is the pinned one, and builds the same in two trees | CI, `native-sphincs-formalization` (`lean.yml`) |
| The proofs, and the end theorems' axioms | the same job |
| `rustc/ingest/wrappers.sh --check`, `rustc/ingest/faithful.sh` | the same job |
| The decoders on EthLib's vectors | the same job |
| `run/empirical-check.sh --callers native,go`: live snapshots, the linked-ELF witnesses, the x86-64 CPU comparisons and the instruction fuzzer | the same job, on an x86-64 runner |
| The Python and Node callers' live snapshots (`--callers python,node`) | by hand |
| `run/check-linked-elf.py` on each binding's Linux artifact | CI, `bindings-ci.yml`; release artifacts in `bindings-release.yml` |
| `rustc/build.sh` before any Linux build of the bindings | CI, the `proved-assembly` action |

## If you build something else

| You change | What happens | What you have |
| --- | --- | --- |
| The Rust of the three crates or the entry crate, in a way that moves an instruction | `build.sh` fails until the proofs and `SHA256SUMS` are updated together | nothing until then; "The assembly is generated" in `README.md` has the repair steps |
| The same, moving no instruction | nothing | the theorems as they are |
| The compiler version or a flag | as the first row | |
| The linker or its flags | `check-linked-elf.py` passes or fails on the result | the theorems, if it passes |
| The target: macOS, Windows, another architecture | the bindings build the crates with cargo and do not link the assembly (`proved_sphincs::USING_PROVED_ASM` is false) | the Rust as tested; no theorem here |
| A cargo build of the crates on Linux, as `cargo build` in this repository gives | the same: that build uses vector instructions and the crates' `std` feature | the same |
| You call the entry from your own program | nothing checks it | the theorems, if your link passes `check-linked-elf.py` and your caller meets the hypotheses above |

## Not yet

- **leanXMSS has no caller.** Its theorems are proved and its linked-ELF checks run, but no binding links `xmss_verify`: `bindings/proved_sphincs/build.rs` keeps only `sphincs_verify` global. Wiring it in needs the same symbol binding and the same check with `--scheme xmss` in the bindings' workflows.
- **`run/check.sh` and its harness** still call `xmss_verify` through the one-pointer entry it had before the byte entry.
- **The CPU comparison runs leanSPHINCS's entry.** The five functions the two schemes share are covered by it; `xmss_verify`, `LayerSignature::read` and `wots_leaf` are compared with the CPU by nothing.
- **AArch64's instruction semantics** are compared with no hardware.
- **The `# Safety` comment of `sphincs.rs`** still asks that the inputs be apart from the static data and the GOT, which the theorem no longer needs, and does not name the stack requirement.
- **Nothing guards a theorem's statement.** A change to the statement of an end theorem and a change to its proof look alike in review. A recorded hash of each statement, checked in CI, would tell them apart.
- **`formal/tools/escape-scan.py` does not list `bv_decide`.**
