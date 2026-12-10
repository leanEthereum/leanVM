# What the leanSPHINCS machine-code proofs trust

This page lists what stands between the Lean theorems of `formal/lean_sig_asm` and a verdict that a language binding returns on Linux. Each claim has one of three labels. **Proved**: a Lean theorem whose axioms are `propext`, `Classical.choice` and `Quot.sound`. **Checked**: a script, a test or an executable check that runs on concrete inputs or artifacts, and can miss a case. **Trusted**: no proof and no check. [`README.md`](README.md) says which build is proved, lists the statement files, and says how to run the gates.

## leanXMSS: what is proved now, and what it trusts

This section is the account of the machine-code proof of the leanXMSS verifier `xmss_verify`. The sections after it describe the leanSPHINCS proof; where one of them applies to leanXMSS, this section says so.

**Proved.** `XmssAsm.X64.theorems_hold` and `XmssAsm.Arm.theorems_hold` prove the records `XmssAsm.Statement.X64.Theorems` and `XmssAsm.Statement.Arm.Theorems`, whose fields are `VerifyCorrect` and `VerifyConfined`. `VerifyCorrect` states the following for one architecture. Take any Kraken `Host` in which the seven programs `xmss_verify`, `memcpy`, `memset`, `keccak_f`, `Hasher::update`, `Hasher::finalize` and `keccak256::hash` are `Placed`. Take any entry state that meets the hypotheses: `StackOk` for a stack of `xmssStackSize` bytes (5872 on x86-64, 5776 on AArch64), `ReadOnlyBuf` for the 36-byte public key, the 36-byte message, the 1894-byte signature and the round constants (`roundConstsBytes`, the bytes rustc's assembly holds at their label), on x86-64 the return address at `rsp` and the `GotAt` slots of `memcpy` and `memset`, and on AArch64 `ReadOnlyBuf` for the 28-byte framed context (`framedContextBytes`) and a return address in `X30` other than the entry of `xmss_verify`. Then every execution from the entry of `xmss_verify` reaches a state in which:

- the program counter is the return address: on x86-64 the one at `rsp` at entry, with `rsp` 8 bytes higher; on AArch64 the value of `X30` at entry;
- `rax` (AArch64: `X0`) is `1` if `LeanXmss.verifyWithKeccak` accepts the buffers' bytes as a key, a message and a signature, and `0` otherwise;
- every byte outside the stack frame below the entry stack pointer holds its entry value;
- the callee-saved registers hold their entry values, with `zmms` and `df` on x86-64 and `SP` on AArch64.

`VerifyConfined` is the same conclusion with all memory outside the declared stack, input, `.rodata` and (x86-64) GOT regions removed. The statements are in `XmssAsm/Statement/{Sizes,X64,Arm}.lean`, modules of definitions that import no proof (`formal/tools/statement-scan.py`); `LeanXmss.verifyWithKeccak` is the trusted statement's, `formal/Statement/LeanXmss.lean`.

**Not proved for leanXMSS.** What the leanSPHINCS proof has and this one does not:

- No binding links the proved `xmss_verify`: the bindings' leanXMSS verification is the Rust crate compiled with the binding. The theorems are about code that does not ship.
- The wrappers `xmss_verify_bool` and `xmss_verify_checked` (`rustc/xmss_wrapper.rs`, a compilation unit of its own pinned as `asm/xmss-wrapper-*.s`, with the order of checks and the codes of the leanSPHINCS wrappers) are proved in a `Host` that places them, and no witness places one. `Theorems` has the six wrapper fields the leanSPHINCS record has (`wrapperBoolConfined`, `wrapperCheckedInvalid`, `wrapperCheckedValidConfined` and their `Correct` forms), proved in `NativeRustc{X64,Arm}/Wrapper/Xmss/`; `checkedErrorCode` (`XmssAsm/Statement/Sizes.lean`) is the specification of the checks. `LinkedElfVerifyConfined mode` concludes the confined theorems of the wrappers that `mode` selects (`WrapperTheoremsOn`), and the compiled checkers take `--wrappers all|bool|checked|none` (`all` without the option) and `--no-wrappers`, as the leanSPHINCS ones do. `run/xmss-check.sh` runs them on test libraries that hold the wrappers; no witness places a wrapper. On AArch64 the wrapper statements assume `RetOutside` for the wrapper's own code only; the proofs do not use the hypothesis, since the inner call needs only that its return address, an instruction of the wrapper, is not the entry of `xmss_verify`, which they prove.
- The linked-binary statement has a committed non-vacuity witness on AArch64 only. `XmssAsm.{X64,Arm}.linkedElfVerifyConfined` proves `LinkedElfVerifyConfined mode` for every wrapper mode (`XmssAsm/Statement/Binary{X64,Arm}.lean`): for any byte array and layout that `verify{X64,Arm}Elf` accepts against `xmss{X64,Arm}ElfSpecFor mode`, the `Host` that `mk{X64,Arm}Host` builds from the specification's proved programs (the seven, then the wrappers of `mode`) and the layout puts the `.rodata` labels at the layout's addresses and satisfies the conclusion of `VerifyConfined` and of the confined theorems of the wrappers of `mode`. As for leanSPHINCS, it is a layout instance of the theorems above and no theorem uses the ELF bytes. `XmssAsm.Witness.Arm.hypotheses_hold_together` (library `XmssAsmWitness`) proves that the seven `Placed` hypotheses and the hypotheses on the entry state hold together on the `Host` of the layout of the static AArch64 ELF that `run/xmss-check.sh` links, for the mode `none`. There is no `XmssAsm/Witness/X64.lean` yet. x86-64 `xmss_verify` has two `.p2align 4` directives that pad zero bytes in every linked file; the ingestion leaves them out of the proved program (`rustc/asm/signatures-x86_64.aligns`), so a real layout can place it, and the compiled checker accepts one (next item). The witnesses that `run/elf_witness.py` generates still cannot place it, and `run/xmss-check.sh` skips the generated x86-64 witness.
- The compiled checkers `check-linked-elf-xmss-{x64,arm}` (`cli/CheckLinkedElfXmss{X64,Arm}.lean`) run `checkLinkedElf{X64,Arm}` against `xmss{X64,Arm}ElfSpecFor` of the selected mode, then the duplicate-entry check and the caller check on the selected wrappers (on `xmss_verify` when none is selected), as the leanSPHINCS checkers do. They run on test files only, linked by `run/xmss-check.sh` from the pinned assembly, not on a binding (none links `xmss_verify`): on AArch64 a static ELF with a stub `_start`, on x86-64 a shared library linked with `-z relro -z now`, since the checker rejects a GOT slot in a writable segment of a file that runs without a loader. Both are accepted with `--no-wrappers`. For each architecture the script also links shared libraries that hold the two wrappers, which the checker accepts in every mode whose wrappers the library's entry calls, and a library of the bindings' reference objects of both schemes, which `check-linked-elf-{x64,arm}` and `check-linked-elf-xmss-{x64,arm}` accept with `--wrappers all`.
- No `verifyConfined_iff_verifyCorrect`: the two fields are proved separately.
- AArch64 assumes only that `X30` is not the entry of `xmss_verify`, a weaker premise than the `RetOutside` of the leanSPHINCS statement and one that leaves the same question open: the `Spec` ends when the program counter first reaches the address in `X30`, which is before the return when `X30` points into code the call runs. A caller's return address is outside the function it calls; the statement does not say so.

**Checked.** For leanXMSS these run in `sig-asm-proofs.yml` and `formal/check-all.sh elf lean_sig_asm`: `rustc/build.sh --check` (the pinned assembly is this commit's Rust under the pinned compiler); `rustc/ingest/wrappers.sh --check` and `rustc/ingest/faithful.sh`, whose `xmss` and `common` modes compare the ingested `xmss_verify`, the two leanXMSS wrappers and the shared functions with rustc's assembly; the three scanners; the axiom footprint of `XmssAsm.{X64,Arm}.theorems_hold`, `XmssAsm.{X64,Arm}.linkedElfVerifyConfined`, `XmssAsm.Witness.Arm.hypotheses_hold_together` and of `NativeRustc{X64,Arm}.XmssVerifier.{verify_correct,verify_confined}`; `check-xmss-bytes-kat`, which runs the byte model and `LeanXmss.verifyWithKeccak` on the known answer of `crates/lean_xmss/tests/lean_xmss`, its 11 reject cases and 11 more that the checker derives; `run/xmss-check.sh` (the static ELF of each architecture against the proved programs, kernel-checked witnesses of both theorems on the AArch64 layout with the known answer and the edge layouts, and `check-linked-elf-xmss-{x64,arm}` on linked files of each architecture, without and with the wrappers); and `run/test-gates-mutation-xmss.sh`, which checks that the pin rejects a flipped verdict in `xmss.rs`, that `compare.py` rejects a changed instruction, relocation or table byte of the ingested program, and that the witnesses do not prove the statement with the verdict swapped, the result in another register or a smaller stack. None of the evidence about the machine model in `run/empirical-check.sh` (CPU comparison, fuzzers, lockstep, live snapshots) runs on `xmss_verify`; the shared functions are the ones it exercised for leanSPHINCS.

**Trusted.** Kraken's instruction semantics and parsers, the assembler, and the items of "Assumptions outside the model" below, which apply to `xmss_verify` with these differences:

- *AArch64 `x18`.* `xmss_verify` writes `x18` too.
- *Page permissions and faults.* The caller provides readable buffers of 36, 36 and 1894 bytes.
- *AArch64 `keccak256::hash`.* Its contract holds for inputs shorter than 135 bytes (`HashPre`, `NativeRustcArm/Spec/Keccak.lean`): the compiled function loads the two bytes it pads before it stores either, which is wrong for a 135-byte input. `xmss_verify` calls it on shorter inputs only, and the proof of each call shows it. The x86-64 contract has no such bound.
- *AArch64 framed context.* The digest's input copies the first bytes of the framed context from `.rodata`, so the AArch64 statement has a hypothesis for it and the x86-64 one, where the constant is immediate operands, does not.
- The items on relocations, the caller check, veneers and the decoders' SIMD check describe the linked-ELF checkers, which for leanXMSS run on the test files of `run/xmss-check.sh` only. `assert-proved-entry.sh` and the binding rows of the tables below do not apply: no shipped artifact holds `xmss_verify`.

## What is proved

`SphincsAsm.X64.theorems_hold` and `SphincsAsm.Arm.theorems_hold` prove the records `SphincsAsm.Statement.X64.Theorems` and `SphincsAsm.Statement.Arm.Theorems`. Their main field, `VerifyCorrect`, states the following for one architecture. Take any Kraken `Host` in which the nine programs `sphincs_verify`, `wots_leaf`, `tree_fold`, `memcpy`, `memset`, `keccak_f`, `Hasher::update`, `Hasher::finalize` and `keccak256::hash` are `Placed`. Take any entry state that meets the hypotheses: `StackOk` for the stack, `ReadOnlyBuf` for the 36-byte public key, the 36-byte message, the 9930-byte signature and the program's read-only data (the bytes rustc's assembly holds at their labels: `roundConstsBytes`, `oneByteBytes` and, on AArch64, `frameBytes`), on x86-64 the return address at `rsp` and the `GotAt` slots of `memcpy` and `memset`, and on AArch64 a return address in `X30` outside the placed code of the nine programs (`RetOutside`). Then every execution from the entry of `sphincs_verify` under Kraken's `step1` reaches a state in which:

- the program counter is the return address: on x86-64 the one at `rsp` at entry, with `rsp` 8 bytes higher; on AArch64 the value of `X30` at entry;
- `rax` (AArch64: `X0`) is `1` if `Sphincs.verifyWithKeccak` accepts the buffers' bytes as a key, a message and a signature, and `0` otherwise;
- every byte outside the stack frame below the entry stack pointer holds its entry value;
- the callee-saved registers hold their entry values, with `zmms` and `df` on x86-64 and `SP` on AArch64.

The other fields of `Theorems`:

- `verifyConfined`: the same conclusion with all memory outside the declared stack, input, `.rodata` and (x86-64) GOT regions removed. `SphincsAsm.{X64,Arm}.verifyConfined_iff_verifyCorrect` proves that it is equivalent to `VerifyCorrect`.
- `wrapperBoolConfined`, `wrapperBoolCorrect`, `wrapperCheckedInvalid`, `wrapperCheckedInvalidCorrect`, `wrapperCheckedValidConfined`, `wrapperCheckedValidCorrect`: the same kind of statement for the bindings wrappers `sphincs_verify_bool` and `sphincs_verify_checked`, whose stack is `wrapperStackSize`. On arguments that `checkedErrorCode` rejects, `sphincs_verify_checked` returns that error code and changes no memory.

`SphincsAsm.{X64,Arm}.linkedElfVerifyConfined` proves `LinkedElfVerifyConfined mode` for each `WrapperMode` (`SphincsAsm/Statement/Binary{X64,Arm}.lean`). It is a layout instance of the theorems above. For any byte array and layout that `verify{X64,Arm}Elf` accepts, the `Host` that `mk{X64,Arm}Host` builds from the proved programs and the layout satisfies the conclusions of `VerifyConfined` and of the confined theorems of the wrappers that `mode` selects. Its proof uses only the structural part of acceptance (`verify{X64,Arm}Elf_layout`): the `Host` holds the proved programs at the addresses of the layout whatever the bytes hold. No theorem uses the ELF bytes. The byte checks of `verify{X64,Arm}ElfBytes` are executable checks. The `Host` runs at the ELF's virtual addresses (`loadBias = 0`); a loaded `ET_DYN` file runs shifted by the loader's load bias.

`SphincsAsm.Witness.{X64,Arm}.hypotheses_hold_together` (library `SphincsAsmWitness`) proves that the hypotheses of these theorems hold together on the `Host` built from the layout of one real linked library, so the theorems are not vacuous there.

## From a binding call to the CPU

| Layer | Status | Evidence |
| --- | --- | --- |
| Language bindings (Python, Node.js, Java, .NET, Go, Zig, Nim) and `lean-pq` | trusted, checked by tests | Each binding's test suite. `run/assert-proved-entry.sh` checks that one run of a binary enters a proved wrapper, on the binaries that the workflows run (below). |
| `proved_sphincs::{verify_bytes,verify_raw}` and `lpq_sphincs_verify` | trusted | Rust code that calls the wrappers. The `# Safety` text of `verify_raw` and `bindings/native/include/lean_pq_native.h` state the caller's premises. |
| `sphincs_verify_bool`, `sphincs_verify_checked` | proved | The wrapper fields of `Theorems`. |
| `sphincs_verify` and its eight callees | proved | `VerifyCorrect` and `VerifyConfined`. `#guard_msgs` on `#print axioms` in `SphincsAsm/{X64,Arm}.lean`, and the axiom footprint step of `.github/workflows/sig-asm-proofs.yml`, pin the three axioms. |
| Specification | trusted | `Sphincs.verifyWithKeccak` (`formal/Statement/LeanSphincs.lean`) and `checkedErrorCode` (`Native/Sphincs/Layout.lean`). `Native/Keccak/Kat.lean` proves Keccak-256 known answers (`decide +kernel`). `check-sphincs-bytes-kat` checks `crates/lean_sphincs`'s `known_answer.hex` and `known_answer_rejects.hex` vectors against the compiled Lean specification. |
| Statement files | trusted, checked | `SphincsAsm/Statement/` and its local import closure, read by the owners in `.github/CODEOWNERS`. `formal/tools/statement-scan.py --codeowners .github/CODEOWNERS formal` checks that the closure imports no proof and that `CODEOWNERS` covers it. |
| Symbolic executor and framing | proved | `exec_sound` in `Elf.{X64,Arm}.Sym.Sound` proves each symbolic rule sound against `step1`. `Elf.MemMono` and `Elf.{X64,Arm}.Frame` prove the framing lemmas. |
| Assembly ingestion | trusted, checked | `formal/elf/RustcIngest/` (Lean meta code) and Kraken's parsers (`Kraken.X64.Parser`, `Kraken.AArch64.Parser`, which run through `implemented_by` an `unsafe` function) turn the `.s` text into the programs `NativeRustc{X64,Arm}.{Code,Wrapper.Code}.*`. `rustc/ingest/faithful.sh` prints each program back with Kraken's printers, assembles both texts with `clang` and compares the objects function by function (`rustc/ingest/compare.py`). It trusts the printers, the assembler and `compare.py`, and does not compare the panic entries. |
| Kraken semantics | trusted, checked | x86-64: `run/diff_kraken_cpu.py` and `run/diff_callees_cpu.py` compare Kraken with the CPU under `ptrace`, instruction by instruction (PC, the 16 general registers, the status flags that Kraken defines); `run/fuzz_kraken_x64.py` runs single instructions on the CPU. AArch64: `run/lockstep-arm.sh` compares Kraken with the Unicorn emulator, instruction by instruction (PC, `X0` to `X30`, `SP`, `NZCV`); no check runs the AArch64 code on AArch64 hardware. Each run fails unless the sites or forms that it does not execute are exactly its list in `run/sites/`. `run/kraken-tests.sh` builds Kraken's own tests at the pinned commit. |
| `rustc` | not trusted for the result | The theorems are about `rustc`'s output. `rustc/build.sh --check` checks that the checked-out Rust reproduces the pinned assembly. |
| Assembler, `llvm-objcopy`, linker | trusted, checked | `check-linked-elf-{x64,arm}` (next row) checks the linked file. |
| Linked-ELF checkers | checked | `cli/CheckLinkedElf{X64,Arm}.lean`: compiled Lean that decodes the linked file and compares it with the proved programs (`verify{X64,Arm}ElfBytes`), then runs a duplicate-entry check and a caller check (below). No theorem is about this code. |
| Dynamic loader | trusted, checked | The theorems hold at `loadBias = 0`. `run/elf_witness.py` builds a `Host` from a live process's load bias and GOT values and has the kernel check the fields `verifyCorrect` and `verifyConfined` of `theorems_hold` on it, for the callers that `run/empirical-check.sh` runs. |
| CPU and operating system | trusted | Page permissions, faults, signals and preemption are outside the model (below). |
| Lean kernel, compiler and runtime | trusted, checked | The kernel checks the theorems. `formal/tools/kernel-replay.sh` replays every module of `formal/elf` and `formal/lean_sig_asm`, and the modules of their import closure in Kraken, through `leanchecker`, in `check-all.sh` and in `lean.yml`'s nightly and manual runs, not on a pull request. Those runs replay `formal/Statement` in its own job. Nothing replays Mathlib or the other dependencies. The checkers and `check-sphincs-bytes-kat` are compiled Lean, so the Lean compiler is trusted for them. |

### Proof escapes

`formal/tools/escape-scan.py` rejects the text of the known escapes (`sorry`, `native_decide`, `debug.skipKernelTC`, `elabCommand`, `evalExpr` and the others that its header lists), and `formal/tools/lakefile-scan.py` rejects kernel-skipping options in the lakefiles of the projects and of the fetched packages. A text scan cannot rule out a kernel skip that a program builds at elaboration time from pieces. The kernel replay (`kernel-replay.sh`) is the check that does: it adds each declaration again through the kernel. CI runs it nightly, so a pull request can merge with such a skip that the next nightly run rejects.

## Hypotheses and who meets them

| Hypothesis | Who meets it | How |
| --- | --- | --- |
| `Placed` (9 programs, plus the wrappers) | linker and loader | checked: `check-linked-elf-{x64,arm}` matches the decoded bytes at the layout's addresses. proved: `verify{X64,Arm}Elf_layout` gives `Placed` on the `Host` built from an accepted layout, without the bytes. |
| `GotAt` (x86-64: `memcpy`, `memset`, and `sphincs_verify` for the wrappers) | `llvm-objcopy`, linker, loader | checked: `verifyX64ElfBytes` requires each slot to hold the exact code address, through an `R_X86_64_RELATIVE` relocation or, in an `ET_EXEC` without one, in the file, and rejects the relaxed `GOTPCRELX` forms. A slot in a writable segment must lie inside `PT_GNU_RELRO` and, unless the file sets `BIND_NOW`, outside the words that glibc's lazy binding writes with no relocation record (`File.lazyBindWords`: `GOT[1]` and `GOT[2]` past `DT_PLTGOT`, and the `DT_TLSDESC_GOT` word), and is rejected in a file that may run without a dynamic loader (`File.runsWithoutLoader`: no `PT_INTERP`, and `ET_EXEC`, an entry point on an executable page or `DF_1_PIE`, so a static `ET_EXEC`, a static PIE, or a shared library linked with an entry point, whatever its `DF_1_PIE`). In an `ET_EXEC` without `PT_INTERP`, which nothing relocates, a relocation on a slot is rejected. Its startup code alone applies `PT_GNU_RELRO`: musl's `crt1.o` and `rcrt1.o` do not, glibc's does (`_dl_non_dynamic_init`), and the checker cannot tell the libc from the file. trusted: a file without `PT_INTERP` whose entry point lies on no executable page runs only under a dynamic loader, since a kernel that starts it faults at its first instruction. |
| `ReadOnlyBuf` for the round constants, the one-byte constant and, on AArch64, the 42-byte frame | linker and loader | checked: the checkers require the program's own bytes in a segment with `PF_R` and without `PF_W`. proved: `LinkedElfVerifyConfined` puts the labels (`roundConstantsLabel`, `oneByteLabel`, on AArch64 `frameLabel`) at the layout's addresses; `Common.rc_data` is a proof step, which says the table is Keccak's round constants. |
| `ReadOnlyBuf` for `pk`, `msg`, `sig` | caller | trusted: each buffer holds its bytes, does not change during the call, does not wrap around the address space, and lies apart from the stack region. The buffers may alias each other. |
| `StackOk` and the return address | caller and platform | trusted: `sphincsStackSize` (x86-64 `30160`, AArch64 `30016`) or `wrapperStackSize` (16 more) mapped bytes below the entry stack pointer; on x86-64 also the 8 bytes of the return address at `rsp`; on AArch64 a return address in `X30` at no directive of the proved functions that the call runs (`RetOutside`), which an address in the caller's own code meets. |

## Assumptions outside the model

The theorems say nothing about these. Each is trusted unless it says otherwise.

- **Signals and the x86-64 red zone.** Kraken has no signals or interrupts: nothing may write the frame, the inputs or the GOT during the call. On x86-64 the leaf `keccak_f` stores below its stack pointer, down to `-128(%rsp)`, inside the 128-byte System V red zone. A signal delivered on the same stack must leave the red zone alone, as the System V ABI requires.
- **AArch64 frame accesses below `x29`.** The AArch64 code has no access at a negative offset from `sp` without writeback, but it accesses memory at negative offsets from `x29`. The proof shows that these accesses stay in the declared stack region, not that they lie above the current `SP`, where a signal frame can be written.
- **AArch64 `x18`.** `sphincs_verify` writes `x18`, which `Saved` does not cover. A caller that keeps state in `x18`, such as one built with ShadowCallStack, breaks.
- **Page permissions and faults.** Kraken's memory has no permissions: its access checks `require_read_access` and `require_write_access` continue without a condition (`Kraken/X64/OmniSemantics.lean`, `Kraken/AArch64/OmniSemantics.lean` in the pinned Kraken). The theorems assume only that the bytes are data memory (`BytesAt`, `Mapped`), not that a load or store of them succeeds on hardware. The caller must therefore provide readable buffers of the full fixed lengths (public key 36 bytes, message 36 bytes, signature 9930 bytes; `sphincs_verify_checked` accepts only these lengths and non-null pointers) and a readable and writable stack below the entry stack pointer of the proved budget: on x86-64 `sphincsStackSize` = 30160 bytes for `sphincs_verify` and `wrapperStackSize` = 30176 bytes for the wrappers, each plus the 8-byte return address at `rsp`; on AArch64 30016 bytes and 30032 bytes. On arguments that `checkedErrorCode` rejects, `sphincs_verify_checked` needs no buffer, and on x86-64 only the return address on the stack. The checkers check the permissions of the segments that hold the code, the tables and the GOT; nothing checks the caller's buffers or stack.
- **Memory in the final state only.** The conclusion compares memory at entry and at return. It does not exclude a write to an input buffer that the code undoes before it returns.
- **AArch64 return.** The AArch64 `Spec` ends when the program counter reaches the return address in X30, which a run meets before the function returns when X30 points into the code it runs. The AArch64 end theorems assume `RetOutside`: X30 is at no directive of the proved functions that the call runs, wherever the program holds them. The program counter is at a directive of these functions until they return, so the conclusion then describes a state after the return. A return address in the caller's own code meets the premise.
- **One hash for one file.** `rustc/SHA256SUMS` pins `rustc/asm/signatures-{x86_64,aarch64}.s`, one fat-LTO module that also holds `xmss_verify`. Panic locations hold source line numbers, so an edit to `crates/lean_xmss`, `crates/lean_sphincs` or `crates/keccak256` that moves a line can change the pinned file, and fail `build.sh --check`, without changing a proved instruction.
- **The caller check and `assert-proved-entry.sh` are checks, not proofs.** The caller check accepts a binary that holds a call or jump to each selected wrapper from outside the proved code, directly or through a GOT slot that is read-only at run time. It does not show that the call runs, or that an exported entry reaches it. `assert-proved-entry.sh` shows that one run of one command entered a wrapper.
- **Relocations.** The checkers accept only the dynamic relocation types whose write width they know (`relaWidth`: 8 bytes, 16 for `TLSDESC`, the symbol's size for `COPY`), and no relocation may write a byte of the proved code or tables, or of a GOT slot but its own `RELATIVE` one. A static `ET_EXEC` has no `PT_DYNAMIC`: its startup code applies the `IRELATIVE` records that link-time symbols delimit. The checkers reject one whose section headers list an allocated, non-empty `SHT_RELA` section, and one without section headers that has a writable `PT_LOAD`; they trust that the section headers of the rest are complete.
- **Dead labels.** The checkers accept any address for the labels in `NativeRustc{X64,Arm}.deadLabels`, the panic entries and the data that only panic paths use. `Rodata/Names.lean` generates them with `oneByteLabel` and `frameLabel`.
- **AArch64 BTI and veneers.** The proved code has no `bti c` landing pads. A static link with more than 128 MiB of `.text` can insert branch veneers, which change a branch target; the checker compares each branch target in the proved code with the address of its label.
- **SIMD and floating-point state.** The theorems cover the general registers, the flags, `zmms` and `df` (x86-64), and `SP` (AArch64). The linked-ELF decoders reject SIMD, floating-point, x87, VEX and EVEX encodings in the proved code of a checked binary: a check, not a theorem, that the code does not touch the rest of that state.

### Machine state that the postcondition does not constrain

Kraken's machine state (`MachineData` in `Kraken/X64/Semantics.lean` and `Kraken/AArch64/Semantics.lean`) holds, on x86-64, the 16 general registers `regs`, the vector registers `zmms`, the status flags `status` (`cf`, `pf`, `af`, `zf`, `sf`, `of`), the direction flag `df` and the data memory `dmem`; on AArch64, `regs` (`X0` to `X30` and `SP`), `status` (`NZCV`) and `dmem`. With the program counter, `pc`, they form `MachineState`. The final state of `VerifyCorrect` (`SphincsAsm/Statement/{X64,Arm}.lean`) is constrained to:

- `pc`: the return address (x86-64: the 8 bytes at `rsp` at entry; AArch64: `X30` at entry).
- `rsp` (x86-64): its entry value plus 8. `SP` (AArch64): its entry value (`Saved`).
- `rax` (x86-64), `X0` (AArch64): the verdict, `1` or `0`; for `sphincs_verify_checked`, `0` for a valid signature, `1` for an invalid one, or the code of `checkedErrorCode`.
- Callee-saved registers (`Saved`, `calleeSaved` in `formal/elf/Elf/{X64,Arm}/Basic.lean`): `rbx`, `rbp`, `r12` to `r15` on x86-64; `X19` to `X29` on AArch64. Each holds its entry value.
- `zmms` and `df` (x86-64): their entry values.
- `dmem`: every byte outside the frame `stackSize` bytes below the entry stack pointer holds its entry value (`SameOutside`), and every byte that was data memory at entry still is (`Kept`). On x86-64 the return-address slot at `rsp` lies outside the frame, so it holds its entry value. On rejected arguments, `sphincs_verify_checked` leaves all of memory as it was.

Not constrained:

- Caller-saved registers: `rcx`, `rdx`, `rsi`, `rdi`, `r8` to `r11` on x86-64; `X1` to `X17` and `X30` on AArch64. A caller must not expect them kept, as the ABI already says.
- `X18` on AArch64: also not kept. A caller that keeps state in it, such as ShadowCallStack, loses that state.
- The arithmetic flags: `status` on both architectures. A caller must not read a flag across the call, as the ABI already says.
- The frame bytes below the entry stack pointer: their final values are arbitrary. A caller must treat that stack region as overwritten.
- State that the model does not hold at all: on x86-64 the x87 and `MXCSR` state, the other `RFLAGS` bits and the segment registers; on AArch64 the SIMD and floating-point registers `V0` to `V31`, `FPCR`, `FPSR` and the rest of `PSTATE`. The theorems say nothing about them; the decoders' rejection of SIMD and floating-point encodings in the linked code is a check, not a theorem.
- Intermediate states: the conclusion is about the final state only. A write to an input buffer that the code undoes before it returns, or a value left briefly in memory, is not excluded; a concurrent reader can see it.
- Time: `Eventually` says that every execution reaches the final state, with no bound on the number of steps. The theorems say nothing about running time or its dependence on the inputs.

## Which shipped artifact holds the proved bytes

A strict check runs `check-linked-elf-{x64,arm}` without `--allow-aarch64-adrp-relax`. "Holds" means that the strict checker accepts the artifact: the linked bytes are the proved instructions. `bindings-ci.yml` runs on pull requests and `bindings-release.yml` on a release tag or a manual dispatch.

| Artifact | Final link | x86-64 | AArch64 |
| --- | --- | --- | --- |
| `liblean_pq_native.so` (cargo) | host linker, `-Wl,--no-relax` (`bindings/native/build.rs`) | holds; strict check and a run in `bindings-ci.yml` | ships inside the Java and .NET packages (below) |
| Python manylinux and musllinux wheels | `gcc` in the build container, `-Wl,--no-relax` (`bindings/python/build.rs`) | holds; strict check and a run in both workflows | holds; strict check and run in `bindings-release.yml` |
| Python sdist | the user's toolchain, `-Wl,--no-relax` | holds when the linker accepts the flag | holds when the linker accepts the flag |
| Node.js gnu addons | `gcc`, `-Wl,--no-relax` (`bindings/node/build.rs`) | holds; strict check and a run in both workflows | holds; strict check and a run in `bindings-release.yml` |
| Node.js musl addons | x86-64: Zig (`LEAN_PQ_LINK_RELAX=allow`); AArch64: musl `gcc` in Alpine, `-Wl,--no-relax` | holds; strict check and a run in `bindings-release.yml` | strict check and a run in `bindings-release.yml` |
| Java and .NET `liblean_pq_native.so` (release) | `cargo-zigbuild` | holds; strict check in `bindings-release.yml` | **gap**: Zig's linker can relax the `adrp` and `add` pairs; `bindings-release.yml` checks it with `--allow-aarch64-adrp-relax`, so the theorems do not cover an accepted relaxed file |
| Go program | the user's `go` command, cgo, the system C linker | holds with `CGO_LDFLAGS=-Wl,--no-relax` or `-ldflags='-linkmode=external -extldflags=-Wl,--no-relax'`; **gap**: a plain `go build` with GNU `ld` does not hold | holds when GNU `ld` links it; **gap**: `CC="zig cc"` relaxes |
| Zig program | Zig | holds with `lld` in a release mode; a Debug build links with Zig's own linker, whose GOT has no `PT_GNU_RELRO`, and the checker rejects it | holds with `use_lld = false`; **gap**: `lld` relaxes, and Zig rejects `-Wl,--no-relax` |
| Nim program | the host C compiler, `-Wl,--no-relax` (`bindings/nim/lean_pq/abi.nim`) | holds; strict check and a run in both workflows | holds; strict check and a run in both workflows |
| C program with `liblean_pq_native.a` | the user's linker | holds with `-Wl,--no-relax` | holds with `-Wl,--no-relax` |
| Rust crate that depends on `lean-pq` | the user's linker | **gap**: a dependency cannot set a link flag for the crate that uses it; not checked | **gap**: same |
| macOS and Windows builds | any | no proved code: the Rust verifier runs | no proved code |

The Go, Zig and Nim rows are the test binaries and consumers that `bindings-ci.yml` and `bindings-release.yml` build and check strictly (Zig and Go with the configuration that the row names); a user's own program holds the proved bytes only if its link keeps them. `bindings-ci.yml` checks the Python, Node.js, Java and .NET libraries on x86-64 only.

## Where each check runs

`.github/workflows/sig-asm-proofs.yml` is one job that `lean.yml` calls (job `lean-sig-asm-formalization`, on every push to `main` and on each pull request that changes a file the job reads, as `.github/scripts/affected.py` selects it) and that `bindings-release.yml` calls (job `elf-verifier`) before any release artifact is built. It runs, in order:

1. `rustc/build.sh --check` (through `.github/actions/proved-assembly`);
2. the scanner tests `formal/tools/test-statement-scan.sh` and `formal/tools/test-lakefile-scan.sh`, then `escape-scan.py`, `lakefile-scan.py` and `statement-scan.py --codeowners .github/CODEOWNERS formal`;
3. `formal/tools/test-axiom-footprint.sh` and `formal/tools/test-kernel-replay.sh`;
4. `lake build` in `formal/elf` and `formal/lean_sig_asm`, with `NativeRustcArm.SphincsVerify.Axioms`, `SphincsAsmWitness` and the executables, then `lakefile-scan.py` again over the fetched packages;
5. `rustc/ingest/wrappers.sh --check` and `rustc/ingest/faithful.sh`;
6. the axiom footprint of `theorems_hold`, `linkedElfVerifyConfined`, `verifyConfined_iff_verifyCorrect`, `verify_correct` and `verify_confined` on both architectures;
7. `formal/tools/kernel-replay.sh formal/elf formal/lean_sig_asm`, only when the caller asks (`lean.yml`'s nightly and manual runs);
8. `run/empirical-check.sh --callers native,go`: `check-sphincs-bytes-kat`, live snapshots and kernel-checked witnesses for the native library and a Go caller with `assert-proved-entry.sh`, the AArch64 witness, the x86-64 CPU comparisons and fuzzer, the linked-ELF checkers on test binaries, `run/test-check-linked-elf-lean.py`, `run/fuzz-elf-decoders.py`, `run/check-stack-budget.py` (the copies of the stack budget in the bindings' headers and documents against the Lean values), `run/test-gates-mutation.sh`, `run/lockstep-arm.sh` with `run-elf-arm`, and `run/kraken-tests.sh`.

`run/empirical-check.sh --callers python,node` (live snapshots of the Python and Node.js extensions) runs only by hand.

`bindings-ci.yml` runs the three scanners, builds the two checkers, runs `build.sh --check`, and checks and runs the binaries of the table above. It does not build the proofs: on a pull request the proofs are the `lean.yml` job's. `bindings-release.yml` builds and checks the proofs through `sig-asm-proofs.yml` first, then checks every Linux artifact that holds the proved code before it publishes. Both build the two checkers a second time on an AArch64 runner (`linked-elf-checkers-aarch64.yml`), from the same sources, for their AArch64 jobs: the checkers that run there are that build's.

`formal/check-all.sh elf lean_sig_asm` runs locally steps 1, 2 (without the scanner tests), 4 (without the executables), 5, 6 and 7.

Whether a check is required for a merge, and whether a code-owner review is required, is a repository setting outside this tree.

## Pins

| Component | Fixed by | State |
| --- | --- | --- |
| `rustc` and the musl targets | `rustc/rust-toolchain.toml` | pinned |
| Compiler flags, crate metadata, path remapping, entry crate | `rustc/build.sh` | pinned |
| Assembly | `rustc/SHA256SUMS`, checked by `build.sh --check` and by `bindings/proved_sphincs/build.rs` | pinned |
| Kraken | `formal/elf/lakefile.toml`, `formal/lean_sig_asm/lakefile.toml` | pinned by commit, on the personal fork `kevaundray/kraken`, not merged upstream |
| Lean and the Lean libraries | `lean-toolchain`, `lake-manifest.json` | pinned |
| `formal/Statement` | path dependency | moves with the repository |
| `clang`, `llvm-objcopy`, `llvm-ar`, `gdb`, the linker, the runner image | the build environment | not pinned; the linked output is checked by `check-linked-elf-{x64,arm}` |

## If you build something else

| You change | What happens | What you have |
| --- | --- | --- |
| Rust in `keccak256`, `lean_xmss`, `lean_sphincs` or `rustc/*.rs` that changes the pinned assembly | `build.sh --check` fails until the assembly, `SHA256SUMS`, the wrappers and the proofs change together | no machine-code theorem until repaired (`.agents/skills/formal-sig-asm-repair/SKILL.md`) |
| Rust that leaves the pinned assembly as it is | every check passes | the theorems as they are |
| The compiler version or its flags | `build.sh --check` fails | no machine-code theorem until repaired |
| The linker or its flags | `check-linked-elf-{x64,arm}` accepts or rejects the linked file | if it accepts, a file that holds the proved instructions; the theorems are about those instructions at a layout, not about the file's bytes |
| The target (macOS, Windows, another architecture) | `bindings/proved_sphincs` compiles the Rust crate (`USING_PROVED_ASM` is `false`) | tested Rust, no machine-code theorem |
| A workspace `cargo build` of the crates (`target-cpu=native`, the `std` feature) | the Rust crate, not the proved assembly | tested Rust, no machine-code theorem |
| A program that calls `sphincs_verify*` directly | nothing in this repository checks its link | the instructions, if the strict checker accepts the binary; the theorems if the caller also meets the hypotheses above |

## Open gaps

- No theorem uses the ELF bytes, and the theorems hold at `loadBias = 0`. A proved decoder would close the first part.
- AArch64: the evidence for Kraken's semantics is a lockstep against an emulator, not hardware.
- Linked artifacts that may not hold the proved bytes: the Java and .NET AArch64 library (accepted with `--allow-aarch64-adrp-relax`), a plain `go build` with GNU `ld` on x86-64, Zig with `lld` on AArch64, and a Rust crate that depends on `lean-pq` without `-Wl,--no-relax`.
- The Kraken pin is on a personal fork.
- The proofs follow the block order and frame offsets of one compiler output, and one hash pins one file that also holds `xmss_verify`. `clang`, `llvm` and `gdb` are not pinned.
- `run/empirical-check.sh --callers python,node` does not run in a workflow.
