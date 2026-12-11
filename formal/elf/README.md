# elf

The Lean package, over Kraken, on which the proofs of rustc's machine code (`../lean_sig_asm`) build, for x86-64 and AArch64. It holds a program laid out in memory (`Host`: Kraken's for x86-64, its transcription in `Elf.Arm.Host` for AArch64), a function's code at its place in that program (`Placed`), a function's contract (`Spec`) and the use of a callee's contract at a call site (`call_then`), in `Elf.X64.Basic`, `Elf.Arm.Basic` and `Elf.{X64,Arm}.Sym.Run`; the symbolic executors and their soundness (`Elf.X64.Sym`, `Elf.Arm.Sym`: `Sym.exec` runs a basic block on a symbolic state, `Sym.exec_sound` makes its result a fact about the machine, and `sym_block` computes that result as a literal that the kernel checks); `ElfWitness`, which builds one `Host` from the code and data sections of a linked ELF; for AArch64, a machine whose code is bytes (`Elf.Arm.ByteMachine`, and `Elf.Arm.EncMachine` over the encoding relation `Elf.Arm.Encoding`), a loader model for static executables (`Elf.Arm.Loader`), and the proofs that the strict matcher of the linked-ELF checker is sound for that machine and that the decoder is sound for the encoding; the frame lemmas (`Elf.MemMono`, `Elf.X64.Frame`, `Elf.Arm.Frame`: a run in a smaller data memory is a run in a larger one and keeps every byte outside the smaller one, and on x86-64 a run of code that does not write the vector registers or the direction flag keeps both); and the assembly ingestion (`RustcIngest.Core`, `RustcIngest.Generate`), which reads rustc's assembly and writes the Lean modules of its code and data. The ingestion drops the alignment directives inside a function that pad zero bytes in the assembler's layout (`rustc/asm/*.aligns`, derived by `rustc/ingest/wrappers.sh`): Kraken gives every directive a positive size, and a function's section is aligned at its entry (`functionAlign`, which the linked-ELF check asserts), so the function's bytes are as the program says.

## Kraken

`lakefile.toml` pins Kraken at `kevaundray/kraken` commit `6930e39c710ac5e5307612e985f97520858023ab`. That commit is upstream `AeneasVerif/kraken` at `bf9a5e3` (the merge of upstream pull request 266) plus four commits:

- `b339d5b` feat(x64): parse indexed addresses without a base register
- `e9538bf` feat(x64): model register-base bt and bts instructions
- `db0de81` fix(parser): accept x64 tabs and filter colon-containing directives
- `6930e39` feat(x64): resolve GOT slots and parse indirect branch targets

The upstream draft pull request [AeneasVerif/kraken#274](https://github.com/AeneasVerif/kraken/pull/274) carries the same four changes, rebased on a later upstream commit.

The proofs trust Kraken's `step1`, its instruction models and its parsers: a theorem about a function is a theorem about Kraken's model of its assembly. To review an update of the pin, read the commits it adds over upstream: `git log --oneline bf9a5e3..<rev>` in `formal/elf/.lake/packages/Kraken`.
