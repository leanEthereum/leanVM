# elf

The Lean package, over Kraken, on which the proofs of rustc's machine code (`../lean_sig_asm`) build, for x86-64 and AArch64. It builds on what `formal/Bridge` states: a program laid out in memory (`Host`: Kraken's for x86-64, its transcription in `Bridge.Elf.Arm.Host` for AArch64), a function's code at its place in that program (`Placed`) and a function's contract (`Spec`), in `Bridge.Elf.{X64,Arm}.{Basic,Data,BinaryBridge}`; the binary decoders, `Bridge.Elf.Binary.*`; `Bridge.Elf.ElfWitness`, which builds one `Host` from the code and data sections of a linked ELF; and the assembly ingestion, `Bridge.RustcIngest.Core`, which reads rustc's assembly. It holds the use of a callee's contract at a call site (`call_then`, in `Elf.{X64,Arm}.Sym.Run`); the symbolic executors and their soundness (`Elf.X64.Sym`, `Elf.Arm.Sym`: `Sym.exec` runs a basic block on a symbolic state, `Sym.exec_sound` makes its result a fact about the machine, and `sym_block` computes that result as a literal that the kernel checks); the frame lemmas (`Elf.MemMono`, `Elf.X64.Frame`, `Elf.Arm.Frame`: a run in a smaller data memory is a run in a larger one and keeps every byte outside the smaller one, and on x86-64 a run of code that does not write the vector registers or the direction flag keeps both); and the ingestion's generator (`RustcIngest.Generate`), which writes the source of each scheme's `Rodata/Names.lean`, the labels of its `.rodata` tables and its dead labels. The ingestion drops the alignment directives inside a function that pad zero bytes in the assembler's layout (`formal/Bridge/rustc/asm/*.aligns`, derived by `Proofs/lean_sig_asm/ingest/wrappers.sh`): Kraken gives every directive a positive size, and a function's section is aligned at its entry (`functionAlign`, which the linked-ELF check asserts), so the function's bytes are as the program says.

## Kraken

`lakefile.toml` pins Kraken at [`tcoratger/kraken`](https://github.com/tcoratger/kraken/tree/leanvm-field-asm) commit `8d0778eb31222755d64b364b7eb561fb47ec3f53`: upstream `AeneasVerif/kraken` at `bf9a5e3` (the merge of upstream pull request 266) plus twelve commits:

- `b339d5b` feat(x64): parse indexed addresses without a base register
- `e9538bf` feat(x64): model register-base bt and bts instructions
- `db0de81` fix(parser): accept x64 tabs and filter colon-containing directives
- `6930e39` feat(x64): resolve GOT slots and parse indirect branch targets
- `311a938` feat(x64): model vpclmulqdq, vpxor and vpextrq
- `79410d1` feat(x64): model vpternlogq, vpshufd, vpsllq, vpsrlq, vpunpck{l,h}qdq and vpshufb
- `69357aa` feat(x64): model vpxorq and vpaddq
- `0f5c27e` feat(x64): model vshufi64x2
- `7579fb8` feat(aarch64): model the SIMD registers and the moves between them and general registers
- `736dda4` feat(aarch64): model pmull and pmull2
- `a5cb7ca` feat(aarch64): model eor, eor3, ext, zip1, zip2, ushr, shl and tbl on vectors
- `8d0778e` feat(x64): model vpermt2q, vpermq and vperm2i128

The upstream draft pull request [AeneasVerif/kraken#274](https://github.com/AeneasVerif/kraken/pull/274) carries the first four, rebased on a later upstream commit.

The last seven model the instructions of the field's fragments (`../field_asm`).

The proofs trust Kraken's `step1`, its instruction models and its parsers: a theorem about a function is a theorem about Kraken's model of its assembly. To review an update of the pin, read the commits it adds over upstream: `git log --oneline bf9a5e3..<rev>` in `formal/Proofs/elf/.lake/packages/Kraken`.
