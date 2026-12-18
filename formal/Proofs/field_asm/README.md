# field_asm

The proofs that the fragments of `crates/field/asm/x86_64` and `crates/field/asm/aarch64` compute `formal/Spec/Field.lean`'s products, reductions and inverses.

Each contract is in `formal/Bridge/FieldAsm/Statement/X64.lean` or `Arm.lean`, over the helpers of `Common.lean`; the root witnesses are `FieldAsm.X64.theorems_hold` and `FieldAsm.Arm.theorems_hold`.

## What a contract says

From any state where the inputs sit in their registers, the fragment runs to its end and leaves the product, or the sum of products, in its output registers.

Nothing else changes: the integer registers, the flags, the direction flag on x86-64, memory, and every vector register outside its list.

The inverses read their tables from memory, so their contracts assume `powers.bin`'s words there (`Powers`), and they also change the general registers they list and, on x86-64, the flags.

An `asm!` of several fragments in turn, the `E` inverse, is one program in `Code` that joins them, and its contract is proved from theirs.

The contract holds wherever the fragment sits in a program (`Program.wp` on x86-64, `Runs` on AArch64, its transcription over `Bridge/Elf/Arm/Host.lean`), so it covers every site where `asm!` inlines it.

## Layout

- `FieldAsm/Common/Clmul.lean`: Kraken's carry-less product is `fast`'s, and the algebra of the reduction and the `E` limbs, on the contracts' quadwords.
- `FieldAsm/Common/Quad.lean`: a 128-bit register as two quadwords.
- `FieldAsm/Common/Frobenius.lean`: squaring is additive in `K`, so a power `2^k` is a sum of its nibbles' powers.
- `FieldAsm/Common/EInv.lean`: the `E` inverse as the fragments compute it, `m * ofK ((x * m).c0)⁻¹`, equals `Spec`'s.
- `FieldAsm/Common/Powers.lean`: `powers.bin`'s words are the tables' powers, as images under the runs' bit matrices, built from squaring's by products and checked by one `decide +kernel`.
- `FieldAsm/Common/Inv.lean`: the `K` inverse's chain as steps on three registers, and the sum of a table's words.
- `FieldAsm/X64/Lanes.lean`: Kraken's lane-wise x86-64 instructions on quadwords, and the spill table's reduction.
- `FieldAsm/X64/Run.lean`: running a straight-line fragment (`field_step`), its frame (`field_keeps`), and evaluating its registers (`field_eval`, `field_limb`).
- `FieldAsm/X64/Blocks.lean`: a 256-bit or 512-bit register as 128-bit blocks, on each of which every instruction of the lane fragments acts alone.
- `FieldAsm/X64/EMul.lean`, `FieldAsm/X64/Narrow.lean`: the five scalar contracts.
- `FieldAsm/X64/Unreduced.lean`: the `E` products before the reductions of `K`, and the reductions.
- `FieldAsm/X64/Table.lean`: the x86-64 instructions of the inverse's table block, and the block, by induction over its nibbles.
- `FieldAsm/X64/Inv.lean`: the `K` inverse, its blocks checked against the parsed fragment by one `decide +kernel`, and the frame of the inverses (`KeepsGprs`).
- `FieldAsm/X64/EInv.lean`: the `E` inverse, its three glue fragments run and the products and the `K` inverse used through their contracts.
- `FieldAsm/X64/X8.lean`: the eight-lane products, lanes `2j` and `2j + 1` in block `j`.
- `FieldAsm/X64/X8Sums.lean`: the eight-lane sums of products, added before the reductions of `K`, their reductions, and what the two compute together.
- `FieldAsm/X64/E4.lean`: four `E` products in the four 128-bit blocks, before and after the reductions of `K`, their inputs constrained in the low quadwords only.
- `FieldAsm/X64/DotBase.lean`: the mixed inner product, a loop reading memory, for any body and fold: one pass by the block lemmas, the passes joined by induction on the blocks left, the jumps through `RunsHere`'s labels.
- `FieldAsm/X64/X4.lean`: the two `E` products in the two 128-bit blocks of a YMM register, and the AVX2 mixed inner product, each 64-byte row read as two halves.
- `FieldAsm/X64/X4Lanes.lean`: the four-lane YMM products, sums of products, mixed products and their reductions, lanes `2j` and `2j + 1` in block `j`.
- `FieldAsm/Arm/Run.lean`: running a straight-line AArch64 fragment (`arm_step`), its frames (`arm_keeps`, `KeepsGprs`'s accessors), and the reduction by two `PMULL2`s by `0x1B` (`fold_eq_reduceBV`).
- `FieldAsm/Arm/EMul.lean`, `FieldAsm/Arm/Narrow.lean`: the eight AArch64 contracts, each product with and without `eor3`.
- `FieldAsm/Arm/Unreduced.lean`: the AArch64 `E` products before the reductions of `K`, and the reductions.
- `FieldAsm/Arm/Table.lean`: the AArch64 instructions of the inverse's table block, and the block, by induction over its nibbles.
- `FieldAsm/Arm/Inv.lean`: the AArch64 `K` inverse, its blocks checked against the parsed fragment by one `decide +kernel`.
- `FieldAsm/Arm/EInv.lean`: the AArch64 `E` inverse, its four glue fragments run and the products and the `K` inverse used through their contracts.

## What is trusted

- Kraken's semantics of the instructions the fragments use, checked against the processor by Kraken's differential tests.
- The ingestion: Kraken's parser reads the same `.s` file that `asm!` inlines (`Bridge/FieldAsm/Ingest.lean`, `IngestArm.lean`), and `field_words` reads the same `powers.bin` that `include_bytes!` does, as little-endian words, by its path from `Bridge`'s checkout, which is this repository's while `Bridge` is a `path` dependency.
- rustc's binding of each `asm!` operand to the register it names (`crates/field/src/x86_64.rs`, `x8.rs`, `x4.rs`, `aarch64.rs`), which `formal/tools/field-operand-scan.py` compares with the contracts.
- The contracts themselves (`Bridge/FieldAsm/Statement/`), the trusted statement, which `.github/CODEOWNERS` gives its owners to review; the scan pins their shape and helpers.
- For the loops, each copy's labels named apart and resolving inside it: `asm!` writes numeric local labels, distinct decimal numbers with no leading zero, which the ingestion names, and LLVM's integrated assembler resolves each reference to the nearest definition of its number, in the same copy (`RunsHere`, over every renaming).
- For the kernels that read slices, the slices' layout in memory as their contract states it, read once against the Rust function's head, which the scan then holds verbatim with the contract (`MEMORY`, `PINNED`).
- The tables' place in memory: `crates/field/src/lib.rs`'s `POWERS`, the bytes of `crates/field/powers.bin` that `include_bytes!` places on an 8-byte boundary, unchanged, which the scan holds verbatim. That the file's words are the powers is proved (`FieldAsm/Common/Powers.lean`, `powers_getD`).
- The state Kraken does not model, which the fragments' instructions do not write: the mask registers, MXCSR and the x87 state on x86-64, the FPSR and FPCR on AArch64.

## What is not proved

- The Rust around the fragments: sums, the conversions into and out of vector registers, and the order in which `x8` and `x4` call the fragments of a sum.
- The portable products (`crates/field/src/portable.rs`), which x86-64 without AVX or PCLMULQDQ and AArch64 without AES run.
- The batched prover kernels' additions, loads, stores and lane moves (`primitives::field`'s `x4`, `x8`, `f192x8`), around the fragments' products, sums of products and mixed inner products.
