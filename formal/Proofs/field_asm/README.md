# field_asm

The proofs that the x86-64 fragments of `crates/field/asm/x86_64` compute `formal/Spec/Field.lean`'s products.

Each contract is in `formal/Bridge/FieldAsm/Statement/X64.lean`; the root witness is `FieldAsm.X64.theorems_hold`.

## What a contract says

From any state where the inputs sit in their registers, the fragment runs to its end and leaves the product, or the sum of products, in its output registers.

Nothing else changes: the integer registers, the flags, the direction flag, memory, and every vector register outside its list.

The contract holds wherever the fragment sits in a program (`Program.wp`), so it covers every site where `asm!` inlines it.

## Layout

- `FieldAsm/Common/Clmul.lean`: Kraken's carry-less product is `fast`'s, and the algebra of the reduction and the `E` limbs, on the contracts' quadwords.
- `FieldAsm/X64/Lanes.lean`: a 128-bit register as two quadwords, Kraken's lane-wise instructions on them, and the spill table's reduction.
- `FieldAsm/X64/Run.lean`: running a straight-line fragment (`field_step`), its frame (`field_keeps`), and evaluating its registers (`field_eval`, `field_limb`).
- `FieldAsm/X64/Blocks.lean`: a 512-bit register as four 128-bit blocks, on each of which every instruction of the eight-lane fragments acts alone.
- `FieldAsm/X64/EMul.lean`, `FieldAsm/X64/Narrow.lean`: the five scalar contracts.
- `FieldAsm/X64/X8.lean`: the eight-lane products, lanes `2j` and `2j + 1` in block `j`.
- `FieldAsm/X64/X8Sums.lean`: the eight-lane sums of products, added before the reductions of `K`, their reductions, and what the two compute together.

## What is trusted

- Kraken's semantics of the instructions the fragments use, checked against the processor by Kraken's differential tests.
- The ingestion: Kraken's parser reads the same `.s` file that `asm!` inlines (`Bridge/FieldAsm/Ingest.lean`).
- rustc's binding of each `asm!` operand to the register it names (`crates/field/src/x86_64.rs`, `x8.rs`), which `formal/tools/field-operand-scan.py` compares with the contracts.
- The contracts themselves (`Bridge/FieldAsm/Statement/X64.lean`), the trusted statement, which `.github/CODEOWNERS` gives its owners to review; the scan pins their shape and helpers.
- The state Kraken does not model, which the fragments' instructions do not write: the mask registers, MXCSR and the x87 state.

## What is not proved

- The Rust around the fragments: sums, `pow`, `inv`, the conversions into and out of vector registers, and the order in which `x8` calls the fragments of a sum.
- AArch64, whose products stay portable or NEON until Kraken models its vector registers.
- The portable products (`crates/field/src/portable.rs`), which x86-64 without AVX or PCLMULQDQ runs too.
- The batched prover kernels (`primitives::field`'s `x4`, `x8`, `f192x8`) but `x8`'s products and sums of products.
