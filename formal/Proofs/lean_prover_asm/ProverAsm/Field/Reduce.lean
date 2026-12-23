module

public import ProverAsm.Field.Clmul
import ProverAsm.Heavy
public meta import Kraken.X64.SIMD
public meta import Spec.Field

/-!
# `gf2_64.rs`'s reductions are `K`'s product

The prover's `F64` (`crates/prover/primitives/src/field/gf2_64.rs`) multiplies by one carry-less
product, Kraken's `BitVec.clmul` (`pclmulqdq`), and reduces the 128-bit result modulo
`x^64 + x^4 + x^3 + x + 1` in one of two ways:

- `reduce` (the function `reduce`): shifts and `xor`s on the two halves (`reduceHalves`), where
  `mul_wide` or `square_wide` feeds it;
- `reduceClmul` (`x86_64::mul`'s tail, the scalar product of the pinned tier): a second carry-less
  product of the high half by `0x1B`, then the at most four bits that spill past `x^63` folded by
  a byte lookup in `spillTable` (`pshufb`).

Both are `K.reduce` of the statement (`reduceHalves_eq`, `reduce_eq`, `reduceClmul_eq`), so on the
product of two lanes both give `K`'s product (`reduce_clmul`, `reduceClmul_clmul`). The proofs go
through the polynomials of `ProverAsm.Field.Clmul` and CompPoly's `BF64.reduce`
(`BF64.reduce_wide`), and evaluate no product.
-/

namespace ProverAsm.Field

open Polynomial BinaryField LeanVM.Parameters
open LeanVM.Fast.Field (wide getLsbD_wide)

@[expose] public section

/-! ## The definitions, as in the Rust -/

/-- `reduce` on the product's low and high words `lo = p as u64`, `hi = (p >> 64) as u64`: `hi`'s
bits that `hi · 0x1B` moves past `x^63` (`spill`) and `hi` folded by the same constant. -/
def reduceHalves (lo hi : BitVec 64) : BitVec 64 :=
  let spill := (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)
  let v := hi ^^^ spill
  lo ^^^ v ^^^ (v <<< 1) ^^^ (v <<< 3) ^^^ (v <<< 4)

/-- `reduce`: the 128-bit carry-less product modulo `x^64 + x^4 + x^3 + x + 1`. -/
def reduce (p : BitVec 128) : BitVec 64 := reduceHalves (p.setWidth 64) ((p >>> 64).setWidth 64)

/-- `x86_64::SPILL`: byte `n < 16` is `n ^ n << 1 ^ n << 3 ^ n << 4`, the low byte of
`n · 0x1B` (`spillTable_eq`). -/
def spillTable : BitVec 128 := 0x9982afb4f5eec3d8415a776c2d361b00#128

/-- `x86_64::mul` after its first product `p`: `t = hi · 0x1B` (`pclmulqdq` with immediate `0x01`
against the constant's register), its high word moved down (`_mm_srli_si128::<8>`) to index the
table (`pshufb`), and the low word of `p ^ t ^ u`. -/
def reduceClmul (p : BitVec 128) : BitVec 64 :=
  let t := BitVec.clmul ((p >>> 64).setWidth 64) 0x1B#64
  let u := BitVec.shuffleBytes (w := .W128) spillTable (t >>> 64)
  (p ^^^ t ^^^ u).setWidth 64

/-! ## `reduce` -/

/-- **`reduce`'s body is the statement's `K.reduce`.** -/
theorem reduceHalves_eq (lo hi : BitVec 64) :
    reduceHalves lo hi = (K.reduce (UInt64.ofBitVec hi) (UInt64.ofBitVec lo)).toBitVec := by
  simp only [reduceHalves, K.reduce, K.tailLow, K.tailHigh, UInt64.toBitVec_xor,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]
  simp [BitVec.shiftLeft_xor_distrib]
  ac_rfl

/-- A 128-bit word is the pair of its halves. -/
theorem wide_halves (p : BitVec 128) :
    wide (UInt64.ofBitVec ((p >>> 64).setWidth 64)) (UInt64.ofBitVec (p.setWidth 64)) = p := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_wide]
  split
  · simp [*]
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    rw [show 64 + (k - 64) = k by omega]
    simp only [show k - 64 < 64 by omega, decide_true, Bool.true_and]

/-- The low qword of an `xmm` value (Kraken's lane `0`, `vmovq`) is `p as u64`. -/
theorem lane_zero (p : BitVec 128) : p.lane 64 0 = p.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.lane, hk]

/-- The high qword of an `xmm` value (Kraken's lane `1`, `vpextrq $1`) is `(p >> 64) as u64`. -/
theorem lane_one (p : BitVec 128) : p.lane 64 1 = (p >>> 64).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.lane, hk, Nat.add_comm]

/-- **`reduce` is the statement's `K.reduce`** of the halves. -/
theorem reduce_eq (p : BitVec 128) :
    reduce p = (K.reduce (UInt64.ofBitVec ((p >>> 64).setWidth 64))
      (UInt64.ofBitVec (p.setWidth 64))).toBitVec :=
  reduceHalves_eq _ _

/-- `reduce` is CompPoly's `BF64.reduce`, the remainder modulo the field's polynomial. -/
theorem reduce_eq_bf (p : BitVec 128) : reduce p = BF64.reduce p := by
  rw [reduce_eq, BF64.reduce_wide, wide_halves]

/-- Kraken's carry-less product of 64-bit words is CompPoly's. -/
theorem clmul_eq_carryLessMul_64 (a b : BitVec 64) :
    BitVec.clmul a b = carryLessMul (w := 128) a b :=
  eq_of_toPoly_eq (by rw [toPoly_clmul, toPoly_carryLessMul _ _ (by omega)])

/-- The reduced carry-less product of two lanes is the lane of their product in `K`. -/
theorem bf_reduce_clmul (x y : K) :
    BF64.reduce (BitVec.clmul x.lane.toBitVec y.lane.toBitVec) = (x * y).lane.toBitVec := by
  rw [clmul_eq_carryLessMul_64]
  exact congrArg BF64.toBitVec (K.toBF_mul x y).symm

/-- **The product of `mul_wide` and `reduce` is `K`'s product.** -/
theorem reduce_clmul (x y : K) :
    reduce (BitVec.clmul x.lane.toBitVec y.lane.toBitVec) = (x * y).lane.toBitVec := by
  rw [reduce_eq_bf, bf_reduce_clmul]

/-! ## `x86_64::mul`'s reduction -/

/-- `spillTable`'s bytes. -/
theorem spillTable_eq : ∀ n : Fin 16,
    spillTable.lane 8 n = ((n.val ^^^ n.val <<< 1 ^^^ n.val <<< 3 ^^^ n.val <<< 4 : ℕ) : BitVec 8) := by
  heavy_decide

/-- The high word of `h · 0x1B` is `K.tailHigh h`, its low word `K.tailLow h`. -/
theorem clmul_reductionConstant (h : UInt64) :
    BitVec.clmul h.toBitVec 0x1B#64 = wide (K.tailHigh h) (K.tailLow h) := by
  rw [clmul_eq_carryLessMul_64]
  exact BF64.carryLessMul_reductionConstant h

/-- `K.tailHigh h` has at most four bits. -/
theorem tailHigh_lt (h : UInt64) : (K.tailHigh h).toNat < 16 := by
  have hh : h.toNat < 2 ^ 64 := h.toBitVec.isLt
  have h63 : h.toNat >>> 63 < 2 ^ 4 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have h61 : h.toNat >>> 61 < 2 ^ 4 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have h60 : h.toNat >>> 60 < 2 ^ 4 := by rw [Nat.shiftRight_eq_div_pow]; omega
  simp only [K.tailHigh, UInt64.toNat_xor, UInt64.toNat_shiftRight]
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h63 h61) h60

/-- **The table lookup is the second fold**: on an index below `16`, `pshufb` of `spillTable` gives
`K.tailLow` of it in the low byte and zeros above. -/
theorem shuffleBytes_spillTable (s : UInt64) (hs : s.toNat < 16) :
    BitVec.shuffleBytes (w := .W128) spillTable (s.toBitVec.setWidth 128) =
      (K.tailLow s).toBitVec.setWidth 128 := by
  have hall : ∀ n : Fin 16,
      BitVec.shuffleBytes (w := .W128) spillTable ((BitVec.ofNat 64 n).setWidth 128) =
        (K.tailLow (UInt64.ofNat n)).toBitVec.setWidth 128 := by
    heavy_decide
  have := hall ⟨s.toNat, hs⟩
  rwa [show UInt64.ofNat s.toNat = s from UInt64.ofNat_toNat,
    show BitVec.ofNat 64 s.toNat = s.toBitVec from BitVec.ofNat_toNat 64 s.toBitVec] at this

/-- The high word of a pair, moved down. -/
theorem wide_shiftRight_64 (hi lo : UInt64) : wide hi lo >>> 64 = hi.toBitVec.setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_ushiftRight, getLsbD_wide, BitVec.getLsbD_setWidth]
  split
  · omega
  · simp [hk, show 64 + k - 64 = k by omega]

/-- The low word of `p ^ wide th tl ^ u`, `u` below `2^64`. -/
theorem setWidth_xor_wide (p : BitVec 128) (th tl : UInt64) (u : BitVec 64) :
    (p ^^^ wide th tl ^^^ u.setWidth 128).setWidth 64 =
      p.setWidth 64 ^^^ tl.toBitVec ^^^ u := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, getLsbD_wide]
  simp [hk, show k < 128 by omega]

/-- **`x86_64::mul`'s reduction is the statement's `K.reduce`** of the halves. -/
theorem reduceClmul_eq (p : BitVec 128) :
    reduceClmul p = (K.reduce (UInt64.ofBitVec ((p >>> 64).setWidth 64))
      (UInt64.ofBitVec (p.setWidth 64))).toBitVec := by
  generalize hH : UInt64.ofBitVec ((p >>> 64).setWidth 64) = H
  have hH' : (p >>> 64).setWidth 64 = H.toBitVec := by rw [← hH]
  rw [reduceClmul, hH', clmul_reductionConstant, wide_shiftRight_64,
    shuffleBytes_spillTable _ (tailHigh_lt H), setWidth_xor_wide]
  simp only [K.reduce, UInt64.toBitVec_xor]

/-- **The product of `x86_64::mul` is `K`'s product.** -/
theorem reduceClmul_clmul (x y : K) :
    reduceClmul (BitVec.clmul x.lane.toBitVec y.lane.toBitVec) = (x * y).lane.toBitVec := by
  rw [reduceClmul_eq, ← reduce_eq, reduce_clmul]

end

end ProverAsm.Field
