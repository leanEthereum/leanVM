/-
  Rv64mcFaithful.ProofF.Field.KInvBlocks

  **`K::square` as `K::inv` inlines it**: `Model.kSquare` in the words the faithful image's `inv` computes. Each
  32-bit half of the operand is spread by 16 first, then by `spread`'s last four steps (`Model.spreadTail`); the
  reduction drops the high word's `>>> 63` term (a spread's top bit is clear) and joins its two spill terms by `|||`
  (their bits are disjoint). The code has two forms of the first step: before the loops it keeps the low half by the
  mask `0xffff` after the shift (`kSquare_lo`), in and after the loops it masks each half by `0xffffffff` first
  (`kSquare_hi`).

  ## Main results

  * `kSquare_lo`, `kSquare_hi`: `Model.kSquare` in the code's two forms
  * `baseMul_code`: `Model.baseMul` as the code reduces `clmul`'s product inline
  * `kSq_zero`, `kSq_one`, `kSq_succ'`: a chain of squares
-/

import Rv64mcFaithful.ProofF.Field.EPowBlocks

namespace Rv64mc.ProofF.Field.KInvBlocks

open Rv64mc.Spec.Field Rv64mc.ProofF.Shared Rv64mc.ProofF.Field.EPowBlocks

theorem tail_eq (y : BitVec 64) : Model.spreadTail y =
    (Model.spreadStep 2 0x3333333333333333#64 (Model.spreadStep 4 0x0F0F0F0F0F0F0F0F#64
      (Model.spreadStep 8 0x00FF00FF00FF00FF#64 y)) <<< 1 |||
      Model.spreadStep 2 0x3333333333333333#64 (Model.spreadStep 4 0x0F0F0F0F0F0F0F0F#64
        (Model.spreadStep 8 0x00FF00FF00FF00FF#64 y))) &&& 0x5555555555555555#64 := rfl

theorem tail_shr63 (y : BitVec 64) : Model.spreadTail y >>> 63 = 0#64 := by
  rw [tail_eq]; exact shr63_m5 _

theorem tail_or (y : BitVec 64) :
    Model.spreadTail y >>> 61 ||| Model.spreadTail y >>> 60 = Model.spreadTail y >>> 61 ^^^ Model.spreadTail y >>> 60 :=
  by rw [tail_eq]; exact or_even _

theorem lo_start16 (x : BitVec 64) : (x <<< 16 ||| x &&& 0xffff#64) &&& 0x0000FFFF0000FFFF#64 =
    (x <<< 16 ||| x <<< 48 >>> 48) &&& 0x0000FFFF0000FFFF#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

/-- **`reduce64` as the code computes it** where the high word's top bit is clear and its spill terms are
disjoint. -/
theorem reduce64_code (L H : BitVec 64) (h63 : H >>> 63 = 0#64)
    (hor : H >>> 61 ||| H >>> 60 = H >>> 61 ^^^ H >>> 60) :
    reduce64 L H = let v := (H >>> 61 ||| H >>> 60) ^^^ H
      ((v <<< 1 ^^^ L) ^^^ (v <<< 3 ^^^ v <<< 4)) ^^^ v := by
  simp only [reduce64, h63, BitVec.zero_xor, hor, BitVec.shiftLeft_xor_distrib]
  ac_rfl

/-- **`Model.kSquare`** from the first steps of the spreads of `x`'s halves, as the code reduces them. -/
theorem kSquare_start (x : BitVec 64) : Model.kSquare x =
    let H := Model.spreadTail ((x >>> 32 <<< 16 ||| x >>> 32) &&& 0x0000FFFF0000FFFF#64)
    let L := Model.spreadTail ((x <<< 16 ||| x <<< 48 >>> 48) &&& 0x0000FFFF0000FFFF#64)
    let v := (H >>> 61 ||| H >>> 60) ^^^ H
    ((v <<< 1 ^^^ L) ^^^ (v <<< 3 ^^^ v <<< 4)) ^^^ v := by
  rw [Model.kSquare, reduce_eq_reduce64, Model.lo128_spread, Model.hi128_spread]
  exact reduce64_code _ _ (tail_shr63 _) (tail_or _)

/-- **`Model.kSquare` as the code computes it before the loops**: the low half kept by `0xffff` after the shift. -/
theorem kSquare_lo (x : BitVec 64) : Model.kSquare x =
    let H := Model.spreadTail ((x >>> 32 <<< 16 ||| x >>> 32) &&& 0x0000FFFF0000FFFF#64)
    let L := Model.spreadTail ((x <<< 16 ||| x &&& 0xffff#64) &&& 0x0000FFFF0000FFFF#64)
    let v := (H >>> 61 ||| H >>> 60) ^^^ H
    ((v <<< 1 ^^^ L) ^^^ (v <<< 3 ^^^ v <<< 4)) ^^^ v := by
  rw [kSquare_start, lo_start16]

/-- **`Model.kSquare` as the code computes it in and after the loops**: each half masked by `0xffffffff` first. -/
theorem kSquare_hi (x : BitVec 64) : Model.kSquare x =
    let H := Model.spreadTail (((x >>> 32 &&& 0xffffffff#64) <<< 16 ||| (x >>> 32 &&& 0xffffffff#64)) &&&
      0x0000FFFF0000FFFF#64)
    let L := Model.spreadTail (((x &&& 0xffffffff#64) <<< 16 ||| (x &&& 0xffffffff#64)) &&& 0x0000FFFF0000FFFF#64)
    let v := (H >>> 61 ||| H >>> 60) ^^^ H
    ((v <<< 1 ^^^ L) ^^^ (v <<< 3 ^^^ v <<< 4)) ^^^ v := by
  rw [kSquare_start, EPowBlocks.lo_start, EPowBlocks.hi_start]

/-- **`Model.baseMul` as the code reduces `clmul`'s product**, the high word's `>>> 63` term dropped. -/
theorem baseMul_code (x y : BitVec 64) : Model.baseMul x y =
    let lo := lo128 (Model.clmul x y)
    let hi := hi128 (Model.clmul x y)
    let v := (hi >>> 61 ^^^ hi >>> 60) ^^^ hi
    ((v <<< 1 ^^^ lo) ^^^ (v <<< 3 ^^^ v <<< 4)) ^^^ v := by
  rw [Model.baseMul, reduce_eq_reduce64]
  have h63 := hi128_clmul_shr63 x y
  generalize hi128 (Model.clmul x y) = H at h63 ⊢
  generalize lo128 (Model.clmul x y) = L
  simp only [reduce64, h63, BitVec.zero_xor, BitVec.shiftLeft_xor_distrib]
  ac_rfl

theorem kSq_one (v : BitVec 64) : Model.kSq v 1 = Model.kSquare v := rfl

theorem kSq_zero (v : BitVec 64) : Model.kSq v 0 = v := rfl

/-- **One more square of a chain.** -/
theorem kSq_succ' (v : BitVec 64) (n : Nat) : Model.kSq v (n + 1) = Model.kSquare (Model.kSq v n) := by
  rw [Model.kSq, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← Model.kSq]

end Rv64mc.ProofF.Field.KInvBlocks
