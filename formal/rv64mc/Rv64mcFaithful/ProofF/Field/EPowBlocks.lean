/-
  Rv64mcFaithful.ProofF.Field.EPowBlocks

  **`E::square` as `E::pow` inlines it**: `Model.eSquare` in the words the faithful image's `pow` computes. The
  compiler spreads each 32-bit half of a limb with its last mask (`0x5555…`) left out (`sprU`), masks the two limbs'
  spreads once after their sum, and, knowing which bits of a spread are clear, drops the high word's `>>> 63` term,
  replaces a `^^^` of disjoint terms by `|||`, and masks a shifted spread by `0xaaaa…` (a constant it loads). The
  identities on bits that this needs are proved bit by bit (`BitVec.eq_of_getLsbD_eq`, the literals' bits by
  `simp`).

  ## Main definitions

  * `sprU`: `spread`'s steps on a 32-bit half held in a word, without the last mask

  ## Main results

  * `lo_spread`, `hi_spread`: `Model.spread`'s words through `sprU`
  * `eSquare_fst`, `eSquare_snd`: `Model.eSquare`'s limbs in the code's form
-/

import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mc.Model.Extra.Field


namespace Rv64mc.ProofF.Field.EPowBlocks

open Rv64mc.Spec.Field Rv64mc.ProofF.Shared

/-- **`spread`'s steps on a 32-bit half held in a word**, without the last mask `0x5555…`. -/
def sprU (x : BitVec 64) : BitVec 64 :=
  let x := (x <<< 16 ||| x) &&& 0x0000ffff0000ffff#64
  let x := (x <<< 8 ||| x) &&& 0x00ff00ff00ff00ff#64
  let x := (x <<< 4 ||| x) &&& 0x0f0f0f0f0f0f0f0f#64
  let x := (x <<< 2 ||| x) &&& 0x3333333333333333#64
  x <<< 1 ||| x

theorem lo_start (a : BitVec 64) : (a <<< 16 ||| a <<< 48 >>> 48) &&& 0x0000FFFF0000FFFF#64 =
    ((a &&& 0xffffffff#64) <<< 16 ||| (a &&& 0xffffffff#64)) &&& 0x0000ffff0000ffff#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

theorem hi_start (a : BitVec 64) : (a >>> 32 <<< 16 ||| a >>> 32) &&& 0x0000FFFF0000FFFF#64 =
    ((a >>> 32 &&& 0xffffffff#64) <<< 16 ||| (a >>> 32 &&& 0xffffffff#64)) &&& 0x0000ffff0000ffff#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

/-- **`spread`'s low word** through `sprU`. -/
theorem lo_spread (a : BitVec 64) :
    lo128 (Model.spread a) = sprU (a &&& 0xffffffff#64) &&& 0x5555555555555555#64 := by
  rw [Model.lo128_spread, lo_start]
  rfl

/-- **`spread`'s high word** through `sprU`. -/
theorem hi_spread (a : BitVec 64) :
    hi128 (Model.spread a) = sprU (a >>> 32 &&& 0xffffffff#64) &&& 0x5555555555555555#64 := by
  rw [Model.hi128_spread, hi_start]
  rfl

theorem and_xor_and (x y z : BitVec 64) : (x &&& z) ^^^ (y &&& z) = (x ^^^ y) &&& z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

theorem shr63_m5 (x : BitVec 64) : (x &&& 0x5555555555555555#64) >>> 63 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (show i = 0 ∨ 1 ≤ i by omega) with h | h
  · subst h; simp
  · simp [BitVec.getLsbD_of_ge (x &&& 0x5555555555555555#64) (63 + i) (by omega)]

/-- An even-bit word's two shifts of the spill have disjoint bits. -/
theorem or_even (x : BitVec 64) :
    (x &&& 0x5555555555555555#64) >>> 61 ||| (x &&& 0x5555555555555555#64) >>> 60 =
      (x &&& 0x5555555555555555#64) >>> 61 ^^^ (x &&& 0x5555555555555555#64) >>> 60 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (show i < 4 ∨ 4 ≤ i by omega) with h | h
  · interval_cases i <;> simp
  · simp [BitVec.getLsbD_of_ge (x &&& 0x5555555555555555#64) (61 + i) (by omega),
      BitVec.getLsbD_of_ge (x &&& 0x5555555555555555#64) (60 + i) (by omega)]

theorem shl1_m5 (x : BitVec 64) :
    (x &&& 0x5555555555555555#64) <<< 1 = x <<< 1 &&& 0xaaaaaaaaaaaaaaaa#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

/-- The spill of a shifted spread, as the code computes it. -/
theorem spill_odd (x : BitVec 64) :
    (x <<< 1 >>> 63 ^^^ (x <<< 1 &&& 0xaaaaaaaaaaaaaaaa#64) >>> 61) |||
        (x <<< 1 &&& 0xaaaaaaaaaaaaaaaa#64) >>> 60 =
      (x <<< 1 &&& 0xaaaaaaaaaaaaaaaa#64) >>> 63 ^^^ (x <<< 1 &&& 0xaaaaaaaaaaaaaaaa#64) >>> 61 ^^^
        (x <<< 1 &&& 0xaaaaaaaaaaaaaaaa#64) >>> 60 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (show i < 4 ∨ 4 ≤ i by omega) with h | h
  · interval_cases i <;> simp
  · simp [BitVec.getLsbD_of_ge (x <<< 1) (63 + i) (by omega),
      BitVec.getLsbD_of_ge (x <<< 1 &&& 0xaaaaaaaaaaaaaaaa#64) (61 + i) (by omega),
      BitVec.getLsbD_of_ge (x <<< 1 &&& 0xaaaaaaaaaaaaaaaa#64) (60 + i) (by omega)]

/-- **`Model.eSquare`'s first limb** as `E::pow` computes it. -/
theorem eSquare_fst (b : Model.Limbs) : (Model.eSquare b).1 =
    let H := (sprU (b.1 >>> 32 &&& 0xffffffff#64) ^^^ sprU (b.2 >>> 32 &&& 0xffffffff#64)) &&&
      0x5555555555555555#64
    let L := (sprU (b.1 &&& 0xffffffff#64) ^^^ sprU (b.2 &&& 0xffffffff#64)) &&& 0x5555555555555555#64
    let v := H ^^^ (H >>> 61 ||| H >>> 60)
    L ^^^ v ^^^ v <<< 1 ^^^ v <<< 3 ^^^ v <<< 4 := by
  simp only [Model.eSquare, reduce_eq_reduce64, lo128_xor, hi128_xor, lo_spread, hi_spread, and_xor_and,
    reduce64, shr63_m5, BitVec.zero_xor, or_even]

/-- **`Model.eSquare`'s second limb** as `E::pow` computes it. -/
theorem eSquare_snd (b : Model.Limbs) : (Model.eSquare b).2 =
    let U := sprU (b.2 >>> 32 &&& 0xffffffff#64)
    let H := U <<< 1 &&& 0xaaaaaaaaaaaaaaaa#64
    let L := sprU (b.2 &&& 0xffffffff#64) <<< 1 &&& 0xaaaaaaaaaaaaaaaa#64
    let v := (U <<< 1 >>> 63 ^^^ H >>> 61 ||| H >>> 60) ^^^ H
    L ^^^ v ^^^ v <<< 1 ^^^ v <<< 3 ^^^ v <<< 4 := by
  simp only [Model.eSquare, reduce_eq_reduce64, lo128_shl1, hi128_shl1, lo_spread, hi_spread, shr63_m5,
    BitVec.or_zero, shl1_m5, reduce64, spill_odd, BitVec.shiftLeft_xor_distrib]
  ac_rfl

end Rv64mc.ProofF.Field.EPowBlocks
