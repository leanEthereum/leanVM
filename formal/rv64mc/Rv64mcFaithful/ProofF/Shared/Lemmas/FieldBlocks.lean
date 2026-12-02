/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks

  **Block lemmas for the field arithmetic the faithful image inlines** (`waves.md` section 9's fallback): Model-level
  identities over `BitVec 64` that turn the Model's 128-bit `reduce` and Karatsuba product into the 64-bit words the
  code computes, so that a value goal left by the executor closes by `simp only [field_norm …]` and `ac_rfl`.

  At O3 every caller of `clmul` inlines `reduce` and drops what it can prove zero: a product's high word has its top
  bit clear (`Model.clmul`'s high word is a right shift by one), so the `>>> 63` term of `reduce`'s spill vanishes
  from the code; `hi128_clmul_shr63` gives it, and `ushiftRight` distributed over `^^^` and `|||` exposes it.

  ## Main definitions

  * `reduce64`: `Model.reduce` on a product's two words

  ## Main results

  * `reduce_eq_reduce64`, `hi128_clmul_shr63`, `shr_shr_zero`, `eMul_eq_halves`, `eMul_eq_halves'`
  * the tactic `field_norm`
-/

import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldModel

namespace Rv64mc.ProofF.Shared

open Rv64mc.Spec.Field

/-- **`Model.reduce` on a product's low and high words.** -/
def reduce64 (l h : BitVec 64) : BitVec 64 :=
  let v := h ^^^ ((h >>> 63) ^^^ (h >>> 61) ^^^ (h >>> 60))
  l ^^^ v ^^^ (v <<< 1) ^^^ (v <<< 3) ^^^ (v <<< 4)

theorem reduce_eq_reduce64 (p : BitVec 128) : Model.reduce p = reduce64 (lo128 p) (hi128 p) := rfl

/-- **A carry-less product's high word has its top bit clear.** -/
theorem hi128_clmul_shr63 (a b : BitVec 64) : hi128 (Model.clmul a b) >>> 63 = 0#64 := by
  rw [Model.clmul, hi128_join, ← BitVec.shiftRight_add]
  exact BitVec.ushiftRight_eq_zero (by decide)

/-- Two right shifts past the width. -/
theorem shr_shr_zero (x : BitVec 64) {a b : Nat} (h : 64 ≤ a + b) : x >>> a >>> b = 0#64 := by
  rw [← BitVec.shiftRight_add]
  exact BitVec.ushiftRight_eq_zero h

/-- **`Model.eMul` on the words of its three carry-less products.** -/
theorem eMul_eq_halves (a b : Model.Limbs) : Model.eMul a b =
    (reduce64 (lo128 (Model.clmul a.1 b.1) ^^^ lo128 (Model.clmul a.2 b.2))
        (hi128 (Model.clmul a.1 b.1) ^^^ hi128 (Model.clmul a.2 b.2)),
      reduce64 (lo128 (Model.clmul (a.1 ^^^ a.2) (b.1 ^^^ b.2)) ^^^ lo128 (Model.clmul a.1 b.1) ^^^
          lo128 (Model.clmul a.2 b.2) ^^^ lo128 (Model.clmul a.2 b.2) <<< 1)
        (hi128 (Model.clmul (a.1 ^^^ a.2) (b.1 ^^^ b.2)) ^^^ hi128 (Model.clmul a.1 b.1) ^^^
          hi128 (Model.clmul a.2 b.2) ^^^
            (hi128 (Model.clmul a.2 b.2) <<< 1 ||| lo128 (Model.clmul a.2 b.2) >>> 63))) := by
  simp only [Model.eMul, reduce_eq_reduce64, lo128_xor, hi128_xor, lo128_shl1, hi128_shl1]

/-- **`Model.eMul` with its middle product's operands summed the other way round**, as `pow` computes them. -/
theorem eMul_eq_halves' (a b : Model.Limbs) : Model.eMul a b =
    (reduce64 (lo128 (Model.clmul a.1 b.1) ^^^ lo128 (Model.clmul a.2 b.2))
        (hi128 (Model.clmul a.1 b.1) ^^^ hi128 (Model.clmul a.2 b.2)),
      reduce64 (lo128 (Model.clmul (a.2 ^^^ a.1) (b.2 ^^^ b.1)) ^^^ lo128 (Model.clmul a.1 b.1) ^^^
          lo128 (Model.clmul a.2 b.2) ^^^ lo128 (Model.clmul a.2 b.2) <<< 1)
        (hi128 (Model.clmul (a.2 ^^^ a.1) (b.2 ^^^ b.1)) ^^^ hi128 (Model.clmul a.1 b.1) ^^^
          hi128 (Model.clmul a.2 b.2) ^^^
            (hi128 (Model.clmul a.2 b.2) <<< 1 ||| lo128 (Model.clmul a.2 b.2) >>> 63))) := by
  rw [eMul_eq_halves, BitVec.xor_comm a.2, BitVec.xor_comm b.2]

/-- **`field_norm`**: `reduce64` unfolded, the shifts distributed over `^^^` and `|||`, the terms that are zero
(a product's high word's top bit, two right shifts past the width) dropped; then `ac_rfl` compares the code's value
with the Model's. -/
macro "field_norm" : tactic => `(tactic| (
  set_option linter.unusedSimpArgs false in
  simp only [reduce64, BitVec.ushiftRight_xor_distrib, BitVec.ushiftRight_or_distrib, BitVec.shiftLeft_xor_distrib,
    BitVec.shiftLeft_or_distrib, hi128_clmul_shr63, shr_shr_zero _ (show 64 ≤ 63 + 63 by decide),
    shr_shr_zero _ (show 64 ≤ 63 + 61 by decide), shr_shr_zero _ (show 64 ≤ 63 + 60 by decide),
    BitVec.xor_zero, BitVec.zero_xor, BitVec.zero_shiftLeft, BitVec.or_zero, BitVec.zero_or]))

end Rv64mc.ProofF.Shared

/-- info: 'Rv64mc.ProofF.Shared.hi128_clmul_shr63' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.hi128_clmul_shr63

/-- info: 'Rv64mc.ProofF.Shared.eMul_eq_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.eMul_eq_halves

/-- info: 'Rv64mc.ProofF.Shared.eMul_eq_halves'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.eMul_eq_halves'
