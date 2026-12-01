/-
  Rv64mc.Proof.Field.ESumFilterW

  What the functional contracts of the filtered `E::sum` closures share: the sum over the indices `[lo, z)` that pass
  a test of the terms an index names (`fsum`, `Model.eSum` of the filtered, mapped range), its steps by one index
  (`fsum_succ`), and the bit tests the compiled loops make (`bit64_and`, a 64-bit word shifted by an index below
  `64`, masked to six bits as the code does; `bit32_and`, its `u32` form).

  ## Main definitions

  * `fsum`

  ## Main results

  * `fsum_self`, `fsum_succ`, `fsum_succ_pos`, `fsum_succ_neg`, `bit64_and`, `bit32_and`
-/

import Rv64mc.Model.KeccakGkr
import Rv64mc.Core.Repr
import Lprog.Expr

namespace Rv64mc.Proof.Field.ESumFilterW

open RiscvZkvm.Rv64 Lprog

/-- The sum over the indices in `[lo, z)` passing `f` of the terms `g` names. -/
def fsum (f : Nat → Bool) (g : Nat → Model.Limbs) (lo z : Nat) : Model.Limbs :=
  Model.eSum (((List.range' lo (z - lo)).filter f).map g)

theorem fsum_self (f : Nat → Bool) (g : Nat → Model.Limbs) (lo : Nat) : fsum f g lo lo = Model.eZero := by
  simp [fsum, Model.eSum]

/-- One more index: its term added if it passes the test. -/
theorem fsum_succ {f : Nat → Bool} {g : Nat → Model.Limbs} {lo z : Nat} (h : lo ≤ z) :
    fsum f g lo (z + 1) = if f z then Model.eAdd (fsum f g lo z) (g z) else fsum f g lo z := by
  have e : List.range' lo (z + 1 - lo) = List.range' lo (z - lo) ++ [z] := by
    rw [show z + 1 - lo = (z - lo) + 1 by omega, List.range'_concat, Nat.one_mul, show lo + (z - lo) = z by omega]
  unfold fsum Model.eSum
  rw [e, List.filter_append]
  cases hf : f z <;> simp [hf]

theorem fsum_succ_pos {f : Nat → Bool} {g : Nat → Model.Limbs} {lo z : Nat} (h : lo ≤ z) (hf : f z = true) :
    fsum f g lo (z + 1) = Model.eAdd (fsum f g lo z) (g z) := by
  simp [fsum_succ h, hf]

theorem fsum_succ_neg {f : Nat → Bool} {g : Nat → Model.Limbs} {lo z : Nat} (h : lo ≤ z) (hf : f z = false) :
    fsum f g lo (z + 1) = fsum f g lo z := by
  simp [fsum_succ h, hf]

/-- The code's bit test: a word shifted by an index below `64` masked to six bits, its low bit. -/
theorem bit64_and (c x : Word) (hx : x.toNat < 64) :
    ((c >>> (x &&& 63#64).toNat) &&& 1#64 = 0#64) ↔ Model.bit64 c x.toNat = false := by
  have hm : (x &&& 63#64).toNat = x.toNat := by
    rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hb : ((c >>> x.toNat) &&& 1#64).toNat < 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_one_is_mod]; omega
  rw [hm, Model.bit64]
  constructor
  · intro h; rw [h]; decide
  · intro h
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    apply BitVec.eq_of_toNat_eq
    have : ((c >>> x.toNat) &&& 1#64).toNat ≠ 1 := fun e => h (BitVec.eq_of_toNat_eq e)
    simp only [BitVec.toNat_ofNat]; omega


/-- A word's low bit, as its mask with `1`. -/
theorem low_and_one {w : Nat} (hw : 0 < w) (v : BitVec w) : (v &&& 1#w = 0#w) ↔ v.getLsbD 0 = false := by
  constructor
  · intro h
    have := congrArg (·.getLsbD 0) h
    simpa [BitVec.getLsbD_and, hw] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases i with _ | i
    · simp [BitVec.getLsbD_and, h]
    · simp [BitVec.getLsbD_and, BitVec.getLsbD_one]

/-- The code's bit test on a `u32`: zero-extended from its register, shifted by an index below `32` masked to five
    bits, sign-extended back, its low bit. -/
theorem bit32_and (x Y : Word) (e : BitVec 32) (he : x.setWidth 32 = e) (hY : Y.toNat < 32) :
    ((UnOp.sext .b4).eval ((UnOp.zext .b4).eval x >>> (Y &&& 31#64).toNat) &&& 1#64 = 0#64) ↔
      Model.bit32 e Y.toNat = false := by
  have hm : (Y &&& 31#64).toNat = Y.toNat := by
    rw [BitVec.toNat_and, show (31#64).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hb : Model.bit32 e Y.toNat = false ↔ (e >>> Y.toNat &&& 1#32 = 0#32) := by
    rw [Model.bit32]
    have : ((e >>> Y.toNat) &&& 1#32).toNat < 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_one_is_mod]; omega
    constructor
    · intro h
      simp only [beq_eq_false_iff_ne, ne_eq] at h
      apply BitVec.eq_of_toNat_eq
      have : ((e >>> Y.toNat) &&& 1#32).toNat ≠ 1 := fun e' => h (BitVec.eq_of_toNat_eq e')
      simp only [BitVec.toNat_ofNat]; omega
    · intro h; rw [h]; decide
  rw [hb, low_and_one (by omega), low_and_one (by omega), hm]
  simp only [UnOp.eval, Width.bits, BitVec.getLsbD_signExtend, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    ← he]
  simp [hY, show Y.toNat < 64 by omega]

end Rv64mc.Proof.Field.ESumFilterW
