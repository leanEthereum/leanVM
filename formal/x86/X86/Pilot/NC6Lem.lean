module

public import X86.Pilot.NC6Kit

/-!
# `New_call_6`: conditions and register values
-/

namespace X86.Pilot.NC6Model

open X86.Sym X86.Cfg

@[expose] public section

/-- `JAE` on `x < y`: taken iff `y ≤ x`. -/
theorem nult [Labels] {E : Env} {x y : Sym} {b : Bool} (h : (SBool.not (.cmp .ult .W64 x y)).eval E = b) :
    b = true ↔ (y.eval E).toNat ≤ (x.eval E).toNat := by
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at h
  rw [← h]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem shl_and {x : BitVec 64} {i c : Nat} (hc : c < 2 ^ i) : x <<< i &&& BitVec.ofNat 64 c = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases h : b < i
  · simp [h]
  · have : c.testBit b = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [this]

/-- `(i << 4) | 8`, the offset of `eq[i]`'s second word. -/
theorem r13_eval (i : Nat) :
    BinOp.apply .or .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (16 * i + 8) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
    ← BitVec.add_eq_or_of_and_eq_zero _ _ (shl_and (by decide))]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

end

end X86.Pilot.NC6Model
