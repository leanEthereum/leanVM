module

public import X86.Pilot.ProjVal

/-!
# `Terms::project`: `div_ceil` and the counts' bounds

`cdS_eval` (the binary's `q + (r != 0)`), `cdiv_qr` (that is `div_ceil`), the counts below `2 ^ 64` (`nB_lt`,
`tpb_le`, `per_le`, `nR_le`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Pilot.ProjWalks
open X86.Cfg (eqN andZ)

@[expose] public section

theorem cdiv_qr (a : Nat) {b : Nat} (hb : 0 < b) : a / b + (if a % b = 0 then 0 else 1) = cdiv a b := by
  unfold cdiv
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a hb
  generalize a / b = q at h1 ⊢
  generalize a % b = r at h1 h2 ⊢
  subst h1
  split
  · rename_i hr
    subst hr
    rw [Nat.add_zero, Nat.add_zero, show b * q + b - 1 = (b - 1) + b * q by omega, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · rw [show b * q + r + b - 1 = (r - 1) + b * (q + 1) by rw [Nat.mul_succ]; omega, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem cdiv_le {a b : Nat} (hb : 0 < b) : cdiv a b ≤ a := by
  unfold cdiv
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))
  · refine Nat.div_le_of_le_mul ?_
    have h1 : a - 1 ≤ b * (a - 1) := Nat.le_mul_of_pos_left _ hb
    have e : b * a = b * (a - 1) + b := by rw [← Nat.mul_succ, show (a - 1).succ = a by omega]
    rw [e]
    omega

theorem nB_lt (m : MachineData) : nB m < 2 ^ 64 :=
  Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))

theorem tpb_le (m : MachineData) : tpb m ≤ 128 := cdiv_le (by omega)
theorem per_le (m : MachineData) : per m ≤ nB m := cdiv_le (tpb_pos m)
theorem nR_le (m : MachineData) : nR m ≤ nB m := cdiv_le (per_pos m)

variable [Labels]

/-- The binary's `div_ceil` after a division: the quotient plus one for a nonzero remainder. -/
theorem cdS_eval {E : Env} {a b : Nat} (ha : a < 2 ^ 64) (hb : 0 < b)
    (hq : E.regs .rax = BitVec.ofNat 64 (a / b)) (hr : E.regs .rdx = BitVec.ofNat 64 (a % b)) :
    cdS.eval E = BitVec.ofNat 64 (cdiv a b) := by
  have e : cdS.eval E = BinOp.apply .add .W64 (E.regs .rax) (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
      (if !(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rdx) (E.regs .rdx)) (BitVec.ofNat 64 0)) then
        BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) := rfl
  have hm : a % b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha
  rw [e, hq, hr, andZ, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, ← cdiv_qr a hb]
  by_cases h0 : a % b = 0
  · rw [h0]
    simp only [Nat.zero_mod, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    show BinOp.apply .add .W64 _ (BitVec.ofNat 64 0) = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_zero]
  · have : decide (a % b = 0 % 2 ^ 64) = false := by simp only [Nat.zero_mod, decide_eq_false_iff_not]; exact h0
    rw [this]
    simp only [Bool.not_false, ↓reduceIte, h0]
    show BinOp.apply .add .W64 _ (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.ofNat_add _ _).symm

end

end X86.Pilot.Proj
