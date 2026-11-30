module

public import X86.Pilot.ProjKit

/-!
# `Terms::project`: `n_ranges` and the tasks as the binary computes them

`nRS_eval` (`q + 1 - (r == 0)`, that is `div_ceil`), `totS_eval`, `szS_eval`.
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Pilot.ProjWalks
open X86.Cfg (ultN mulN addN)

@[expose] public section

theorem nB_le (m : MachineData) : nB m ≤ 2 ^ 63 :=
  Nat.pow_le_pow_right (by decide) (by have := Nat.mod_lt (laneV m + 58) (show 64 > 0 by decide); omega)

variable [Labels]

theorem nRS_eval {E : Env} {a b : Nat} (ha : a ≤ 2 ^ 63) (hb : 0 < b)
    (hq : E.regs .rax = BitVec.ofNat 64 (a / b)) (hr : E.regs .rdx = BitVec.ofNat 64 (a % b)) :
    nRS.eval E = BitVec.ofNat 64 (cdiv a b) := by
  have e : nRS.eval E = BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (E.regs .rax)
      (BitVec.ofNat 64 18446744073709551615)) (if CmpOp.apply .ult .W64 (E.regs .rdx) (BitVec.ofNat 64 1) then
        BitVec.ofNat 64 1 else BitVec.ofNat 64 0) := rfl
  have h1 : a / b ≤ a := Nat.div_le_self _ _
  have h2 : a % b < 2 ^ 64 := by have := Nat.mod_le a b; omega
  rw [e, hq, hr, ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, ← cdiv_qr a hb]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  by_cases h0 : a % b = 0
  · rw [h0]
    simp only [show decide (0 < 1 % 2 ^ 64) = true from rfl, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Width.bits]
    omega
  · rw [show decide (a % b < 1 % 2 ^ 64) = false by simp only [decide_eq_false_iff_not]; omega]
    simp only [Bool.false_eq_true, ↓reduceIte, h0, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
    omega

theorem totS_eval {E : Env} {n s : Nat} (hn : nRS.eval E = BitVec.ofNat 64 n)
    (hs : E.regs .r13 = BitVec.ofNat 64 s) : totS.eval E = BitVec.ofNat 64 (n * s) := by
  show BinOp.apply .mul .W64 (nRS.eval E) (E.regs .r13) = _
  rw [hn, hs, mulN]

theorem szS_eval {E : Env} {t : Nat} (ht : totS.eval E = BitVec.ofNat 64 t) :
    szS.eval E = BitVec.ofNat 64 (24 * t) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (totS.eval E) (BitVec.ofNat 64 8))
    (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (totS.eval E) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  rw [ht, mulN, mulN, addN]
  congr 1
  omega

end

end X86.Pilot.Proj
