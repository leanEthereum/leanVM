module

public import X86.Pilot.LayoutOfFinWalks2
public import X86.Cfg.TacKit
public import X86.Pilot.MsoDefs
import all X86.Pilot.LayoutOfFinWalks2

/-!
# `cpu::layout::layout_of`: the shape's arithmetic

`mu = max(rbx, 16)` (`muS_eval`) and `n_lanes = max(ceil(placed / 2^(mu - 6)), 1)` (`lanesS_eval`) as the walk
computes them by `shrx`, `bzhi`, `setne` and `adc`, for `rbx` at most 64; `log2_ceil` is (`log2Ceil_le`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Pilot.LayoutOfFinWalks

@[expose] public section

/-- `ceil(P / 2^s)`: the quotient, plus one for a remainder. -/
theorem ceil_div (P s : Nat) : (P + 2 ^ s - 1) / 2 ^ s = P / 2 ^ s + (if P % 2 ^ s = 0 then 0 else 1) := by
  have hN : 0 < 2 ^ s := Nat.two_pow_pos s
  generalize 2 ^ s = N at hN ⊢
  have h1 := Nat.div_add_mod P N
  have h2 := Nat.mod_lt P hN
  generalize P / N = q at h1 ⊢
  generalize P % N = r at h1 h2 ⊢
  subst h1
  split
  · rename_i hr
    subst hr
    rw [show N * q + 0 + N - 1 = (N - 1) + N * q by omega, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (by omega)]
    omega
  · rw [show N * q + r + N - 1 = (r - 1) + N * (q + 1) by rw [Nat.mul_succ]; omega, Nat.add_mul_div_left _ _ hN,
      Nat.div_eq_of_lt (by omega)]
    omega

theorem log2Ceil_le (t : BitVec 64) : (Mso.log2Ceil t).toNat ≤ 64 := by
  unfold Mso.log2Ceil
  have h := BitVec.clz_le (x := Mso.satSub1 t)
  rw [BitVec.le_def] at h
  have h64 : (BitVec.ofNat 64 64).toNat = 64 := rfl
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h64]; simpa using h), h64]
  omega

/-- The flag's and the quotient's sum, at least 1, as `cmp $1` and `adc` compute it. -/
theorem lanes_tail (q r : Nat) (hq : q < 2 ^ 63) (hr : r ≤ 1) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 q))
      (if CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 r)) (BitVec.ofNat 64 1) =
        true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 (max (q + r) 1) := by
  rw [addN, addN, ultN, lt64 (by omega), lt64 (by decide)]
  by_cases h : q + r < 1
  · simp only [h, decide_true, ite_true, addN]; congr 1; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, addN]; congr 1; omega

section
variable [Labels]

theorem muS_eval {E : Env} {L : BitVec 64} (hL : E.regs .rbx = L) :
    muS.eval E = BitVec.ofNat 64 (max L.toNat 16) := by
  show (if (!(CmpOp.apply .ult .W64 (E.regs .rbx) (BitVec.ofNat 64 17))) = true then E.regs .rbx
    else BitVec.ofNat 64 16) = _
  rw [hL, ultN, lt64 (by decide)]
  by_cases h : L.toNat < 17
  · simp only [h, decide_true, Bool.not_true]
    rw [Nat.max_eq_right (by omega)]; rfl
  · simp only [h, decide_false, Bool.not_false, ite_true]
    rw [Nat.max_eq_left (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt L.isLt]

theorem shS_eval {E : Env} {L : BitVec 64} (hL : E.regs .rbx = L) (h64 : L.toNat ≤ 64) :
    shS.eval E = BitVec.ofNat 64 (max L.toNat 16 + 58) := by
  show UnOp.apply .trunc .W32 (if (!(CmpOp.apply .ult .W64 (E.regs .rbx) (BitVec.ofNat 64 17))) = true then
    BinOp.apply .add .W64 (E.regs .rbx) (BitVec.ofNat 64 58) else
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BitVec.ofNat 64 58)) = _
  rw [hL, ultN, lt64 (by decide)]
  apply BitVec.eq_of_toNat_eq
  by_cases h : L.toNat < 17
  · simp only [h, decide_true, Bool.not_true]
    rw [Nat.max_eq_right (by omega)]; rfl
  · simp only [h, decide_false, Bool.not_false, ite_true]
    rw [Nat.max_eq_left (by omega)]
    simp only [UnOp.apply, BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat, Width.bits]
    omega

/-- **`n_lanes` as the walk computes it.** -/
theorem lanesS_eval {E : Env} {L P : BitVec 64} (hL : E.regs .rbx = L) (hP : E.load 0 32 8 = P)
    (h64 : L.toNat ≤ 64) :
    lanesS.eval E = BitVec.ofNat 64 (max ((P.toNat + 2 ^ (max L.toNat 16 - 6) - 1) / 2 ^ (max L.toNat 16 - 6)) 1) := by
  have hsh := shS_eval hL h64
  generalize hs : max L.toNat 16 - 6 = s
  have hs1 : max L.toNat 16 + 58 = s + 64 := by omega
  have hs2 : s < 64 := by omega
  rw [hs1] at hsh
  -- The quotient and the remainder.
  have hq : (qS.eval E).toNat = P.toNat / 2 ^ s := by
    show (BinOp.apply .shr .W64 (E.load 0 32 8) (shS.eval E)).toNat = _
    rw [hP, hsh]
    simp only [BinOp.apply, low_W64, ext_W64, Mso.shiftCount_W64]
    rw [lt64 (by omega), show (s + 64) % 64 = s by omega]
    show (P >>> s).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hidx : (low .W8 (BinOp.apply .and .W32 (shS.eval E) (BitVec.ofNat 64 63))).toNat = s := by
    rw [hsh]
    simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_eq_of_lt (a := s + 64) (by omega), Nat.mod_eq_of_lt (a := s + 64) (by omega),
      show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hb : (BinOp.apply .bzhi .W64 (E.load 0 32 8) (BinOp.apply .and .W32 (shS.eval E) (BitVec.ofNat 64 63))).toNat
      = P.toNat % 2 ^ s := by
    rw [bzhi_toNat _ _ (by rw [hidx]; exact hs2), hidx, hP]
  have hqb : P.toNat / 2 ^ s < 2 ^ 63 := by
    have : P.toNat < 2 ^ 64 := P.isLt
    have h2 : 2 ^ 10 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 := Nat.div_le_div_left h2 (Nat.two_pow_pos 10) (a := P.toNat)
    omega
  have hr : rS.eval E = BitVec.ofNat 64 (if P.toNat % 2 ^ s = 0 then 0 else 1) := by
    show (BitVec.ofNat 64 0).replaceLow (low .W8 (if (!(CmpOp.apply .eq .W64 (BinOp.apply .bzhi .W64 (E.load 0 32 8)
      (BinOp.apply .and .W32 (shS.eval E) (BitVec.ofNat 64 63))) (BitVec.ofNat 64 0))) = true then
      BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) = _
    rw [eqN, hb, lt64 (by decide)]
    by_cases h0 : P.toNat % 2 ^ s = 0
    · simp only [h0, decide_true, Bool.not_true]; rfl
    · simp only [h0, decide_false, Bool.not_false, ite_true]; rfl
  have hc := ceil_div P.toNat s
  have hqe : qS.eval E = BitVec.ofNat 64 (P.toNat / 2 ^ s) := BitVec.eq_of_toNat_eq (by rw [hq, lt64 (by omega)])
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (rS.eval E) (qS.eval E))
    (if CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (qS.eval E) (rS.eval E)) (BitVec.ofNat 64 1) = true then
      BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [hr, hqe, lanes_tail _ _ hqb (by split <;> omega), hc]

end

end

end X86.Pilot.LayoutOf
