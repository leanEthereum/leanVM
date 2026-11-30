module

public import X86.Pilot.SOCModel
public import X86.Pilot.MsoDefs

/-!
# `stack_open::commit`: `whir::commit`'s assertions as the binary tests them

The lanes' count is `stack.len() >> (log_n - 6)` (`shrx`), checked by shifting back (`shlx`) and by `n_lanes - 1 < 64`;
`commit_words`' `log_domain` is `log_inv_rate + (log_n - 6)`.
-/

namespace X86.Pilot.SOCArith

open X86 X86.Sym X86.Pilot.SOCModel

@[expose] public section

/-- The shift count `log_n - 6`. -/
def cntS : Sym := .bin .add .W64 (.reg .r8) (.lit 18446744073709551610)
/-- `stack.len() >> (log_n - 6)`. -/
def shrS : Sym := .bin .shr .W64 (.reg .rcx) cntS
/-- Shifted back. -/
def shlS : Sym := .bin .shl .W64 shrS cntS

section
variable [Labels] {m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}

theorem reg_eval (r : Reg64) : (Sym.reg r).eval (Env.ofMachine m R vars ret) = m.regs.get64 r := rfl
omit [Labels] in
theorem env_regs (r : Reg64) : (Env.ofMachine m R vars ret).regs r = m.regs.get64 r := rfl

theorem cnt_eval (h7 : 7 ≤ lnOf m) :
    cntS.eval (Env.ofMachine m R vars ret) = BitVec.ofNat 64 (lnOf m - 6) := by
  have hl : (m.regs.get64 .r8).toNat = lnOf m := rfl
  have l6 : (BitVec.ofNat 64 18446744073709551610).toNat = 18446744073709551610 := rfl
  have hlt := (m.regs.get64 .r8).isLt
  rw [hl] at hlt
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .add .W64 (m.regs.get64 .r8) (BitVec.ofNat 64 18446744073709551610)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_add, l6, hl, BitVec.toNat_ofNat]
  omega

theorem shr_eval (h7 : 7 ≤ lnOf m) (h40 : lnOf m ≤ 40) :
    shrS.eval (Env.ofMachine m R vars ret) = BitVec.ofNat 64 (nLanes m) := by
  have hc : (m.regs.get64 .rcx).toNat = stN m := rfl
  have hs : shiftCount .W64 (BitVec.ofNat 64 (lnOf m - 6)) = lnOf m - 6 := by
    rw [Mso.shiftCount_W64, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [shrS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [cnt_eval h7, hs, env_regs, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, hc, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  unfold nLanes
  have := (m.regs.get64 .rcx).isLt
  rw [hc] at this
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this)).symm

theorem shl_eval (h7 : 7 ≤ lnOf m) (h40 : lnOf m ≤ 40) (hl : stN m = nLanes m * 2 ^ (lnOf m - 6)) :
    shlS.eval (Env.ofMachine m R vars ret) = m.regs.get64 .rcx := by
  have hc : (m.regs.get64 .rcx).toNat = stN m := rfl
  have hs : shiftCount .W64 (BitVec.ofNat 64 (lnOf m - 6)) = lnOf m - 6 := by
    rw [Mso.shiftCount_W64, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [shlS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [cnt_eval h7, hs, BitVec.toNat_shiftLeft]
  rw [shr_eval h7 h40, BitVec.toNat_ofNat, hc, Nat.shiftLeft_eq]
  have := (m.regs.get64 .rcx).isLt
  rw [hc] at this
  have h1 : nLanes m < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this
  rw [Nat.mod_eq_of_lt h1, ← hl, Nat.mod_eq_of_lt this]

/-- The shift-back test passes. -/
theorem shl_cond (h7 : 7 ≤ lnOf m) (h40 : lnOf m ≤ 40) (hl : stN m = nLanes m * 2 ^ (lnOf m - 6)) :
    (SBool.not (SBool.cmp .eq .W64 (.reg .rcx) shlS)).eval (Env.ofMachine m R vars ret) = false := by
  simp only [SBool.eval, CmpOp.apply, low_W64, shl_eval h7 h40 hl, reg_eval, beq_self_eq_true, Bool.not_true]

omit [Labels] in
/-- `x - 1` as the binary adds `-1`. -/
theorem m1_toNat {x : BitVec 64} (h : 1 ≤ x.toNat) :
    (x + BitVec.ofNat 64 18446744073709551615).toNat = x.toNat - 1 := by
  have l1 : (BitVec.ofNat 64 18446744073709551615).toNat = 18446744073709551615 := rfl
  have hx : x.toNat < 18446744073709551616 := x.isLt
  rw [BitVec.toNat_add, l1]
  show (x.toNat + 18446744073709551615) % 18446744073709551616 = _
  have e : x.toNat + 18446744073709551615 = (x.toNat - 1) + 18446744073709551616 := by omega
  rw [e, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- The lanes' test passes. -/
theorem lanes_cond (h7 : 7 ≤ lnOf m) (h40 : lnOf m ≤ 40) (h1 : 1 ≤ nLanes m) (h64 : nLanes m ≤ 64) :
    (SBool.not (SBool.cmp .ult .W64 (.bin .add .W64 shrS (.lit 18446744073709551615)) (.lit 64))).eval
      (Env.ofMachine m R vars ret) = false := by
  have e := shr_eval (R := R) (vars := vars) (ret := ret) h7 h40
  have hn : (BitVec.ofNat 64 (nLanes m)).toNat = nLanes m := by rw [BitVec.toNat_ofNat]; omega
  have hm := m1_toNat (x := BitVec.ofNat 64 (nLanes m)) (by omega)
  rw [hn] at hm
  have l64 : (BitVec.ofNat 64 64).toNat = 64 := rfl
  show (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (shrS.eval (Env.ofMachine m R vars ret))
    (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 64))) = false
  rw [e]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, Bool.not_eq_false', BitVec.ult, decide_eq_true_eq]
  rw [hm, l64]
  omega

/-- `log_n < 7` fails. -/
theorem ult7_cond (h7 : 7 ≤ lnOf m) :
    (SBool.cmp .ult .W64 (.reg .r8) (.lit 7)).eval (Env.ofMachine m R vars ret) = false := by
  have hl : (m.regs.get64 .r8).toNat = lnOf m := rfl
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, env_regs, BitVec.ult, BitVec.toNat_ofNat, hl,
    decide_eq_false_iff_not, Width.bits, Nat.reducePow, Nat.reduceMod]
  omega

/-- `log_inv_rate == 0` fails. -/
theorem r9_cond (h1 : 1 ≤ rtOf m) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r9) (.reg .r9)) (.lit 0)).eval (Env.ofMachine m R vars ret) =
      false := by
  have hr : (m.regs.get64 .r9).toNat = rtOf m := rfl
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, env_regs, BitVec.and_self,
    beq_eq_false_iff_ne, ne_eq]
  intro h
  have := congrArg BitVec.toNat h
  rw [hr] at this
  simp only [BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.zero_mod] at this
  omega

/-- `log_domain = log_inv_rate + (log_n - 6)`. -/
theorem ld_eval (h7 : 7 ≤ lnOf m) :
    (Sym.bin .add .W64 (.reg .r9) cntS).eval (Env.ofMachine m R vars ret) =
      BitVec.ofNat 64 (lnOf m - 6 + rtOf m) := by
  have hr : (m.regs.get64 .r9).toNat = rtOf m := rfl
  show BinOp.apply .add .W64 (m.regs.get64 .r9) (cntS.eval (Env.ofMachine m R vars ret)) = _
  rw [cnt_eval h7]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_add, hr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end

end

end X86.Pilot.SOCArith
