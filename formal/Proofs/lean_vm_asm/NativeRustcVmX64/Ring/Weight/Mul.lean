module

import Mathlib.Tactic.FinCases
public import NativeRustcVmX64.Ring.Weight.Basic
public meta import NativeRustcVmX64.Ring.Weight.Exec
public meta import NativeRustcVmX64.Ring.Weight.Basic

namespace NativeRustcVmX64.Ring.Weight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Arrays hiding after after_eq
open NativeRustcVmX64.Ring.LeafFrame NativeRustcVmX64.Vm.RingWeight NativeVm.Model
open NativeRustcVm (EWAt ewOf)
open NativeRustcVm.Transcript (off off_add off_zero)

public section

set_option linter.concreteInstances false

abbrev mulGuard (j : Nat) := (32 ≤ j ∧ j < 88) ∨ (128 ≤ j ∧ j < 168) ∨ (192 ≤ j ∧ j < 1056)

structure MulInv (m : MachineData) (n i : Nat) (s : MachineData) : Prop where
  frame : Ctx m 8 s
  lt : i < mn m
  prev : localEW m s 8 (part m n i)
  powers : PowAt m s (P m n)
  r14 : reg s .r14 = power m i
  r12 : reg s .r12 = off (qPtr m) (24 * i)
  rbp : reg s .rbp = off (fb m) 8
  rbx : reg s .rbx = off (fb m) 88
  r15 : reg s .r15 = off (fb m) 168
  r13 : reg s .r13 = BitVec.ofNat 64 (mn m - i)

private abbrev xor (a b : Sym) : Sym := .bin .xor .W64 a b
private abbrev inc (r : Reg64) : Sym := .bin .add .W64 (.lit 24) (.reg r)
private abbrev dec : Sym := .bin .sub .W64 (.reg .r13) (.lit 1)
private abbrev backExit : Exit := .cond (.not (.cmp .eq .W64 dec (.lit 0))) label_8

private theorem calls (i : Fin 36) :
    let U := after b14 (mulWin i)
    exec b14 (mulWin i) = some (U, .call mulLabel) ∧ MidOk F 0 slots U = true ∧
      Writes U (fun o n ↦ o + n ≤ 8 ∨ 88 ≤ o ∧ o + n ≤ 128 ∨ 168 ≤ o ∧ o + n ≤ 192) ∧
      Stores U 0 88 (.load 0 8 8) (.load 0 16 8) (.load 0 24 8) ∧
      Stores U 0 168 (xor (xor (.load 0 (powerOff i) 8) (.load 1 0 8)) (.lit 1))
        (xor (.load 1 8 8) (.load 0 (powerOff i + 8) 8)) (xor (.load 1 16 8) (.load 0 (powerOff i + 16) 8)) ∧
      U.reg .rdi = some (ptr 8) ∧ U.reg .rsi = some (ptr 88) ∧ U.reg .rdx = some (ptr 168) ∧
      U.reg .r14 = some (ptr (powerOff i)) ∧ U.reg .r12 = some (.ptr 1 0) ∧ U.reg .rbp = some (ptr 8) ∧
      U.reg .rbx = some (ptr 88) ∧ U.reg .r15 = some (ptr 168) ∧ U.reg .r13 = some (.reg .r13) := by
  fin_cases i <;> simp only [Writes, Stores, xor] <;> repeat' first | native_decide | constructor

private theorem backs :
    let U := after b15 stk
    exec b15 stk = some (U, backExit) ∧ MidOk F 8 slots U = true ∧ U.mem = [] ∧
      U.reg .r12 = some (inc .r12) ∧ U.reg .r14 = some (inc .r14) ∧ U.reg .r13 = some dec ∧
      U.reg .rbp = some (.reg .rbp) ∧ U.reg .rbx = some (.reg .rbx) ∧ U.reg .r15 = some (.reg .r15) := by
  native_decide

variable [Host] {m : MachineData} {k : Nat}

private theorem turn (hp : Placed code k) (h : RingWeightPre m)
    (hmul : Spec (Labels.label mulLabel) EWMulPre EWMulPost) {n i : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b14Offset)) (hI : MulInv m n i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Keeps m s.data s'.data mulGuard ∧
      reg s'.data .rbx = reg s.data .rbx ∧ reg s'.data .rbp = reg s.data .rbp ∧ reg s'.data .r15 = reg s.data .r15 ∧
      ((s'.pc = Host.addrOf (k + b16Offset) ∧ Ctx m 8 s'.data ∧ localEW m s'.data 8 (term m n) ∧ PowAt m s'.data (P m n)) ∨
        (s'.pc = Host.addrOf (k + b14Offset) ∧ MulInv m n (i + 1) s'.data))) s := by
  have hn := h.2.1
  have hi := hI.lt
  have hr : i < nR m := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hq : i < nQ m := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have hrBound : mn m ≤ 36 := (Nat.min_le_left _ _).trans hn
  let j : Fin 36 := ⟨i, by omega⟩
  let q := off (qPtr m) (24 * i)
  let ret := (Host.addrOf (k + b14Offset + b14.length)).toBitVec
  let env := E m s.data [(q, 24)] ret
  have wf0 : env.WF := wfWin h hI.frame h.2.2.2.1.1 h.2.2.2.1.2
    (show 24 * i + 24 ≤ 24 * nQ m by omega) (by native_decide)
  have hm0 : Match env (mulWin i) s.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.frame.frame.rsp_eval, hI.r14, known_ptr rfl hI.r12,
      hI.rbp, hI.rbx, hI.r15, trivial⟩ trivial trivial trivial
  obtain ⟨run, hmid, hw, hprev, hfactor, hdi, hsi, hdx, hr14, hr12, hbp, hbx, hr15, hr13⟩ := calls j
  refine exec_at (placed hp b14_in_code) run wf0 (fun _ _ ↦ rfl) hpc hm0 fun st hm pc ↦ ?_
  have hc := blockLow h hI.frame wf0 hm hmid fun w hw' ↦ ⟨(hw w hw').1, by have := (hw w hw').2; omega⟩
  have rsp := hc.frame.sp.trans (off_zero _)
  have hd : reg st.data .rdi = off (fb m) 8 := hm.regs _ _ hdi
  have hs : reg st.data .rsi = off (fb m) 88 := hm.regs _ _ hsi
  have hx : reg st.data .rdx = off (fb m) 168 := hm.regs _ _ hdx
  have hpre : EWMulPre st.data := by
    unfold EWMulPre; rw [hd, hs, hx]
    exact ⟨stackOk_callee h.1 hc.frame.kept rsp mulLe,
      argEW (localArg h.1 mulLe hc.frame (by native_decide) (by native_decide)),
      argEW (localArg h.1 mulLe hc.frame (by native_decide) (by native_decide)),
      argEW (localArg h.1 mulLe hc.frame (by native_decide) (by native_decide))⟩
  have hk0 := keepsBlock h wf0 hm (p := mulGuard) (fun _ h ↦ by omega)
    (fun w hw' ↦ ⟨(hw w hw').1, fun _ hj ↦ by have := (hw w hw').2; omega⟩)
  have hv := ewLoad (r := 0) (o := 8) (rs := [(q, 24)]) (ret := ret) hI.prev
  have hpv := ewLoad (r := 0) (o := powerOff i) (rs := [(q, 24)]) (ret := ret) (hI.powers.atCell i hr)
  have hqv := ewLoad (r := 1) (o := 0) (rs := [(q, 24)]) (ret := ret)
    (show EWAt s.data.dmem (off (env.base 1) 0) (Q m i) by
      rw [off_zero]; exact inputEW h hI.frame h.2.2.2.1.1 h.2.2.2.1.2 hq)
  have ha : localEW m st.data 88 (part m n i) := by
    have vv := stored hm (by decide : 88 + 24 ≤ 1112) hprev
    simpa only [eval_load, hv.1, hv.2.1, hv.2.2, ewArg, UInt64.ofBitVec_toBitVec] using vv
  change Stores (after b14 (mulWin i)) 0 168 (xor (xor (.load 0 (powerOff i) 8) (.load 1 0 8)) (.lit 1))
    (xor (.load 1 8 8) (.load 0 (powerOff i + 8) 8)) (xor (.load 1 16 8) (.load 0 (powerOff i + 16) 8)) at hfactor
  have hb : localEW m st.data 168 (1 + P m n i + Q m i) := by
    have vv := stored hm (by decide : 168 + 24 ≤ 1112) hfactor
    simp only [xor, eval_xor, eval_load, hpv.1, hpv.2.1, hpv.2.2, hqv.1, hqv.2.1,
      hqv.2.2, eval_lit] at vv
    rw [ewArg_xor_lo, BitVec.xor_comm (Q m i).c1.toBitVec, BitVec.xor_comm (Q m i).c2.toBitVec, ewArg_xor] at vv
    have assoc (a b c : EW) : a + (b + c) = (a + b) + c := by
      change (⟨a.c0 ^^^ (b.c0 ^^^ c.c0), a.c1 ^^^ (b.c1 ^^^ c.c1), a.c2 ^^^ (b.c2 ^^^ c.c2)⟩ : EW) =
        ⟨(a.c0 ^^^ b.c0) ^^^ c.c0, (a.c1 ^^^ b.c1) ^^^ c.c1, (a.c2 ^^^ b.c2) ^^^ c.c2⟩
      rw [UInt64.xor_assoc, UInt64.xor_assoc, UInt64.xor_assoc]
    rw [show ewArg 1#64 0#64 0#64 = 1 from rfl, assoc] at vv
    simpa only [ewArg, UInt64.ofBitVec_toBitVec] using vv
  refine call_then pc hmul hpre fun st' pc' rsp' ⟨hv', hso, hsv⟩ ↦ ?_
  rw [hd, hs, hx, NativeRustcVm.ewOf_of_ewAt ha, NativeRustcVm.ewOf_of_ewAt hb] at hv'
  change localEW m st'.data 8 (part m n i * (1 + P m n i + Q m i)) at hv'
  rw [← partNext m n hi] at hv'
  rw [hd] at hso
  have hArea := (localArea (W := fun _ ↦ False) h.1 frameLe (L := 1056) (o := 8) (n := 24)
    (by native_decide) (by native_decide)).union (calleeArea h.1 mulLe rsp)
  have hc' := hc.call hArea (by native_decide) hsv rsp' hso slotsBounds
  have hk1 := keepsCall h mulLe rsp (by native_decide) hso (p := mulGuard) (fun _ h ↦ by omega) (fun _ h ↦ by omega)
  have h12 : reg st'.data .r12 = q :=
    (hsv.1 .r12 rfl).trans ((hm.regs _ _ hr12).trans (by change q + BitVec.ofInt 64 0 = q; simp))
  have h14 : reg st'.data .r14 = power m i := (hsv.1 .r14 rfl).trans (hm.regs _ _ hr14)
  have h13 : reg st'.data .r13 = BitVec.ofNat 64 (mn m - i) :=
    (hsv.1 .r13 rfl).trans ((hm.regs _ _ hr13).trans hI.r13)
  have wf1 := wfBare (ret := 0) h hc'
  obtain ⟨run1, mid1, empty, inc12, inc14, hdec, bp1, bx1, r15_1⟩ := backs
  refine exec_at (placed hp b15_in_code) run1 wf1 nofun
    (pc'.trans (congrArg Host.addrOf (by rw [Nat.add_assoc]; rfl))) (stkMatch hc') fun fin hmf pcf ↦ ?_
  have hcf := blockLow h hc' wf1 hmf mid1 (by unfold Writes; rw [empty]; simp)
  have hk2 := keepsBlock h wf1 hmf (p := fun j ↦ j < 1112) (fun _ h ↦ h) (by rw [empty]; simp)
  have hK : Keeps m s.data fin.data mulGuard := fun j hj ↦ (hk2 _ (by omega)).trans ((hk1 _ hj).trans (hk0 _ hj))
  have hP : PowAt m fin.data (P m n) := ⟨fun i hi ↦ keepEW (hI.powers.atCell i hi)
    (fun a hlo hhi ↦ hK _ (.inr (.inr ⟨by unfold powerOff at hlo; omega,
      by change nR m ≤ 36 at hn; unfold powerOff at hhi; omega⟩)))⟩
  have hz : localEW m fin.data 8 (part m n (i + 1)) := keepEW hv' fun _ _ _ ↦ hk2 _ (by omega)
  have hbxf : reg fin.data .rbx = reg s.data .rbx :=
    (hmf.regs .rbx _ bx1).trans ((hsv.1 .rbx rfl).trans ((hm.regs _ _ hbx).trans hI.rbx.symm))
  have hbpf : reg fin.data .rbp = reg s.data .rbp :=
    (hmf.regs .rbp _ bp1).trans ((hsv.1 .rbp rfl).trans ((hm.regs _ _ hbp).trans hI.rbp.symm))
  have h15f : reg fin.data .r15 = reg s.data .r15 :=
    (hmf.regs .r15 _ r15_1).trans ((hsv.1 .r15 rfl).trans ((hm.regs _ _ hr15).trans hI.r15.symm))
  have dec_eq : dec.eval (E m st'.data [] 0) = BitVec.ofNat 64 (mn m - (i + 1)) := by
    change reg st'.data .r13 - 1#64 = _
    rw [h13, BitVec.sub_eq_add_neg, show -(1#64) = BitVec.ofNat 64 18446744073709551615 from rfl, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  simp only [PcOk] at pcf
  rw [eval_not, eval_cmp_eq, dec_eq, eval_lit, ofNat_beq (by omega) (by native_decide)] at pcf
  obtain ⟨yes, no⟩ := pc_cond pcf
  by_cases last : i + 1 = mn m
  · rw [termPart, ← last]
    exact .done _ ⟨hK, hbxf, hbpf, h15f, .inl ⟨(no (by simp [last])).trans (congrArg Host.addrOf (by rw [Nat.add_assoc]; rfl)), hcf, hz, hP⟩⟩
  · have nz : mn m - (i + 1) ≠ 0 := by omega
    have stride12 : (inc .r12).eval (E m st'.data [] 0) = off (qPtr m) (24 * (i + 1)) := by
      change 24#64 + reg st'.data .r12 = _
      rw [h12, BitVec.add_comm]
      change off (qPtr m) (24*i) + BitVec.ofNat 64 24 = _
      rw [off_add, Nat.mul_succ]
    have stride14 : (inc .r14).eval (E m st'.data [] 0) = power m (i + 1) := by
      change 24#64 + reg st'.data .r14 = _
      rw [h14, BitVec.add_comm]
      change off (fb m) (powerOff i) + BitVec.ofNat 64 24 = off (fb m) (powerOff (i+1))
      rw [off_add]
      congr 1
    exact .done _ ⟨hK, hbxf, hbpf, h15f, .inr ⟨(yes (by simp [nz])).trans (hp.label label_8_at), hcf, by omega, hz,
      hP, (hmf.regs _ _ inc14).trans stride14, (hmf.regs _ _ inc12).trans stride12,
      hbpf.trans hI.rbp, hbxf.trans hI.rbx, h15f.trans hI.r15, (hmf.regs _ _ hdec).trans dec_eq⟩⟩

/-- The nonempty dot-product loop leaves its complete product in the sret slot. -/
theorem multiplyAll (hp : Placed code k) (h : RingWeightPre m)
    (hmul : Spec (Labels.label mulLabel) EWMulPre EWMulPost) {n : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b14Offset)) (hI : MulInv m n 0 s.data) :
    Eventually (step1 Host.exe) (fun fin ↦ fin.pc = Host.addrOf (k + b16Offset) ∧ Ctx m 8 fin.data ∧
      localEW m fin.data 8 (term m n) ∧ PowAt m fin.data (P m n) ∧ Keeps m s.data fin.data mulGuard ∧
      reg fin.data .rbx = reg s.data .rbx ∧ reg fin.data .rbp = reg s.data .rbp ∧ reg fin.data .r15 = reg s.data .r15) s := by
  refine Sym.loop (fun t st ↦ st.pc = Host.addrOf (k + b14Offset) ∧ ∃ i,
    mn m - i = t ∧ MulInv m n i st.data ∧ Keeps m s.data st.data mulGuard ∧
    reg st.data .rbx = reg s.data .rbx ∧ reg st.data .rbp = reg s.data .rbp ∧ reg st.data .r15 = reg s.data .r15)
    (fun t st ⟨pc, i, hti, hinv, hk, hr, hbp, h15⟩ ↦ ?_) ⟨hpc, 0, rfl, hI, fun _ _ ↦ rfl, rfl, rfl, rfl⟩
  refine Eventually.mono (turn hp h hmul pc hinv) fun fin ⟨hk', hr', hbp', h15', hnext⟩ ↦ ?_
  rcases hnext with ⟨endpc, ho, hv, hp⟩ | ⟨newpc, hI'⟩
  · exact Or.inl ⟨endpc, ho, hv, hp, hk.trans hk', hr'.trans hr, hbp'.trans hbp, h15'.trans h15⟩
  · exact Or.inr ⟨mn m - (i + 1), by have := hI'.lt; omega, newpc, i + 1, rfl, hI',
      hk.trans hk', hr'.trans hr, hbp'.trans hbp, h15'.trans h15⟩

end
end NativeRustcVmX64.Ring.Weight
