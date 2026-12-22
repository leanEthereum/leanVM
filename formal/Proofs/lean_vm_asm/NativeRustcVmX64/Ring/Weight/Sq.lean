module

import Mathlib.Tactic.FinCases
public import NativeRustcVmX64.Ring.Weight.Basic
public meta import NativeRustcVmX64.Ring.Weight.Exec
public meta import NativeRustcVmX64.Ring.Weight.Basic

/-! Both coefficient paths square all active powers, through the same indirect scratch result.
Only the loop's three live registers differ between paths. -/
namespace NativeRustcVmX64.Ring.Weight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Arrays hiding after after_eq
open NativeRustcVmX64.Ring.LeafFrame NativeRustcVmX64.Vm.RingWeight NativeVm.Model
open NativeRustcVm (EWAt ewOf)
open NativeRustcVm.Transcript (off off_add off_zero)

@[expose] public section

abbrev sqB (empty : Bool) := if empty then b23 else b17
abbrev sqBOff (empty : Bool) := if empty then b23Offset else b17Offset
abbrev sqBack (empty : Bool) := if empty then b24 else b18
abbrev sqBackOff (empty : Bool) := if empty then b24Offset else b18Offset
abbrev sqEnd (empty : Bool) := if empty then b25Offset else b19Offset
abbrev sqLoopLabel (empty : Bool) := if empty then label_17 else label_10
abbrev cursor (empty : Bool) : Reg64 := if empty then .r15 else .r13
abbrev advance (empty : Bool) : Reg64 := if empty then .r12 else .r14
abbrev remaining (empty : Bool) : Reg64 := if empty then .r14 else .r12
abbrev spare (empty : Bool) : Reg64 := if empty then .r13 else .r15
abbrev scratchGuard (j : Nat) := (8 ≤ j ∧ j < 88) ∨ (112 ≤ j ∧ j < 192)
abbrev fSq (m : MachineData) (k i j : Nat) := if j < i then (P m k j).square else P m k j

abbrev countSym (empty : Bool) : Sym := .bin .add .W64 (.lit 18446744073709551592) (.reg (remaining empty))
abbrev sqExit (empty : Bool) : Exit := .cond (.not (.cmp .eq .W64 (countSym empty) (.lit 0))) (sqLoopLabel empty)

end

public section

set_option linter.concreteInstances false

private theorem sqPlaced (e : Bool) : (sqB e).IsInfixAt code (sqBOff e) := by cases e; exact b17_in_code; exact b23_in_code
private theorem sqBackPlaced (e : Bool) : (sqBack e).IsInfixAt code (sqBackOff e) := by
  cases e; exact b18_in_code; exact b24_in_code
private theorem sqNext (e : Bool) : sqBOff e + (sqB e).length = sqBackOff e := by cases e <;> native_decide
private theorem sqLast (e : Bool) : sqBackOff e + (sqBack e).length = sqEnd e := by cases e <;> native_decide

private theorem cSaved (e : Bool) : calleeSaved (cursor e) = true := by cases e <;> rfl
private theorem rSaved (e : Bool) : calleeSaved (remaining e) = true := by cases e <;> rfl
private theorem aSaved (e : Bool) : calleeSaved (advance e) = true := by cases e <;> rfl
private theorem sSaved (e : Bool) : calleeSaved (spare e) = true := by cases e <;> rfl

private theorem callFacts (e : Bool) (i : Fin 36) :
    let S := squareS (cursor e) .rbx i
    let U := after (sqB e) S
    exec (sqB e) S = some (U, .call sqLabel) ∧ MidOk F 0 slots U = true ∧
      Writes U (fun o n ↦ o + n ≤ 8) ∧
      U.reg .rdi = some (ptr 88) ∧ U.reg .rsi = some (ptr (powerOff i)) ∧
      U.reg (advance e) = some (ptr (powerOff (i + 1))) ∧
      U.reg (cursor e) = some (ptr (powerOff i)) ∧
      U.reg (remaining e) = some (.reg (remaining e)) ∧
      U.reg (spare e) = some (.reg (spare e)) ∧ U.reg .rbp = some (.reg .rbp) ∧ U.reg .rbx = some (ptr 88) := by
  cases e <;> fin_cases i <;> unfold Writes <;> native_decide

private theorem backFacts (e : Bool) (i : Fin 36) :
    let S := squareRetS (cursor e) i
    let U := after (sqBack e) S
    exec (sqBack e) S = some (U, sqExit e) ∧ MidOk F 8 slots U = true ∧
      Writes U (fun o n ↦ powerOff i ≤ o ∧ o + n ≤ powerOff i + 24) ∧
      Stores U 0 (powerOff i) (.load 0 88 8) (.load 0 96 8) (.load 0 104 8) ∧
      U.reg (cursor e) = some (.reg (advance e)) ∧ U.reg (remaining e) = some (countSym e) ∧
      U.reg (spare e) = some (.reg (spare e)) ∧ U.reg .rbp = some (.reg .rbp) ∧ U.reg .rbx = some (.reg .rbx) := by
  cases e <;> fin_cases i <;> unfold Writes Stores <;> native_decide

variable [Host] {m : MachineData} {k : Nat}

private theorem loopLabel (hp : Placed code k) (e : Bool) :
    Labels.label (sqLoopLabel e) = Host.addrOf (k + sqBOff e) := by
  cases e; exact hp.label label_10_at; exact hp.label label_17_at

structure SqInv (m : MachineData) (e : Bool) (n i : Nat) (s : MachineData) : Prop where
  frame : Ctx m 8 s
  lt : i < nR m
  ax : reg s .rbx = off (fb m) 88
  atPower : reg s (cursor e) = power m i
  left : reg s (remaining e) = BitVec.ofNat 64 (24 * (nR m - i))
  powers : PowAt m s (fSq m n i)

abbrev Preserves (e : Bool) (a b : MachineData) :=
  reg b .rbx = reg a .rbx ∧ reg b .rbp = reg a .rbp ∧ reg b (spare e) = reg a (spare e)

private theorem turn (hp : Placed code k) (h : RingWeightPre m)
    (hsq : Spec (Labels.label sqLabel) EWSquarePre EWSquarePost) (e : Bool) {n i : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + sqBOff e)) (hI : SqInv m e n i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Keeps m s.data s'.data scratchGuard ∧ Preserves e s.data s'.data ∧
      ((s'.pc = Host.addrOf (k + sqEnd e) ∧ Ctx m 8 s'.data ∧ PowAt m s'.data (fun j ↦ (P m n j).square)) ∨
        (s'.pc = Host.addrOf (k + sqBOff e) ∧ SqInv m e n (i + 1) s'.data))) s := by
  have hN : nR m ≤ 36 := h.2.1
  have hi := hI.lt
  let j : Fin 36 := ⟨i, by omega⟩
  let ret := (Host.addrOf (k + sqBOff e + (sqB e).length)).toBitVec
  have wf0 := wfBare (ret := ret) h hI.frame
  have hm0 : Match (E m s.data [] ret) (squareS (cursor e) .rbx i) s.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨hI.frame.frame.rsp_eval, ?_, ?_, trivial⟩ trivial trivial trivial
    · exact hI.atPower
    · exact hI.ax
  obtain ⟨run, hmid, hw, hdi, hsi, hinc, hcur, hrem, hspare, hbp, hbx⟩ := callFacts e j
  refine exec_at (placed hp (sqPlaced e) (by cases e <;> native_decide)) run wf0 (fun _ _ ↦ rfl) hpc hm0
    fun st hm pc ↦ ?_
  have hc := blockLow h hI.frame wf0 hm hmid (fun w hp ↦ ⟨(hw w hp).1, by have := (hw w hp).2; omega⟩)
  have rsp := hc.frame.sp.trans (off_zero _)
  have hd : reg st.data .rdi = off (fb m) 88 := hm.regs _ _ hdi
  have hs : reg st.data .rsi = power m i := hm.regs _ _ hsi
  have hob : powerOff i + 24 ≤ 1104 := by unfold powerOff; omega
  have hpre : EWSquarePre st.data := by
    unfold EWSquarePre; rw [hd, hs]
    exact ⟨stackOk_callee h.1 hc.frame.kept rsp sqLe,
      argEW (localArg h.1 sqLe hc.frame (by native_decide) (by native_decide)),
      argEW (localArg h.1 sqLe hc.frame (by unfold powerOff; omega) hob)⟩
  have hk0 := keepsBlock h wf0 hm (p := fun j ↦ 8 ≤ j ∧ j < 1112) (fun _ h ↦ h.2)
    (fun w hw' ↦ ⟨(hw w hw').1, fun _ hj ↦ .inr ((hw w hw').2.trans hj.1)⟩)
  have hp0 : localEW m st.data (powerOff i) (P m n i) := by
    have vv := hI.powers.atCell i hi
    rw [fSq, ite_eq_right (by omega : ¬ i < i)] at vv
    exact keepEW vv fun q hl hh ↦ hk0 q ⟨by unfold powerOff at hl; omega, by omega⟩
  refine call_then pc hsq hpre fun st' pc' rsp' ⟨hv, hso, hsv⟩ ↦ ?_
  rw [hd, hs, NativeRustcVm.ewOf_of_ewAt hp0] at hv
  rw [hd] at hso
  have hArea := (localArea (W := fun _ ↦ False) h.1 frameLe (L := 1056) (o := 88) (n := 24)
    (by native_decide) (by native_decide)).union (calleeArea h.1 sqLe rsp)
  have hc' := hc.call hArea (by native_decide) hsv rsp' hso slotsBounds
  have hk1 := keepsCall h sqLe rsp (by native_decide) hso
    (p := fun j ↦ j < 88 ∨ 112 ≤ j ∧ j < 1112) (fun _ h ↦ by omega) (fun _ h ↦ by omega)
  have hm1 : Match (E m st'.data [] 0) (squareRetS (cursor e) i) st'.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨hc'.frame.rsp_eval, ?_, trivial⟩ trivial trivial trivial
    exact (hsv.1 _ (cSaved e)).trans (hm.regs _ _ hcur)
  have wf1 := wfBare (ret := 0) h hc'
  obtain ⟨run1, mid1, hw1, stores, hcur1, hrem1, hspare1, hbp1, hbx1⟩ := backFacts e j
  refine exec_at (placed hp (sqBackPlaced e) (by cases e <;> native_decide)) run1 wf1 nofun
    (pc'.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, sqNext]))) hm1 fun fin hmf pcf ↦ ?_
  have hcf := blockLow h hc' wf1 hmf mid1 (fun w hw' ↦ ⟨(hw1 w hw').1, by
    have hl := (hw1 w hw').2.2
    change w.off + w.n ≤ powerOff i + 24 at hl
    unfold powerOff at hl; omega⟩)
  have hk2 := keepsBlock h wf1 hmf (p := fun j ↦ j < 1112 ∧
      (j < powerOff i ∨ powerOff i + 24 ≤ j)) (fun _ h ↦ h.1) (fun w hw' ↦ by
    obtain ⟨h0, hlo, hhi⟩ := hw1 w hw'
    change powerOff i ≤ w.off at hlo
    change w.off + w.n ≤ powerOff i + 24 at hhi
    exact ⟨h0, fun _ hj ↦ by omega⟩)
  have hsqv := ewLoad (r := 0) (o := 88) (rs := []) (ret := 0) hv
  have hnew : localEW m fin.data (powerOff i) (P m n i).square := by
    have hv' := stored hmf (show powerOff i + 24 ≤ 1112 by omega) stores
    simp only [eval_load, hsqv.1, show (E m st'.data [] 0).load 0 96 8 = _ from hsqv.2.1,
      show (E m st'.data [] 0).load 0 104 8 = _ from hsqv.2.2, ewArg, UInt64.ofBitVec_toBitVec] at hv'
    exact hv'
  have hpNew : PowAt m fin.data (fSq m n (i + 1)) := by
    constructor
    intro x hx
    by_cases he : x = i
    · subst x; simpa only [fSq, ite_eq_left (by omega : i < i + 1)] using hnew
    · have htest : x < i + 1 ↔ x < i := by omega
      simp only [fSq, htest]
      have ha := hI.powers.atCell x hx
      exact keepEW ha fun a hlo hhi ↦ by
        have hlo' : 192 ≤ a := by unfold powerOff at hlo; omega
        have hhi' : a < 1112 := by unfold powerOff at hhi; omega
        exact (hk2 a ⟨hhi', by unfold powerOff at *; omega⟩).trans
          ((hk1 a (.inr ⟨by omega, hhi'⟩)).trans (hk0 a ⟨by omega, hhi'⟩))
  have hK : Keeps m s.data fin.data scratchGuard := fun j hj ↦
    (hk2 j ⟨by omega, .inl (by unfold powerOff; omega)⟩).trans
      ((hk1 j (by omega)).trans (hk0 j (by omega)))
  have hpr : Preserves e s.data fin.data := by
    refine ⟨?_, ?_, ?_⟩
    · exact (hmf.regs .rbx _ hbx1).trans ((hsv.1 .rbx rfl).trans ((hm.regs .rbx _ hbx).trans hI.ax.symm))
    · exact (hmf.regs .rbp _ hbp1).trans ((hsv.1 .rbp rfl).trans (hm.regs .rbp _ hbp))
    · exact (hmf.regs _ _ hspare1).trans ((hsv.1 _ (sSaved e)).trans (hm.regs _ _ hspare))
  have cur : reg fin.data (cursor e) = power m (i + 1) :=
    (hmf.regs _ _ hcur1).trans ((hsv.1 _ (aSaved e)).trans (hm.regs _ _ hinc))
  have rem : reg st'.data (remaining e) = BitVec.ofNat 64 (24 * (nR m - i)) :=
    (hsv.1 _ (rSaved e)).trans ((hm.regs _ _ hrem).trans hI.left)
  have sub : (countSym e).eval (E m st'.data [] 0) = BitVec.ofNat 64 (24 * (nR m - (i + 1))) := by
    rw [countSym, eval_add, eval_reg, eval_lit]
    change BitVec.ofNat 64 18446744073709551592 + reg st'.data (remaining e) = _
    rw [rem, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  simp only [PcOk] at pcf
  rw [eval_not, eval_cmp_eq, sub, eval_lit, ofNat_beq (by omega) (by native_decide)] at pcf
  obtain ⟨yes, no⟩ := pc_cond pcf
  by_cases last : i + 1 = nR m
  · have pcLast := no (by simp [last])
    refine .done _ ⟨hK, hpr, Or.inl ⟨pcLast.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, sqLast])), hcf, ?_⟩⟩
    exact ⟨fun x hx ↦ by simpa only [fSq, ite_eq_left (by omega : x < i + 1)] using hpNew.atCell x hx⟩
  · have nz : 24 * (nR m - (i + 1)) ≠ 0 := by omega
    refine .done _ ⟨hK, hpr, Or.inr ⟨(yes (by simp [nz])).trans (loopLabel hp e),
      hcf, by omega, hpr.1.trans hI.ax, cur, (hmf.regs _ _ hrem1).trans sub, hpNew⟩⟩

/-- Square the power array, preserving the coefficient and caller spills around the scratch slot. -/
theorem squareAll (hp : Placed code k) (h : RingWeightPre m)
    (hsq : Spec (Labels.label sqLabel) EWSquarePre EWSquarePost) (e : Bool) {n : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + sqBOff e)) (hI : SqInv m e n 0 s.data) :
    Eventually (step1 Host.exe) (fun fin ↦ fin.pc = Host.addrOf (k + sqEnd e) ∧ Ctx m 8 fin.data ∧
      PowAt m fin.data (fun j ↦ (P m n j).square) ∧ Keeps m s.data fin.data scratchGuard ∧
      Preserves e s.data fin.data) s := by
  refine Sym.loop (fun t st ↦ st.pc = Host.addrOf (k + sqBOff e) ∧ ∃ i,
    nR m - i = t ∧ SqInv m e n i st.data ∧ Keeps m s.data st.data scratchGuard ∧ Preserves e s.data st.data)
    (fun t st ⟨pc, i, hti, hinv, hk, hr⟩ ↦ ?_) ⟨hpc, 0, rfl, hI, fun _ _ ↦ rfl, rfl, rfl, rfl⟩
  refine Eventually.mono (turn hp h hsq e pc hinv) fun fin ⟨hk', hr', hnext⟩ ↦ ?_
  have hpres : Preserves e s.data fin.data :=
    ⟨hr'.1.trans hr.1, hr'.2.1.trans hr.2.1, hr'.2.2.trans hr.2.2⟩
  rcases hnext with ⟨endpc, ho, hp⟩ | ⟨newpc, hI'⟩
  · exact Or.inl ⟨endpc, ho, hp, hk.trans hk', hpres⟩
  · exact Or.inr ⟨nR m - (i + 1), by have := hI'.lt; omega, newpc, i + 1, rfl, hI', hk.trans hk', hpres⟩

end
end NativeRustcVmX64.Ring.Weight
