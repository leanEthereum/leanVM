module

public import NativeRustcVmArm.Tables.PublicInputPhase.Calls

/-! Frame and return invariants shared by the three claim appends. -/

namespace NativeRustcVmArm.Tables.PublicInputPhase

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.PublicInputPhase
open NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model
set_option linter.concreteInstances false
open NativeRustcVm.Layout (claimsBytes ClaimsWAt claimCap)

@[expose] public section

abbrev N := publicInputPhaseStack

abbrev Out (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (base m0 N) N q ∨ InRange m0.regs.X0.toBitVec tstateBytes q ∨
    InRange m0.regs.X3.toBitVec claimsBytes q

structure Args (m0 : MachineData) (L : LayoutW) (m : MachineData) : Prop where
  x19 : m.regs.getXReg .X19 = m0.regs.X3
  x20 : (m.regs.getXReg .X20).toNat = max (vcOf L) 1
  x21 : m.regs.getXReg .X21 = m0.regs.X2

structure Body [Kraken.Labels] (a : NativeRustcVm.Region) (s : TState) (L : LayoutW)
    (cs : Array ColumnClaimW) (m0 m : MachineData) : Prop where
  fr : Fr (reb m0 m.dmem) 896 N slots keep (fun _ ↦ False) m
  args : Args m0 L m
  claims : ClaimsWAt m.dmem m0.regs.X3.toBitVec cs
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a { s with sponge := s.sponge.squeeze.2 }
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem (Out m0)

abbrev Goal [Kraken.Labels] (a : NativeRustcVm.Region) (s : TState) (L : LayoutW) (pub : Vector UInt64 4)
    (cs : Array ColumnClaimW) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ PublicInputPhasePost a s L pub cs m0 st.data

end

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {L : LayoutW} {pub : Vector UInt64 4}
  {cs : Array ColumnClaimW} {m0 : MachineData}

omit [Host] in
theorem extend_same {d d' : DataMem} (h : SameOutside m0.dmem d (Out m0))
    (h' : SameOutside d d' (fun q ↦ InRange (base m0 N) N q ∨ InRange m0.regs.X3.toBitVec claimsBytes q)) :
    SameOutside m0.dmem d' (Out m0) := by
  have h'' : SameOutside d d' (Out m0) :=
    NativeRustcVm.SameOutside.mono h' fun _ hq ↦ hq.elim Or.inl (Or.inr ∘ Or.inr)
  exact fun p hp ↦ (h'' p hp).trans (h p hp)

omit [Host] in
/-- Read-only input bytes survive the phase's only three write ranges. -/
theorem input_same (hS : StackOk m0 N) {d : DataMem} (hs : SameOutside m0.dmem d (Out m0))
    {x : BitVec 64} {n : Nat} (hx : NoWrap x n) (hSt : OffStack m0 x n N)
    (hT : Apart x n m0.regs.X0.toBitVec tstateBytes) (ht : NoWrap m0.regs.X0.toBitVec tstateBytes)
    (hC : Apart x n m0.regs.X3.toBitVec claimsBytes) (hc : NoWrap m0.regs.X3.toBitVec claimsBytes) :
    NativeRustcVm.Layout.Same m0.dmem d x n := by
  intro i hi
  exact hs _ fun hq ↦ hq.elim (Bus.not_inRange_of_apart hSt hx (base_noWrap hS.2.1) hi)
    fun hq ↦ hq.elim (Bus.not_inRange_of_apart hT hx ht hi) (Bus.not_inRange_of_apart hC hx hc hi)

/-- The common epilogue keeps the result, restores the frame and returns. -/
theorem exit11 (hp : Placed code k) (hS : StackOk m0 N) {m : MachineData} {d : DataMem}
    (hfr : Fr (reb m0 d) 896 N slots keep (fun q ↦ InRange m0.regs.X3.toBitVec claimsBytes q) m)
    (hk : Kept m0.dmem d) (hs : SameOutside m0.dmem d (Out m0))
    (hret : m.regs.X0 = okWord (decide (cs.size + 3 ≤ claimCap)))
    (hcl : cs.size + 3 ≤ claimCap → ClaimsWAt m.dmem m0.regs.X3.toBitVec
      (cs ++ claims L pub s.sponge.squeeze.1))
    (hts : TStateAt m.dmem m0.regs.X0.toBitVec a { s with sponge := s.sponge.squeeze.2 }) :
    Eventually (step1 Host.exe) (Goal a s L pub cs m0) ⟨m, Host.addrOf (k + b11Offset)⟩ := by
  have hS1 := StackOk.rebase hS hk
  have hwf := Bus.wf_frame hS1 le_N hfr.kept
  have hm := Bus.match_frame hS1 le_N rfl hfr.sp
  refine exec_then (b11_in_code.trans hp.1 (by simp [b11])) run_b11 hwf hm fun st hm' hpc ↦ ?_
  have he : Match (Env.ofMachine m [(base (reb m0 d) 896, 896)]) (Bus.after b11 sF) st.data := by
    rw [Bus.after_eq run_b11]; exact hm'
  obtain ⟨hok, hmem, h0⟩ := ok_b11
  obtain ⟨hr, hsv⟩ := hfr.exit he hwf hok
  have hd := he.dmem_eq hwf hmem
  have e0 : st.data.regs.X0 = m.regs.X0 := Bus.Gkr.reg_of he h0
  refine .done _ ⟨by simp only [PcOk] at hpc; rw [hpc, hr]; rfl, ?_⟩
  unfold PublicInputPhasePost
  rw [run_eq, hd, e0]
  refine ⟨hret, ?_, ?_, ?_, Saved.rebase hk hsv⟩
  · intro x s' he hfit
    cases he
    exact hcl hfit
  · intro x s' he
    cases he
    exact hts
  · exact NativeRustcVm.SameOutside.mono (extend_same hs hfr.same)
      fun _ hq ↦ hq.elim (.inr ∘ .inr) fun hq ↦ hq.elim .inl (.inr ∘ .inl)

/-- Test the low word returned by `push_claim`, retaining X0 on both paths. -/
theorem branch_push (hS : StackOk m0 N) {d : DataMem} (hk : Kept m0.dmem d)
    {m : MachineData} (hf : Fr (reb m0 d) 896 N slots keep
      (fun q ↦ InRange m0.regs.X3.toBitVec claimsBytes q) m)
    {b : List Directive} {j : Nat} (hb : b.IsInfixAt Host.prog j)
    {S : SState} (hs : exec b sF = some (S, .cond (.cmp .eq .W32 (.reg .X0) (.lit 0))
      NativeRustcVmArm.Vm.PublicInputPhase.label_4))
    (hmem : S.mem = []) (hsp : S.sp = .ptr 0 0)
    (hkeep : keep.all (fun r ↦ S.reg r == some (.reg r)) = true)
    (hr : ∀ r ∈ [XReg.X0, .X19, .X20, .X21], S.reg r = some (.reg r))
    {fits : Prop} [Decidable fits] (hbit : m.regs.X0 = okWord (decide fits))
    (cont : ∀ st, Fr (reb m0 d) 896 N slots keep (fun q ↦ InRange m0.regs.X3.toBitVec claimsBytes q) st.data →
      st.data.dmem = m.dmem →
      (∀ r ∈ [XReg.X0, .X19, .X20, .X21], st.data.regs.getXReg r = m.regs.getXReg r) →
      st.pc = (if fits then Host.addrOf (j + b.length) else Kraken.Labels.label! NativeRustcVmArm.Vm.PublicInputPhase.label_4) →
      Eventually (step1 Host.exe) (Goal a s L pub cs m0) st) :
    Eventually (step1 Host.exe) (Goal a s L pub cs m0) ⟨m, Host.addrOf j⟩ := by
  refine Bus.Gkr.Fr.runBlock (StackOk.rebase hS hk) le_N rfl hf hb hs hmem hsp hkeep (by decide)
    fun st hf' hd hm hpc ↦ cont st hf' hd (fun r h ↦ Bus.Gkr.reg_of hm (hr r h)) ?_
  have hcmp : CmpOp.eq.apply .W32 (m.regs.getXReg .X0).toBitVec 0#64 = !decide fits := by
    rw [show m.regs.getXReg .X0 = m.regs.X0 from rfl, hbit]
    by_cases h : fits <;> simp only [h, decide_true, decide_false] <;> decide
  by_cases h : fits <;> simpa only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hcmp,
    h, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] using hpc

end

end NativeRustcVmArm.Tables.PublicInputPhase
