module

public import NativeRustcVmArm.Ring.Weight.Step
public meta import NativeRustcVmArm.Ring.Frame
public meta import NativeRustcVmArm.Ring.Weight.Exec
public meta import NativeRustcVmArm.Ring.Weight.Basic

/-! Return `Some total` and restore the caller's frame. -/

namespace NativeRustcVmArm.Ring.Weight

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.RingWeight
open NativeRustcVmArm.Arrays (after)

set_option linter.concreteInstances false

public section

variable [Host] {k : Nat} {m0 : MachineData}

/-- The epilogue stores all three limbs and the `Some` tag. -/
theorem stepExit (hp : Placed code k) (h : RingWeightPre m0) {m : MachineData} (hf : WFr m0 m)
    (hv : total m = ringWeight (rL m0) (qL m0) (cL m0)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RingWeightPost m0 st.data)
      ⟨m, Host.addrOf (k+b21Offset)⟩ := by
  let rs := [(fb m0,1088),(m0.regs.X0.toBitVec,32)]
  have ho := h.2.2.2.2.2
  have hwf : (Env.ofMachine m rs).WF := win_wf2
    ⟨fun i hi ↦ hf.kept _ (frame_mapped h.1 (by native_decide) i hi),fbw h⟩
    ⟨fun i hi ↦ hf.kept _ (ho.1.1 i hi),ho.1.2⟩ (apart_frame (hN h) (by native_decide) ho.2).symm
  have hm : Match (Env.ofMachine m rs) exitS m :=
    match_ofMachine ⟨rfl,fun _ ↦ frame_aligned h.1 (by native_decide) (by native_decide),rfl,nofun,trivial⟩
      (by rw [hf.sp]; simp [Sym.eval,rs]) trivial trivial trivial
      ⟨by
        simp only [Sym.eval]
        rw [load_word (env := Env.ofMachine m rs) (r := 0) (off := 8) (v := m0.regs.X0)
          (hf.slots (8,.X0) (by simp [slots]))]
        exact (BitVec.add_zero _).symm,trivial⟩
  refine exec_then (hb b21_in_code (by simp [b21]) hp) run_b21 hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨hret,hS⟩ := hf.exit hm' hwf (by native_decide)
  have htag := hm'.bytesAt_write (r := 1) (o := 0) (n := 8) (v := .lit 1) rfl (by native_decide) (by native_decide)
  rw [wordBytes_reg,NativeRustcVm.addr_add_zero] at htag
  have hpay := ew_write hm' (r := 1) (o := 8) rfl (by native_decide) (x := total m)
    (s₀ := .reg .X24) (s₁ := .reg .X26) (s₂ := .reg .X23)
    (by native_decide) (by native_decide) (by native_decide) rfl rfl rfl
  rw [hv] at hpay
  have hW : ∀ w ∈ (after b21 exitS).mem, w.r = 1 ∧ w.off+w.n ≤ 32 := by native_decide
  refine .done _ ⟨by simp only [PcOk] at hpc; rw [hpc,hret], ⟨htag,hpay⟩, ?_,hS⟩
  intro q hq
  rw [hm'.get?_mem0 hwf (fun hwr ↦ hq (.inl ?_))]
  · exact hf.same q (fun hstk ↦ hstk.elim (fun hstk ↦ hq (.inr hstk)) False.elim)
  · have hh := written_in (m := m) (rs := rs) (r := 1) rfl hW hwr
    rw [Sym.inRange_iff ho.1.2]
    exact hh

/-- The two nonempty paths reach the epilogue via unconditional branches. -/
theorem jumpExit (hp : Placed code k) (h : RingWeightPre m0) {m : MachineData} (hf : WFr m0 m)
    (hv : total m = ringWeight (rL m0) (qL m0) (cL m0))
    {ds : List Directive} {a : Nat} {S : SState} (hk : ds.IsInfixAt Host.prog a)
    (run : exec ds regsS = some (S, .jump label_15)) (hmem : S.mem = []) (hsp : S.sp = .sp)
    (e23 : S.reg .X23 = some (.reg .X23)) (e24 : S.reg .X24 = some (.reg .X24))
    (e26 : S.reg .X26 = some (.reg .X26)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RingWeightPost m0 st.data)
      ⟨m, Host.addrOf a⟩ := by
  refine exec_then hk run (Env.wf_nil m) (match_regs m) fun st hm hpc ↦ ?_
  have he : total st.data = total m := by
    change (⟨st.data.regs.getXReg .X24, st.data.regs.getXReg .X26, st.data.regs.getXReg .X23⟩ : EW) = _
    rw [reg_of hm e24 (w := m.regs.X24) rfl, reg_of hm e26 (w := m.regs.X26) rfl,
      reg_of hm e23 (w := m.regs.X23) rfl]
  simp only [PcOk] at hpc
  rw [hp.label (j := b21Offset) label_15_at] at hpc
  exact at_pc hpc (stepExit hp h (regs_fr hf hm hmem hsp) (he.trans hv))

end

end NativeRustcVmArm.Ring.Weight
