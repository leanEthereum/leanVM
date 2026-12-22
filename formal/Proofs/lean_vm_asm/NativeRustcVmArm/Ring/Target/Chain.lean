module

public import NativeRustcVmArm.Ring.Target.Calls

namespace NativeRustcVmArm.Ring.Target

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring

@[expose] public section

/-- The first block initializes `z`; later blocks use the point left by `poly_eval` setup. -/
def zInit : List Write := [⟨0,24,8,.lit 2⟩,⟨0,40,8,.lit 0⟩,⟨0,32,8,.lit 0⟩]

end

public section

variable [Host] {m0 m : MachineData}

theorem step_z (h : P m0) (b : EvalCtx m0 m)
    (hs : Spec (Labels.label Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost)
    {i : Nat} {ds : List Directive} {S : SState} (hk : ds.IsInfixAt Host.prog i)
    (hr : exec ds midT = some (S,.call Vm.EWSqIter.entryLabel))
    (h0 : S.reg .X0 = some (.ptr 0 1608)) (h1 : S.reg .X1 = some (.lit 8))
    (h2 : S.reg .X2 = some (.ptr 0 24)) (hsp : S.sp = midT.sp)
    (h19 : S.reg .X19 = some (.reg .X19)) (h20 : S.reg .X20 = some (.reg .X20))
    (h27 : S.reg .X27 = some (.reg .X27)) (h28 : S.reg .X28 = some (.reg .X28))
    {z : EW} (hz : (S.mem = zInit ∧ z = gen) ∨ (S.mem = [] ∧ NativeRustcVm.EWAt m.dmem (atF m0 24) z))
    {R : MachineState → Prop}
    (cont : ∀ m', EvalCtx m0 m' → NativeRustcVm.EWAt m'.dmem (atF m0 1608) (EW.sqIter 8 z) →
      (∀ r v, calleeSaved r = true → S.reg r = some v → m'.regs.getXReg r = UInt64.ofBitVec (v.eval (envT m0 m))) →
      Eventually (step1 Host.exe) R ⟨m',Host.addrOf (i+ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m,Host.addrOf i⟩ := by
  have hwf := env_wf h b.fr
  refine exec_then hk hr hwf (env_match h b.fr) fun st hm hpc ↦ ?_
  have hb := eval_block h b hm hsp h19 h20 h27 h28 (fun w hw ↦ by
    rcases hz with ⟨hz,_⟩ | ⟨hz,_⟩
    · rw [hz] at hw
      exact (by decide : ∀ w ∈ zInit, w.r = 0 ∧ w.off+w.n ≤ 1632 ∧ (w.off+w.n ≤ 48 ∨ 1584 ≤ w.off)) w hw
    · rw [hz] at hw
      exact (List.not_mem_nil hw).elim)
  have hzc : NativeRustcVm.EWAt st.data.dmem (atF m0 24) z := by
    rcases hz with ⟨hh,rfl⟩ | ⟨hh,hz⟩
    · have hwrite := KeccakGkr.Match.ewAt_write hm (r := 0) (o := 24) (b := fb m0) (sz := 1712) rfl (by native_decide)
        (v0 := .lit 2) (v1 := .lit 0) (v2 := .lit 0)
        (fun i hi ↦ by rw [hh]; interval_cases i <;> rfl)
        (fun i hi ↦ by rw [hh]; interval_cases i <;> rfl)
        (fun i hi ↦ by rw [hh]; interval_cases i <;> rfl)
      exact hwrite
    · rwa [hm.dmem_eq hwf hh]
  refine call_sq h hb hs (a := 1608) (c := 24) (lo := 24) (n := 1608) (by native_decide) (by native_decide) (by native_decide)
    ?_ ?_ hpc ((hm.regs .X0 (.ptr 0 1608) h0).trans (eval_ptr m0 m 1608))
    (congrArg BitVec.toNat (hm.regs .X1 _ h1)) ((hm.regs .X2 (.ptr 0 24) h2).trans (eval_ptr m0 m 24)) hzc
    fun m' hb' hv hc _ ↦ cont m' hb' hv fun r v hr hrv ↦ (hc r hr).trans (UInt64.toBitVec_inj.mp (hm.regs r v hrv))
  · intro q hq
    rcases hq with hq | hq
    · exact range_sub h (a := 24) (b := 1584) (by native_decide) (by native_decide) hq
    · exact range_sub h (a := 24) (b := 0) (by native_decide) (by native_decide) hq
  · intro j hj
    rintro (hh | hh)
    · exact avoid_range h (by decide : 48+1536 ≤ 1712) (by decide : 1608+24 ≤ 1712) (.inl (by native_decide)) hj hh
    · exact avoid_range h (by decide : 48+1536 ≤ 1712) (by decide : 24+24 ≤ 1712) (.inr (by native_decide)) hj hh

end

end NativeRustcVmArm.Ring.Target
