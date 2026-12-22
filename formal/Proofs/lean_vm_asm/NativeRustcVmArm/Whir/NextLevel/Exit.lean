module

public import NativeRustcVmArm.Whir.NextLevel.Step

/-! Return through the shared epilogue, with a separate zeroing block for failures. -/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.NextLevel

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 : MachineData} {k : Nat}

theorem lbl_10 (hp : Placed code k) : Kraken.Labels.label! label_10 = Host.addrOf (k + b20Offset) :=
  hp.label (j := b20Offset) label_10_at

theorem lbl_11 (hp : Placed code k) : Kraken.Labels.label! label_11 = Host.addrOf (k + b21Offset) :=
  hp.label (j := b21Offset) label_11_at

/-- The shared epilogue with the result and transcript already established. -/
theorem finish (hp : Placed code k) (h : NextLevelPre a s level w m0) {st : MachineState}
    (hf : NFr m0 st.data) (hpc : st.pc = Host.addrOf (k + b21Offset))
    {r : Option (WhirStateW × TState)} (hr : runN level w m0 s = r)
    (h0 : st.data.regs.X0 = okWord r.isSome) (hts : NextAt st.data.dmem (tA m0) a r)
    (hw : ∀ w' s', r = some (w', s') → WhirAt st.data.dmem (pA m0) w') :
    Eventually (step1 Host.exe) (Goal a s level w m0) st := by
  refine Eventually.mono (epi hp h hf hpc) fun st' ⟨hpc', hx0, hdm, hsave⟩ ↦ ?_
  refine ⟨hpc', ?_⟩
  change st'.data.regs.X0 = okWord (runN level w m0 s).isSome ∧
    NextAt st'.data.dmem (tA m0) a (runN level w m0 s) ∧
    (∀ w' s', runN level w m0 s = some (w', s') → WhirAt st'.data.dmem (pA m0) w') ∧
    ChangesIn m0 st'.data nextLevelStack [⟨pA m0, whirBytes⟩, ⟨tA m0, tstateBytes⟩] ∧ Saved m0 st'.data
  rw [hr]
  refine ⟨hx0.trans h0, ?_, ?_, ?_, hsave⟩
  · rwa [hdm]
  · intro w' s' he
    rw [hdm]
    exact hw w' s' he
  · intro q hq
    rw [hdm]
    refine hf.same q fun hq' ↦ ?_
    rcases hq' with hs | ht | hw
    · exact hq (Or.inr hs)
    · exact hq (Or.inl (NativeRustcVm.InAny.of_mem (r := ⟨tA m0, tstateBytes⟩) (by simp) ht))
    · exact hq (Or.inl (NativeRustcVm.InAny.of_mem (r := ⟨pA m0, whirBytes⟩) (by simp) hw))

/-- The failure block returns zero, and `none` imposes no transcript or workspace value. -/
theorem none_exit (hp : Placed code k) (h : NextLevelPre a s level w m0) {st : MachineState}
    (hf : NFr m0 st.data) (hpc : st.pc = Host.addrOf (k + b20Offset)) (hr : runN level w m0 s = none) :
    Eventually (step1 Host.exe) (Goal a s level w m0) st := by
  refine blk hp h b20_in_code (by simp [b20]) run_b20 (wfF h hf) (mF h hf)
    (by decide) rfl (by decide) hf hpc fun st' hm' hpc' hf' _ ↦ ?_
  simp only [PcOk, b20_length, b20Length] at hpc'
  exact finish hp h hf' hpc' hr (reg_of hm' (r := .X0) (v := .lit 0) rfl rfl)
    (fun _ _ h ↦ nomatch h) (fun _ _ h ↦ nomatch h)

end

end NativeRustcVmArm.Whir.NextLevel
