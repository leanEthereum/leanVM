module

public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmArm.Code.Vm.PolyEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SumcheckOfSumcheckPlain.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateSumcheckRoundPoly.Names
public import NativeRustcVmArm.Sumcheck.Plain.Tail

/-!
# `TState::sumcheck` with `sumcheck_plain`'s closure

**`sumcheckPlain_spec`**: initialize the frame's message buffer, read and evaluate a polynomial
per slot, then return the final claim as an option. On success the slots hold the challenges and
the transcript holds the final state.
-/

namespace NativeRustcVmArm.Sumcheck.Plain

open NativeRustcArm NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain
open NativeVm.Model NativeRustcVm.Transcript

set_option linter.concreteInstances false

public section

variable [Host] {k : Nat}

/-- The loop stops at the caller on rejection, or at the claim-copy block after the last round. -/
theorem loop_spec (hp : Placed code k)
    (hrp : ∀ a s c e, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateSumcheckRoundPoly.entryLabel)
      (RoundPolyPre a s c e) (RoundPolyPost a s c e))
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpe : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    {a : NativeRustcVm.Region} {s : TState} {c : EW} {m0 : MachineData} (hpre : SumcheckPlainPre a s c m0)
    {i : Nat} {m : MachineData} (hi : Inv a s c m0 i m) :
    Eventually (step1 Host.exe) (Goal a s c m0 k) ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (k + b3Offset) ∧
      ∃ i, nP m0 - i = n ∧ Inv a s c m0 i st.data) (fun n st ⟨hpc, i, hn, hi⟩ ↦ ?_)
    ⟨rfl, i, rfl, hi⟩
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc hn
  have hl := hi.lt
  refine Eventually.bind (head_spec hp hrp hpre hi) fun st h ↦ ?_
  rcases h with h | ⟨hpc, xs, msg, s1, hmid⟩
  · exact Eventually.done _ (.inl h)
  obtain ⟨d', pc'⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.mono (tail_spec hp hsq hpe hpre hmid) fun st h ↦ ?_
  rcases h with h | ⟨hpc, hinv⟩
  · exact .inl h
  · exact .inr ⟨nP m0 - (i + 1), by omega, hpc, i + 1, rfl, hinv⟩

/-- **`sumcheck` with `sumcheck_plain`'s closure: its contract.** -/
theorem sumcheckPlain_spec (hp : Placed code k)
    (hrp : ∀ a s c e, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateSumcheckRoundPoly.entryLabel)
      (RoundPolyPre a s c e) (RoundPolyPost a s c e))
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpe : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hms : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (a : NativeRustcVm.Region) (s : TState) (c : EW) :
    Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s c) (SumcheckPlainPost a s c) := by
  intro m0 hpre
  rw [hp.label (j := b0Offset) entry_at]
  have fin : ∀ st : MachineState, Goal a s c m0 k st →
      Eventually (step1 Host.exe)
        (fun st' ↦ st'.pc = retOf m0 ∧ SumcheckPlainPost a s c m0 st'.data) st := by
    intro st h
    rcases h with h | ⟨hpc, hd⟩
    · exact Eventually.done _ h
    · obtain ⟨d, pc⟩ := st
      simp only at hpc
      subst hpc
      exact exit_done hp hpre hd
  refine Eventually.bind (entry_spec hp hms hpre) fun st h ↦ ?_
  rcases h with ⟨hpc, hd⟩ | ⟨hpc, hinv⟩
  · exact fin st (.inr ⟨hpc, hd⟩)
  · obtain ⟨d, pc⟩ := st
    simp only at hpc
    subst hpc
    exact Eventually.bind (loop_spec hp hrp hsq hpe hpre hinv) fin

end

end NativeRustcVmArm.Sumcheck.Plain
