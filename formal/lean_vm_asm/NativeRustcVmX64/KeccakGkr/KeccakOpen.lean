module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.EntryRead
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.SlotCalls
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Check

/-! # The combined `keccak_open` meets its x86-64 contract -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.KeccakOpen LeanVM.Protocol.Verifier

public section

private theorem open_run_eq (s : TState) (inst : Array EW) (first claim : KeccakClaimW)
    (iw : Array EW) (m0 : MachineData) :
    (keccakOpen inst.size inst first claim (openCommitted m0) (iw, openInputValue m0)).run s =
      (prefixRun s inst claim m0).bind fun x ↦
        if x.check inst first claim iw == x.value then some ((x.pt, x.sl), x.state) else none := by
  rw [NativeRustcVm.KeccakGkr.keccakOpen_factored, StateT.run_bind,
    show grindingBits 2 = 0 by decide, NativeRustcVmX64.Bus.Gkr.grind_zero_run, Option.bind_eq_bind, Option.bind_some]
  rw [StateT.run_bind, show sampleChallenge.run s = some (s.sponge.squeeze.1, {s with sponge := s.sponge.squeeze.2}) from rfl,
    Option.bind_eq_bind, Option.bind_some, StateT.run_bind, Option.bind_eq_bind]
  change (scRun s inst claim m0).bind _ = _
  cases hs : scRun s inst claim m0 with
  | none => simp [prefixRun, hs]
  | some raw =>
    obtain ⟨⟨pt, v⟩, s1⟩ := raw
    rw [Option.bind_some]
    simp only [StateT.run_bind]
    change ((readScalars 64).run s1).bind _ = _
    cases hr : (readScalars 64).run s1 with
    | none => simp [prefixRun, hs, hr]
    | some res =>
      obtain ⟨sl, s2⟩ := res
      rw [Option.bind_some]
      let x : OpenData := ⟨s.sponge.squeeze.1, pt, sl, v, s2⟩
      have hp : prefixRun s inst claim m0 = some x := by simp [prefixRun, hs, hr, x]
      rw [hp, Option.bind_some]
      change ((require (x.check inst first claim iw == x.value)).run x.state).bind _ = _
      cases x.check inst first claim iw == x.value <;> simp [require, reject, StateT.run, pure, StateT.pure, x]

/-- The opening's transcript steps, the two slot rows, the input windows, and the final check. -/
theorem keccakOpen_spec [Host] {k : Nat} (hp : Placed code k)
    (hbit : Spec (Labels.label NativeRustcVmX64.Vm.BitLength.entryLabel) BitLengthPre BitLengthPost)
    (hgr : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s) (SumcheckPlainPost a s))
    (hrd : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hkernel : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hsw : ∀ sp wt sl, Spec (Labels.label NativeRustcVmX64.Vm.SlotWeights.entryLabel)
      (SlotWeightsPre sp wt sl) (SlotWeightsPost sp wt sl))
    (hmle : Spec (Labels.label NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqEval.entryLabel) EqEvalPre EqEvalPost)
    (hdot : Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost) :
    ∀ a s inst first claim iw,
      Spec (Labels.label NativeRustcVmX64.Vm.KeccakOpen.entryLabel)
        (KeccakOpenPre a s inst first claim iw) (KeccakOpenPost a s inst first claim iw) := by
  intro a s inst first claim iw m0 hpre
  have h := preOk hpre
  rw [show Labels.label NativeRustcVmX64.Vm.KeccakOpen.entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  refine (begin_open hp h hbit hgr).bind fun _ ⟨hpc, hI⟩ ↦ ?_
  refine (squeeze_open hp h hsq hpc hI).bind fun _ ⟨hpc, hI⟩ ↦ ?_
  refine (mul_input hp h hmul hpc hI).bind fun _ ⟨hpc, hI⟩ ↦ ?_
  refine (mul_batch hp h hmul hpc hI).bind fun _ ⟨hpc, hI⟩ ↦ ?_
  refine (sumcheck_open hp h hsc hpc hI).bind fun _ ⟨hpc, hI⟩ ↦ ?_
  refine (read_open hp h hrd hpc hI).bind fun u hu ↦ ?_
  have he := open_run_eq s inst first claim iw m0
  rcases hu with ⟨hn, hu⟩ | ⟨x, hx, hpc, hI⟩
  · rw [hn] at he
    obtain ⟨hpc, hsp, hal, hm, hs⟩ := hu
    refine .done _ ⟨hpc, hsp, ?_⟩
    unfold KeccakOpenPost
    rw [he]
    exact ⟨hal, nofun, hm, hs⟩
  · refine (rows_prepare hp h hkernel hpc hI).bind fun _ ⟨hpc, hI⟩ ↦ ?_
    refine (slots_run hp h hsw hpc hI).bind fun _ ⟨hpc, hI⟩ ↦ ?_
    refine (windows_run hp hmul h hpc hI).bind fun _ ⟨hpc, hI⟩ ↦ ?_
    refine (check_run hp h hmle heq hdot hmul hpc hI).bind fun _ ⟨hpc, hb, hv, ht, ho⟩ ↦ ?_
    refine (finish hp h.stack hpc hb hv).mono fun d ⟨⟨hpc, hsp, hal, hm, hs⟩, hd⟩ ↦ ⟨hpc, hsp, ?_⟩
    unfold KeccakOpenPost
    rw [he, hx, Option.bind_some]
    cases hval : x.check inst first claim iw == x.value with
    | false => exact ⟨by simpa [hval] using hal, nofun, hm, hs⟩
    | true =>
      refine ⟨by simpa [hval] using hal, ?_, hm, hs⟩
      intro pt sl s' hp'
      cases hp'
      rw [hd]
      exact ⟨ht, ho⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
