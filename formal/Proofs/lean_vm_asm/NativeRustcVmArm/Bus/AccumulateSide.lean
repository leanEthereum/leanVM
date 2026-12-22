module

public import Bridge.NativeRustcVmArm.Code.Vm.AccumulateSide.Names
public import Bridge.NativeRustcVmArm.Code.Vm.BlockForm.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EqEvalFnOfProgramEvaluate.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Evaluate.Names
public import Bridge.NativeRustcVmArm.Code.Vm.FormBufAddScaled.Names
public import Bridge.NativeRustcVmArm.Code.Vm.PaddingWeight.Names
public import NativeRustcVmArm.Bus.AccumulateSide.Start
public import NativeRustcVmArm.Bus.AccumulateSide.StartKnownFirst
public import NativeRustcVmArm.Bus.AccumulateSide.Body

/-!
# `accumulate_side` on AArch64

The entry computes the framework's known part and selectors, the table loop updates the forms and padding sum, and the epilogue writes the result and restores the caller's frame.
-/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcVmArm.Vm.AccumulateSide
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout

public section

variable [Host] {k : Nat}

/-- The complete rustc-generated function meets its contract. -/
theorem accumulateSide_spec (hp : Placed code k)
    (hee : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel) EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hbf : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.BlockForm.entryLabel) BlockFormPre BlockFormPost)
    (has : ∀ f g, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.FormBufAddScaled.entryLabel) (FormBufAddScaledPre f g) (FormBufAddScaledPost f g))
    (hpw : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.PaddingWeight.entryLabel) PaddingWeightPre PaddingWeightPost)
    (hev : ∀ f, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f))
    {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
    {Fm : Array (Array FormW)} {SL : BusLayoutW} :
    Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.AccumulateSide.entryLabel) (AccumulateSidePre L rows bl Fm SL)
      (AccumulateSidePost L rows bl Fm SL) := by
  intro m0 hpre
  have he : Kraken.Labels.label! NativeRustcVmArm.Vm.AccumulateSide.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.AccumulateSide.b0Offset) := hp.label (j := NativeRustcVmArm.Vm.AccumulateSide.entryOffset) NativeRustcVmArm.Vm.AccumulateSide.entry_at
  rw [he]
  have h := pre_of hpre
  let R := fun st : MachineState ↦ st.pc = retOf m0 ∧ AccumulateSidePost L rows bl Fm SL m0 st.data
  have htable : ∀ m, FrameworkReady SL m0 m → FormsAt m.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b21Offset)⟩ :=
    fun _ hf hG ↦ body_spec hp h hee hbf has hpw hmul hev hf hG
  have hones : ∀ m, OnesReady SL m0 m → FormsAt m.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨m, onesEntry SL k⟩ :=
    fun _ hf hG ↦ ones_spec hp h hee hf hG htable
  refine entry_spec hp h (R := R) fun st hf hmem hd h23 hpc ↦ ?_
  have hG := keep_forms h hmem h.forms
  change st.pc = Host.addrOf (k + if cK SL m0 = 0 then b8Offset else b1Offset) at hpc
  by_cases hc : cK SL m0 = 0
  · rw [ite_eq_left hc] at hpc
    exact Gkr.at_pc hpc (known_empty hp h hc hf hd h23 hG hones)
  · rw [ite_eq_right hc] at hpc
    have hn : 0 < cK SL m0 := Nat.pos_of_ne_zero hc
    exact Gkr.at_pc hpc (known_first hp h hee hmul hn hf hd h23 hG
      fun _ hs hforms ↦ known_remainder hp h hee hmul hn hs hforms hones)

end

end NativeRustcVmArm.Bus.AccumulateSide
