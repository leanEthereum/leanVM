module

public import Bridge.NativeRustcVmArm.Code.Vm.BlockForm.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EqEvalFnOfProgramEvaluate.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Evaluate.Names
public import Bridge.NativeRustcVmArm.Code.Vm.FormBufAddScaled.Names
public import Bridge.NativeRustcVmArm.Code.Vm.PaddingWeight.Names
public import NativeRustcVmArm.Bus.AccumulateSide.TableLoop
public import NativeRustcVmArm.Bus.AccumulateSide.Exit

/-!
# `accumulate_side`: from the first table block through the function return
-/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcVmArm.Vm.AccumulateSide
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout

public section

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW} {k : Nat}

/-- All table blocks are accumulated, the result is written, and the entry frame is restored. -/
theorem body_spec (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hee : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel) EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hbf : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.BlockForm.entryLabel) BlockFormPre BlockFormPost)
    (has : ∀ f g, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.FormBufAddScaled.entryLabel) (FormBufAddScaledPre f g) (FormBufAddScaledPost f g))
    (hpw : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.PaddingWeight.entryLabel) PaddingWeightPre PaddingWeightPost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hev : ∀ f, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f))
    {m : MachineData} (hst : FrameworkReady SL m0 m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = retOf m0 ∧ AccumulateSidePost L rows bl Fm SL m0 st.data)
      ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.AccumulateSide.b21Offset)⟩ := by
  refine tableCheck hp h hst hG fun _ hs hG ↦ ?_
  refine tablePrepare hp h hs hG fun m' hs hG ↦ ?_
  refine tableLoop hp h hee hbf has hpw hmul hev ?_ 0 h.blen m' hs hG
  intro m'' hf ht hG
  exact Eventually.mono (exit_spec hp h hf hG _ _ _ ht) (fun _ hr ↦ returned_post h hr)

end

end NativeRustcVmArm.Bus.AccumulateSide
