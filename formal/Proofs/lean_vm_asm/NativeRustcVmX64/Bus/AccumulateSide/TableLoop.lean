module

public import NativeRustcVmX64.Bus.AccumulateSide.TurnA
public import NativeRustcVmX64.Bus.AccumulateSide.TurnG

/-! The table pass ends at the final evaluation, with the forms, ones and padding updated. -/
namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym
open NativeRustcVmX64.Vm.AccumulateSide
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

public section

variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

/-- The nonempty table loop, from **`b13`** to the final evaluation at **`b26`**. -/
theorem tableLoop (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hee : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hbf : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.BlockForm.entryLabel) BlockFormPre BlockFormPost)
    (has : ∀ f g, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.FormBufAddScaled.entryLabel)
      (FormBufAddScaledPre f g) (FormBufAddScaledPost f g))
    (hpw : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.PaddingWeight.entryLabel) PaddingWeightPre PaddingWeightPost)
    (hev : ∀ f, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f))
    {j : Nat} (hj : j < bl.length) {m : MachineData} (hst : TableAt h j m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k+b26Offset) ∧ TableDone h st.data)
      ⟨m, Host.addrOf (k+b13Offset)⟩ := by
  refine turnA hp h hee hj hst fun m1 h1 hx1 hG1 ↦ ?_
  refine turnB hp h hbf hj h1 hx1 hG1 fun m2 h2 hx2 hfb2 hG2 ↦ ?_
  refine turnC hp h has hj h2 hx2 hfb2 hG2 fun m3 h3 hx3 hfb3 hG3 ↦ ?_
  refine turnD hp h hpw hj h3 hx3 hfb3 hG3 fun m4 h4 hx4 hy4 hfb4 hG4 ↦ ?_
  refine turnE hp h hmul hev hj h4 hx4 hy4 hfb4 hG4 fun m5 h5 hx5 hy5 hG5 ↦ ?_
  refine turnF hp h hmul h5 hx5 hy5 hG5 fun m6 h6 hx6 hG6 ↦ ?_
  refine Eventually.bind (turnG hp h hj h6 hx6 hG6) fun st ⟨ht, he⟩ ↦ ?_
  rcases st with ⟨d, pc⟩
  rcases he with ⟨hp', hj'⟩ | ⟨hp', hj'⟩
  · change pc = Host.addrOf (k+b13Offset) at hp'
    subst pc
    exact tableLoop hp h hee hmul hbf has hpw hev hj' ht
  · have hd : TableAt h bl.length d := by rw [← hj']; exact ht
    exact .done _ ⟨hp', hd⟩
termination_by bl.length - j

end
end NativeRustcVmX64.Bus.AccumulateSide
