module

public import NativeRustcVmArm.Bus.AccumulateSide.Loop8

/-! Compose the cubic table-loop blocks, with a decreasing count of remaining blocks. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout

public section

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW} {k : Nat}

/-- Starting at the selector of turn `j`, accumulate each remaining block and stop at `b36`. -/
theorem tableLoop (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hee : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hbf : Spec (Labels.label NativeRustcVmArm.Vm.BlockForm.entryLabel) BlockFormPre BlockFormPost)
    (has : ∀ f g, Spec (Labels.label NativeRustcVmArm.Vm.FormBufAddScaled.entryLabel)
      (FormBufAddScaledPre f g) (FormBufAddScaledPost f g))
    (hpw : Spec (Labels.label NativeRustcVmArm.Vm.PaddingWeight.entryLabel) PaddingWeightPre PaddingWeightPost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hev : ∀ f, Spec (Labels.label NativeRustcVmArm.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f))
    {R : MachineState → Prop}
    (cont : ∀ m', Fr m0 F N slots keep (outs m0) m' →
      Holds (rsA m0) (totalValues m0 (kn SL m0 (cK SL m0)) (onesT SL (ptA m0) bl.length)
        (sta SL m0 (BA L rows bl) Fm bl.length).2) totalSlots m' →
      FormsAt m'.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm bl.length).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b36Offset)⟩)
    (j : Nat) (hj : j < bl.length) (m : MachineData)
    (hst : St m0 (TV SL m0 L rows bl Fm j) tableHead m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm j).1) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b23Offset)⟩ := by
  refine tableSelector hp h hee hj hst hG fun _ hs hsel hG ↦ ?_
  refine tableForm hp h hbf hj hs hsel hG fun _ hs hg hsel hG ↦ ?_
  refine tableFormTag hp h hs fun _ hs hd ↦ ?_
  refine tableOwnerCheck hp h hj hs fun _ hs hd' ↦ ?_
  have he := hd'.trans hd
  refine tableAddForm hp h has hj hs (he.symm ▸ hg) (he.symm ▸ hsel) (he.symm ▸ hG) fun _ hs hg hsel hG ↦ ?_
  refine tableAddTag hp h hs fun _ hs hd ↦ ?_
  refine tablePaddingWeight hp h hpw hj hs (hd.symm ▸ hg) (hd.symm ▸ hsel) (hd.symm ▸ hG)
    fun _ hs hg hsel hpval hG ↦ ?_
  refine tablePaddingMul hp h hmul hs hg hsel hpval hG fun _ hs hg hsp hG ↦ ?_
  refine tableEvaluate hp h hev hj hs hg hsp hG fun _ hs hsp hv hG ↦ ?_
  refine tableTerm hp h hmul hs hsp hv hG fun _ hs ht hG ↦ ?_
  refine tableLatch hp h hj hs ht hG ?_ ?_
  · intro m' hj' hs hG
    exact tableLoop hp h hee hbf has hpw hmul hev cont (j + 1) hj' m' hs hG
  · intro m' he hs hG
    refine tableExitJump hp h hs fun m'' hs hd ↦ ?_
    have heq : Holds (rs0 m0) (totalValues m0 (kn SL m0 (cK SL m0)) (onesT SL (ptA m0) bl.length)
        (sta SL m0 (BA L rows bl) Fm bl.length).2) totalSlots m'' := by
      intro p hp
      simp only [totalSlots, List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hs.hd _ (by native_decide)
      · exact hs.hd _ (by native_decide)
      · exact hs.hd _ (by native_decide)
      · exact (hs.hd (.load 0 168 8, 127) (by native_decide)).trans (by rw [← he]; rfl)
      · exact (hs.hd (.reg .X29, 128) (by native_decide)).trans (by rw [← he]; rfl)
      · exact (hs.hd (.load 0 160 8, 129) (by native_decide)).trans (by rw [← he]; rfl)
      · exact (hs.hd (.reg .X11, 130) (by native_decide)).trans (by rw [← he]; rfl)
      · exact (hs.hd (.reg .X23, 131) (by native_decide)).trans (by rw [← he]; rfl)
      · exact (hs.hd (.reg .X22, 132) (by native_decide)).trans (by rw [← he]; rfl)
      · exact hs.hd _ (by native_decide)
    exact cont m'' hs.fr (Holds.reg0 heq (by native_decide) rfl) (he ▸ hd.symm ▸ hG)
termination_by bl.length - j

decreasing_by omega

end
end NativeRustcVmArm.Bus.AccumulateSide
