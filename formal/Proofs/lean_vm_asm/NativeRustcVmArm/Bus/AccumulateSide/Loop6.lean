module

public import NativeRustcVmArm.Bus.AccumulateSide.Loop5
public import Bridge.NativeRustcVmArm.Code.Vm.Evaluate.Names

/-! Multiply by the padding weight, then evaluate the scratch form at the padding row. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm.Transcript (off)

public section

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW} {k : Nat}

theorem tablePaddingMul (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {j : Nat} {m : MachineData} (hst : St m0 (TV SL m0 L rows bl Fm j) tablePadKept m)
    (hg : FormBufAt m.dmem m0.regs.X2.toBitVec (gf m0 (BA L rows bl) j))
    (hsel : NativeRustcVm.EWAt m.dmem (frameWord m0 248) (tsl SL m0 j))
    (hpw : NativeRustcVm.EWAt m.dmem (frameWord m0 224) (pw m0 (BA L rows bl) j))
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm (j + 1)).1)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (TV SL m0 L rows bl Fm j) tablePadKept m' →
      FormBufAt m'.dmem m0.regs.X2.toBitVec (gf m0 (BA L rows bl) j) →
      NativeRustcVm.EWAt m'.dmem (frameWord m0 176) (sp1 SL m0 (BA L rows bl) j) →
      FormsAt m'.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm (j + 1)).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b31Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b30Offset)⟩ := by
  have hwf := wf0 h hst.fr.kept
  have hh := hst.lift (by native_decide) 0 []
  refine St.run (A := 0) (rs := []) (sz := [368]) h.stack rfl
    (b30_in_code.trans hp.1 (by simp [b30])) run_b30 hst.fr hh hwf (matchF h hst.fr.sp)
    rfl (by native_decide) (D' := tablePadKept) (E := []) (by native_decide) (by native_decide)
    (fun _ _ ↦ holds_nil _ _ _) ?_
  intro st hs pc hf
  have hm : st.data.dmem = m.dmem := hs.dmem_eq hwf rfl
  have hs' : St m0 (TV SL m0 L rows bl Fm j) tablePadKept st.data := by
    simpa only [List.append_nil] using hf
  rw [show k + b30Offset + b30.length = k + b31Offset by rw [Nat.add_assoc, b30_next]] at pc
  refine St.mulLocalFrame h hmul hs' (o := 176) (a := 248) (b := 224)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) pc
    (hs.regs .X0 _ rfl) (hs.regs .X1 _ rfl) (hs.regs .X2 _ rfl) (hm.symm ▸ hsel) (hm.symm ▸ hpw)
    fun m' hst' hv hc ↦ ?_
  have he := sameLocalCall h.stack hs'.fr.sp le_mul (by native_decide) hc
  exact cont m' hst' (tableScratchOnStack h he (hm.symm ▸ hg)) hv (tableFormsOnStack h he (hm.symm ▸ hG))

theorem tableEvaluate (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hev : ∀ f, Spec (Labels.label NativeRustcVmArm.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f))
    {j : Nat} (hj : j < bl.length) {m : MachineData} (hst : St m0 (TV SL m0 L rows bl Fm j) tablePadKept m)
    (hg : FormBufAt m.dmem m0.regs.X2.toBitVec (gf m0 (BA L rows bl) j))
    (hmul : NativeRustcVm.EWAt m.dmem (frameWord m0 176) (sp1 SL m0 (BA L rows bl) j))
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm (j + 1)).1)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (TV SL m0 L rows bl Fm j) tablePadKept m' →
      NativeRustcVm.EWAt m'.dmem (frameWord m0 176) (sp1 SL m0 (BA L rows bl) j) →
      NativeRustcVm.EWAt m'.dmem (frameWord m0 224) (ev m0 (BA L rows bl) j) →
      FormsAt m'.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm (j + 1)).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b32Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b31Offset)⟩ := by
  let f := gf m0 (BA L rows bl) j
  let o := (blk (BA L rows bl) j).owner
  have hown : o < 6 := blockOwner h hj
  have hwf := wf0 h hst.fr.kept
  have hh := hst.lift (by native_decide) 0 []
  refine St.run (A := 0) (rs := []) (sz := [368]) h.stack rfl
    (b31_in_code.trans hp.1 (by simp [b31])) run_b31 hst.fr hh hwf (matchF h hst.fr.sp)
    rfl (by native_decide) (D' := tablePadKept) (E := []) (by native_decide) (by native_decide)
    (fun _ _ ↦ holds_nil _ _ _) ?_
  intro st hs pc hf
  have hm : st.data.dmem = m.dmem := hs.dmem_eq hwf rfl
  have hs' : St m0 (TV SL m0 L rows bl Fm j) tablePadKept st.data := by
    simpa only [List.append_nil] using hf
  have h0 : st.data.regs.X0.toBitVec = frameWord m0 224 := hs.regs .X0 _ rfl
  have h1 : st.data.regs.X1.toBitVec = off m0.regs.X2.toBitVec 8 := by
    change (st.data.regs.getXReg .X1).toBitVec = _
    rw [hs.regs .X1 _ rfl, Holds.evc hh (i := 47) (by native_decide)]
    rfl
  have h2 : st.data.regs.X2.toNat = f.size := by
    change (st.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [hs.regs .X2 _ rfl, Holds.evc hh (i := 46) (by native_decide), UInt64.toNat_toBitVec]
    have hf : f.size ≤ 247 := hg.len_le
    exact UInt64.toNat_ofNat_of_lt' (by change f.size < 2 ^ 64; omega)
  have h3 : st.data.regs.X3.toBitVec = NativeRustcVmArm.rodataAddr .padding +
      BitVec.ofNat 64 (24 * (tableWord o 2).toNat) := by
    change (st.data.regs.getXReg .X3).toBitVec = _
    rw [hs.regs .X3 _ rfl, Holds.evc hh (i := 48) (by native_decide)]
    rfl
  have h4 : st.data.regs.X4.toNat = (tableWord o 3).toNat := by
    change (st.data.regs.getXReg .X4).toBitVec.toNat = _
    rw [hs.regs .X4 _ rfl, Holds.evc hh (i := 45) (by native_decide)]
    rfl
  have hsro := callee_rodata h hs'.fr le_ev
  obtain ⟨hpad, hev'⟩ := padding_slice hsro hown h3 h4
  have ht := formScratchTerms h hg.len_le
  have hmapped := frame_operand h hs'.fr (o := 224) (n := 24) (by native_decide) (by native_decide) le_ev
  have hpre : EvaluatePre f st.data := by
    refine ⟨hs'.fr.stackOk h.stack (by native_decide) le_ev, h2, ?_, ?_, ?_, hpad, h0 ▸ hmapped.1, h0 ▸ hmapped.2⟩
    · rw [h1, hm]; exact hg.terms
    · rw [h1, h2]; exact Bus.Fr.readable hs'.fr ht.1
    · rw [h1, h2]; exact Bus.Fr.offStack hs'.fr h.stack ht.2 le_ev
  rw [show k + b31Offset + b31.length = k + b32Offset by rw [Nat.add_assoc, b31_next]] at pc
  refine St.call h hs' le_ev (lo := 224) (n := 24) (by native_decide) (by native_decide) (hev f) pc hpre ?_ ?_
  · intro m' hq
    have hc : Changes st.data m' evaluateStack (frameWord m0 224) 24 := h0 ▸ hq.2.1
    exact ⟨NativeRustcVm.SameOutside.mono hc fun _ hq ↦ hq.elim (fun hq ↦ .inr (.inl hq)) .inl, hq.2.2⟩
  · intro m' hf hq _
    have hc : Changes st.data m' evaluateStack (frameWord m0 224) 24 := h0 ▸ hq.2.1
    have hr := hq.1
    rw [h0, hev'] at hr
    exact cont m' hf (tableLocalApart h hs'.fr.sp le_ev (by native_decide) (by native_decide) (.inl (by native_decide)) hc (hm.symm ▸ hmul))
      hr (tableFormsOnStack h (sameLocalCall h.stack hs'.fr.sp le_ev (by native_decide) hc) (hm.symm ▸ hG))

end
end NativeRustcVmArm.Bus.AccumulateSide
