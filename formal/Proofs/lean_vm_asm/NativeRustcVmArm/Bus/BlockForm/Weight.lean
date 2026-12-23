module

public import NativeRustcVmArm.Bus.BlockForm.Span
public import NativeRustcVm.Tables.Same

namespace NativeRustcVmArm.Bus.BlockForm

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.BlockForm
open NativeRustcVmArm.Layout (infix_of)
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (ewOf)

set_option linter.concreteInstances false
public section
variable [Host] {k : Nat}

abbrev loopRegs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25]
abbrev weight (m : MachineData) (j : Nat) : EW := (slice m m.regs.X1 m.regs.X2).getD j 0

private theorem weight_form {m : MachineData} (h : BlockFormPre m) {d d' : Mem 64} {f : FormW}
    (hs : SameOutside d d' (InRange (base m 96) 24)) (hf : FormBufAt d (output m) f) :
    FormBufAt d' (output m) f := by
  have hn := h.2.2.2.2.1.1.2
  have hn' : (output m).toNat + formBufBytes ≤ 2 ^ 64 := hn
  exact NativeRustcVm.Tables.FormBufAt.of_same hf (Same.of_sameOutside hs fun i hi hq ↦
    outs_frame h _ (NativeRustcVm.inRange_add hi (by omega))
      (inRange_local (F := 96) (N := 96) (o := 0) (n := 24) (frame_le.trans h.1.2.1) le_rfl
        (by native_decide) (by simpa using hq)))

private theorem weight_at {m st : MachineData} (hpre : BlockFormPre m) (hf : Frame m st)
    {j : Nat} (hj : j < m.regs.X2.toNat) :
    weight m j = ewOf st.dmem (m.regs.X1.toBitVec + BitVec.ofNat 64 (24 * j)) := by
  obtain ⟨hS, _, _, hW, hFo, _, hFW, _⟩ := hpre
  have hs := Bus.Fr.slice_eq hf hS hW fun i hi ↦
    (NativeRustcVm.Apart.symm hFW).not_inRange_add hW.1.2 hFo.1.2 hi
  unfold weight
  rw [← hs]
  unfold slice
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_eq_getElem (by simpa using hj), Option.getD_some, NativeRustcVm.getElem_ewsOf]

/-- The selected weight is copied as three limbs (or zeroed) before `add_scaled`. -/
theorem stageWeight (hp : Placed code k) {m : MachineData} (hpre : BlockFormPre m)
    {j : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b11Offset))
    (hf : Frame m st.data) (hx20 : st.data.regs.getXReg .X20 = m.regs.X2)
    (hx21 : (st.data.regs.getXReg .X21).toBitVec = m.regs.X1.toBitVec + BitVec.ofNat 64 (24 * j))
    (hx24 : (st.data.regs.getXReg .X24).toNat = j)
    (hg : FormBufAt st.data.dmem (output m) (g m j)) {R : MachineState → Prop}
    (next : ∀ st', st'.pc = Host.addrOf (k + b7Offset) → Frame m st'.data →
      KeepRegs loopRegs st.data st'.data → st'.data.regs.getXReg .X2 = st.data.regs.getXReg .X0 →
      st'.data.regs.getXReg .X4 = st.data.regs.getXReg .X1 →
      FormBufAt st'.data.dmem (output m) (g m j) →
      ewOf st'.data.dmem (base m 96) = weight m j → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have ⟨hS, _, _, hW, _, _, _, _⟩ := hpre
  have hN := hS.2.1
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) run_b11 (Env.wf_nil _) hpc
    (match_nil _) fun st1 hm1 hpc1 ↦ ?_
  have hf1 := Fr.ofBlock hf (match_nil _) hm1 (Env.wf_nil _) rfl rfl rfl (ofBlock_keep (by native_decide))
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have hg1 : FormBufAt st1.data.dmem (output m) (g m j) := by rw [hd1]; exact hg
  have K1 : KeepRegs loopRegs st.data st1.data := KeepRegs.of_block hm1 rfl
  have e2 : st1.data.regs.getXReg .X2 = st.data.regs.getXReg .X0 := mov_reg hm1 rfl
  have e4 : st1.data.regs.getXReg .X4 = st.data.regs.getXReg .X1 := mov_reg hm1 rfl
  obtain ⟨hT, hF⟩ := pc_of_cond hpc1
  have cmp : (SBool.cmp .ult .W64 (.reg .X24) (.reg .X20)).eval (Env.ofMachine st.data []) =
      decide (j < m.regs.X2.toNat) := by rw [eval_ult_reg, hx24, hx20]
  by_cases hj : j < m.regs.X2.toNat
  · let a := m.regs.X1.toBitVec + BitVec.ofNat 64 (24 * j)
    have hbase : m.regs.X1.toBitVec.toNat + 24 * m.regs.X2.toNat ≤ 2 ^ 64 := hW.1.2
    have ha : a.toNat = m.regs.X1.toBitVec.toNat + 24 * j := NativeRustcVm.toNat_add_ofNat (by omega)
    have hr : Readable m a 24 := ⟨fun i hi ↦ by
      change (m.dmem.get? (a + BitVec.ofNat 64 i)).isSome = true
      rw [NativeRustcVm.addr_add_add]; exact hW.1.1 _ (by omega), by
      change a.toNat + 24 ≤ 2 ^ 64; omega⟩
    have hap : OffStack m a 24 blockFormStack :=
      NativeRustcVm.Apart.mono hW.2 (by omega) (by omega) le_rfl le_rfl
    have hwf := Bus.wf_frame2 hS frame_le hf1.kept hr hap
    have hm : Match (Env.ofMachine st1.data [(base m 96, 96), (a, 24)]) s6 st1.data :=
      match_ofMachine ⟨rfl, fun _ ↦ Bus.base_aligned hS frame_le rfl, rfl, nofun, trivial⟩
        (by simpa [Sym.eval] using hf1.sp) ⟨by simpa [Sym.eval, K1 _ (by simp : XReg.X21 ∈ loopRegs)] using hx21,
          trivial⟩ trivial trivial trivial
    refine exec_at (infix_of b6_in_code (by simp [b6]) hp) run_b6 hwf
      ((hT (by rw [cmp, decide_eq_true hj])).trans (lbl_4 hp)) hm fun st2 hm2 hpc2 ↦ ?_
    have hf2 := Fr.ofBlockW hf1 hm hm2 hwf rfl rfl (ofBlock_keep (by native_decide)) rfl frame_le hN slots_le
      (fun w hw ↦ .inl ((show ∀ w ∈ (after b6 s6).mem,
        w.r = 0 ∧ w.off + w.n ≤ 96 ∧ ∀ p ∈ slots, w.off + w.n ≤ p.1 ∨ p.1 + 8 ≤ w.off by native_decide) w hw))
    have K2 : KeepRegs (.X2 :: .X4 :: loopRegs) st1.data st2.data := KeepRegs.of_block' hm hm2 rfl
    have hs := same_of_writes_in hm2 hwf (r := 0) (lo := 0) (hi := 24) rfl
      (Bus.frame_mapped hS frame_le).2 (by native_decide) (by native_decide) (by native_decide)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.sub_zero] at hs
    refine next st2 hpc2 hf2 (K1.trans fun r hr ↦ K2 r (by simp [hr]))
      ((K2 _ (by simp)).trans e2) ((K2 _ (by simp)).trans e4) (weight_form hpre hs hg1) ?_
    rw [weight_at hpre hf1 hj]
    apply NativeRustcVm.ewOf_of_ewAt
    rw [NativeRustcVm.ewAt_iff]
    simp only [NativeRustcVm.ewOf]
    exact ⟨by simpa [Sym.eval, load_eq_wordOf, a] using
        (wordAt_write hm2 (r := 0) (o := 0) (v := .load 1 0 8) rfl (by native_decide) (by native_decide)),
      by simpa [Sym.eval, load_eq_wordOf, a] using
        (wordAt_write hm2 (r := 0) (o := 8) (v := .load 1 8 8) rfl (by native_decide) (by native_decide)),
      by simpa [Sym.eval, load_eq_wordOf, a] using
        (wordAt_write hm2 (r := 0) (o := 16) (v := .load 1 16 8) rfl (by native_decide) (by native_decide))⟩
  · have hwf := Bus.wf_frame hS frame_le hf1.kept
    have hm := Bus.match_frame hS frame_le rfl hf1.sp
    refine exec_at (infix_of b12_in_code (by simp [b12]) hp) run_b12 hwf
      (hF (by rw [cmp, decide_eq_false hj])) hm fun st2 hm2 hpc2 ↦ ?_
    have hf2 := Fr.ofBlockW hf1 hm hm2 hwf rfl rfl (ofBlock_keep (by native_decide)) rfl frame_le hN slots_le
      (fun w hw ↦ .inl ((show ∀ w ∈ (after b12 sF).mem,
        w.r = 0 ∧ w.off + w.n ≤ 96 ∧ ∀ p ∈ slots, w.off + w.n ≤ p.1 ∨ p.1 + 8 ≤ w.off by native_decide) w hw))
    have K2 : KeepRegs (.X2 :: .X4 :: loopRegs) st1.data st2.data := KeepRegs.of_block hm2 rfl
    have hs := same_of_writes_in hm2 hwf (r := 0) (lo := 0) (hi := 24) rfl
      (Bus.frame_mapped hS frame_le).2 (by native_decide) (by native_decide) (by native_decide)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.sub_zero] at hs
    simp only [PcOk] at hpc2
    refine next st2 (hpc2.trans (lbl_5 hp)) hf2 (K1.trans fun r hr ↦ K2 r (by simp [hr]))
      ((K2 _ (by simp)).trans e2) ((K2 _ (by simp)).trans e4) (weight_form hpre hs hg1) ?_
    have hz : weight m j = 0 := by
      simp only [weight, slice, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        List.getElem?_eq_none (show (NativeRustcVm.ewsOf m.dmem m.regs.X1.toBitVec m.regs.X2.toNat).length ≤ j by
          simpa using hj), Option.getD_none]
    rw [hz]
    apply NativeRustcVm.ewOf_of_ewAt
    rw [NativeRustcVm.ewAt_iff]
    change NativeRustcVm.WordAt _ (base m 96) 0 ∧ NativeRustcVm.WordAt _ (base m 96 + 8#64) 0 ∧
      NativeRustcVm.WordAt _ (base m 96 + 16#64) 0
    exact ⟨by simpa [Sym.eval] using
        (wordAt_write hm2 (r := 0) (o := 0) (v := .lit 0) rfl (by native_decide) (by native_decide)),
      by simpa [Sym.eval] using
        (wordAt_write hm2 (r := 0) (o := 8) (v := .lit 0) rfl (by native_decide) (by native_decide)),
      by simpa [Sym.eval] using
        (wordAt_write hm2 (r := 0) (o := 16) (v := .lit 0) rfl (by native_decide) (by native_decide))⟩

end
end NativeRustcVmArm.Bus.BlockForm
