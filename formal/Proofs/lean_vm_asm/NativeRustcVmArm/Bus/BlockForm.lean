module

public import NativeRustcVmArm.Bus.BlockForm.Start
public import NativeRustcVmArm.Bus.BlockForm.Weight
public import Bridge.NativeRustcVmArm.Code.Vm.FormBufAddScaled.Names
public import Bridge.NativeRustcVmArm.Code.Vm.FormTerms.Names

/-! `block_form` initializes a constant in the caller's scratch buffer, then folds the forms of
its tuple span. Each turn stages a 24-byte weight before adding the packed 32-byte terms. -/

namespace NativeRustcVmArm.Bus.BlockForm

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.BlockForm
open NativeRustcVmArm.Layout (infix_of)
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (ewOf)

set_option linter.concreteInstances false
public section
variable [Host] {k : Nat}

abbrev FormTerms := Spec (Labels.label NativeRustcVmArm.Vm.FormTerms.entryLabel) FormTermsPre FormTermsPost
abbrev AddScaled := ∀ f o, Spec (Labels.label NativeRustcVmArm.Vm.FormBufAddScaled.entryLabel)
  (FormBufAddScaledPre f o) (FormBufAddScaledPost f o)

private abbrev Advance (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) :=
  Post m st ∨ (st.pc = Host.addrOf (k + b9Offset) ∧ Inv m (j + 1) st.data ∧ j < (tsp m).len)

private theorem advance (hp : Placed code k) {m : MachineData} (hpre : BlockFormPre m)
    {j : Nat} (hj : j < (tsp m).len) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b8Offset)) (hf : Frame m st.data)
    (h19 : st.data.regs.getXReg .X19 = m.regs.X4) (h20 : st.data.regs.getXReg .X20 = m.regs.X2)
    (h21 : (st.data.regs.getXReg .X21).toBitVec = m.regs.X1.toBitVec + BitVec.ofNat 64 (24 * j))
    (h22 : (st.data.regs.getXReg .X22).toNat = (tsp m).start + j)
    (h23 : (st.data.regs.getXReg .X23).toNat = (tsp m).start + (tsp m).len)
    (h24 : (st.data.regs.getXReg .X24).toNat = j) (h25 : (st.data.regs.getXReg .X25).toNat = (tsp m).len)
    (hres : if (g m (j + 1)).size ≤ formCap then
        st.data.regs.X0 = 1 ∧ FormBufAt st.data.dmem (output m) (g m (j + 1))
      else st.data.regs.X0 = 0) : Eventually (step1 Host.exe) (Advance k m j) st := by
  have hend := tsp_end hpre.2.2.1
  refine exec_at (infix_of b8_in_code (by simp [b8]) hp) run_b8 (Env.wf_nil _) hpc
    (match_nil _) fun st1 hm1 hpc1 ↦ ?_
  have hf1 := Fr.ofBlock hf (match_nil _) hm1 (Env.wf_nil _) rfl rfl rfl (ofBlock_keep (by native_decide))
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have K : KeepRegs [.X19, .X20, .X22, .X23, .X25] st.data st1.data := KeepRegs.of_block hm1 rfl
  obtain ⟨hT, hF⟩ := pc_of_cond hpc1
  by_cases hfit : (g m (j + 1)).size ≤ formCap
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hfit)] at hres
    obtain ⟨h0, hg⟩ := hres
    have hpc1' := hF (by
      sym_simp
      simp only [Env.ofMachine_regs, show st.data.regs.getXReg .X0 = 1 from h0]
      native_decide)
    have e8 := hm1.regs .X8 _ rfl
    have e24 := hm1.regs .X24 _ rfl
    have e21 := hm1.regs .X21 _ rfl
    sym_simp at e8 e24 e21
    simp only [Env.ofMachine_regs] at e8 e24 e21
    refine .done _ (.inr ⟨hpc1', ⟨hf1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hd1]; exact hg⟩, hj⟩)
    · rw [K _ (by simp), h19]
    · rw [K _ (by simp), h20]
    · rw [e21, h21, NativeRustcVm.addr_add_add, Nat.mul_succ]
    · rw [K _ (by simp), h23]
    · rw [← UInt64.toNat_toBitVec, e24, BitVec.toNat_add, UInt64.toNat_toBitVec, h24]
      change (j + 1) % 2 ^ 64 = j + 1
      omega
    · rw [K _ (by simp), h25]
    · rw [← UInt64.toNat_toBitVec, e8, BitVec.toNat_add, UInt64.toNat_toBitVec, h22]
      change ((tsp m).start + j + 1) % 2 ^ 64 = (tsp m).start + (j + 1)
      omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hfit)] at hres
    have hpc1' := hT (by
      sym_simp
      simp only [Env.ofMachine_regs, show st.data.regs.getXReg .X0 = 0 from hres]
      native_decide)
    refine Eventually.mono (finish hp hpre (hpc1'.trans (lbl_9 hp)) hf1 ?_) fun _ h ↦ Or.inl h
    have hfull : ¬(g m (tsp m).len).size ≤ formCap := fun h ↦
      hfit ((size_le_bf _ _ _ (by omega : j + 1 ≤ (tsp m).len)).trans h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hfull), K _ (by simp), K _ (by simp), h22, h23]
    omega

private theorem step (hp : Placed code k) (hft : FormTerms) (hadd : AddScaled)
    {m : MachineData} (hpre : BlockFormPre m) {j : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b9Offset)) (hI : Inv m j st.data) :
    Eventually (step1 Host.exe) (Advance k m j) st := by
  have ⟨hS, hR, htu, _, hFo, hFA, _, _⟩ := hpre
  have hN := hS.2.1
  have hend := tsp_end htu
  have hjl := hI.le
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) run_b9 (Env.wf_nil _) hpc
    (match_nil _) fun st1 hm1 hpc1 ↦ ?_
  have hf1 := Fr.ofBlock hI.frame (match_nil _) hm1 (Env.wf_nil _) rfl rfl rfl (ofBlock_keep (by native_decide))
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have K1 : KeepRegs [.X19, .X20, .X21, .X23, .X24, .X25] st.data st1.data := KeepRegs.of_block hm1 rfl
  have e22 : (st1.data.regs.getXReg .X22).toNat = (tsp m).start + j := by
    rw [mov_reg hm1 (r' := .X8) rfl, hI.x8]
  have hg1 : FormBufAt st1.data.dmem (output m) (g m j) := by rw [hd1]; exact hI.form
  have hc : (SBool.cmp .eq .W64 (.reg .X25) (.reg .X24)).eval (Env.ofMachine st.data []) =
      decide ((tsp m).len = j) := by rw [eval_eq_reg, hI.x25, hI.x24]
  obtain ⟨hT, hF⟩ := pc_of_cond hpc1
  by_cases hl : (tsp m).len = j
  · refine Eventually.mono (finish hp hpre ((hT (by rw [hc, decide_eq_true hl])).trans (lbl_9 hp)) hf1 ?_)
      fun _ h ↦ Or.inl h
    rw [← hl] at hg1
    rw [ite_eq_left_of_eq_true _ _ (eq_true hg1.len_le), K1 _ (by simp), hI.x23, e22, hl]
    exact ⟨le_rfl, by rw [← hl]; exact hg1⟩
  · have hj : j < (tsp m).len := by omega
    refine exec_at (infix_of b10_in_code (by simp [b10]) hp) run_b10 (Env.wf_nil _)
      (hF (by rw [hc, decide_eq_false hl])) (match_nil _) fun st2 hm2 hpc2 ↦ ?_
    have hf2 := Fr.ofBlock hf1 (match_nil _) hm2 (Env.wf_nil _) rfl rfl rfl (ofBlock_keep (by native_decide))
    have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq (Env.wf_nil _) rfl
    have K2 : KeepRegs loopRegs st1.data st2.data := KeepRegs.of_block hm2 rfl
    have e0 : st2.data.regs.X0.toNat = (tsp m).start + j := by
      change (st2.data.regs.getXReg .X0).toNat = _
      rw [mov_reg hm2 (r' := .X22) rfl, e22]
    refine Fr.leaf hf2 hN terms_le keep_callee slots_le (outs_frame hpre) hft
      (fun _ _ h ↦ ⟨NativeRustcVm.SameOutside.mono h.2.2.2.1 fun _ h ↦ h.elim, h.2.2.2.2⟩) hpc2
      (Bus.Fr.rodataAt hf2 hR hN terms_le (outs_rodata hpre)) fun m3 hf3 hq3 cs3 ↦ ?_
    obtain ⟨hn3, ht3, hi3, hs3, _⟩ := hq3
    rw [e0] at hn3 ht3 hi3
    have hd3 := (dmem_eq_of_same hs3).trans hd2
    have K3 : KeepRegs loopRegs st1.data m3 := K2.trans (KeepRegs.of_call cs3 rfl)
    refine stageWeight hp hpre (j := j) rfl hf3
      (by rw [K3 _ (by simp), K1 _ (by simp), hI.x20])
      (by rw [K3 _ (by simp), K1 _ (by simp), hI.x21])
      (by rw [K3 _ (by simp), K1 _ (by simp), hI.x24])
      (by rw [hd3]; exact hg1) fun st4 hpc4 hf4 K4 e2 e4 hg4 hw4 ↦ ?_
    refine exec_at (infix_of b7_in_code (by simp [b7]) hp) run_b7 (Env.wf_nil _) hpc4
      (match_nil _) fun st5 hm5 hpc5 ↦ ?_
    have hf5 := Fr.ofBlock hf4 (match_nil _) hm5 (Env.wf_nil _) rfl rfl rfl (ofBlock_keep (by native_decide))
    have hd5 : st5.data.dmem = st4.data.dmem := hm5.dmem_eq (Env.wf_nil _) rfl
    have K5 : KeepRegs loopRegs st1.data st5.data := (K3.trans K4).trans (KeepRegs.of_block hm5 rfl)
    have e50 : st5.data.regs.X0 = m.regs.X4 := by
      change st5.data.regs.getXReg .X0 = _
      rw [mov_reg hm5 (r' := .X19) rfl, K4 _ (by simp), K3 _ (by simp), K1 _ (by simp), hI.x19]
    have e51 : st5.data.regs.X1 = m3.regs.X0 := by
      change st5.data.regs.getXReg .X1 = _
      rw [mov_reg hm5 (r' := .X2) rfl, e2]; rfl
    have e52 : st5.data.regs.X2 = m3.regs.X1 := by
      change st5.data.regs.getXReg .X2 = _
      rw [mov_reg hm5 (r' := .X4) rfl, e4]; rfl
    have e53 : st5.data.regs.X3.toBitVec = base m 96 := by
      change (st5.data.regs.getXReg .X3).toBitVec = _
      exact (hm5.regs .X3 _ rfl).trans hf4.sp
    let f := formAt ((tsp m).start + j)
    have hpos : 0 < f.size := size_formAt_pos (by omega)
    obtain ⟨kk, hkk, hka⟩ : ∃ kk, kk + f.size ≤ NativeRustcVm.Data.terms.length ∧
        m3.regs.X0.toBitVec = NativeRustcVmArm.rodataAddr .terms + BitVec.ofNat 64 (termBytes * kk) := by
      rcases hi3 with h | h
      · exact False.elim ((Nat.ne_of_gt hpos) h)
      · exact h
    have hR5 := Bus.Fr.rodataAt hf5 hR hN scaled_le (outs_rodata hpre)
    obtain ⟨hr, ho, ha⟩ := terms_ok hR5 hpos hkk hka hFA
    have ht5 : TermsAt st5.data.dmem m3.regs.X0.toBitVec f := by
      have hR3 := Bus.Fr.rodataAt hf3 hR hN scaled_le (outs_rodata hpre)
      have hs : Same m3.dmem st5.data.dmem m3.regs.X0.toBitVec (termBytes * f.size) := by
        intro i hi
        rw [hka, NativeRustcVm.addr_add_add]
        have hit : termBytes * kk + i < (NativeRustcVm.Data.Item.terms).bytes.length := by
          change _ < (NativeRustcVm.Data.terms.flatMap NativeRustcVm.Data.Term.bytes).length
          rw [NativeRustcVm.length_flatMap_const (k := termBytes) length_term_bytes, terms_length]
          have hk := hkk
          rw [terms_length] at hk
          have hb : termBytes = 32 := rfl
          rw [hb] at hi ⊢
          omega
        rw [(hR3.bytesAt .terms) _ hit, (hR5.bytesAt .terms) _ hit]
      intro i hi
      exact NativeRustcVm.Tables.TermWAt.of_same (ht3 i hi) (hs.sub (o := termBytes * i) (k := termBytes) (by
        change 32 * i + 32 ≤ 32 * f.size; omega))
    have hP5 : FormBufAddScaledPre (g m j) f st5.data := by
      refine ⟨hf5.stackOk hS rfl scaled_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [e52]; exact hn3
      · rw [e50, hd5]; exact hg4
      · rw [e51]; exact ht5
      · rw [e50]; exact Bus.Fr.readable hf5 hFo.1
      · rw [e50]; exact Bus.Fr.offStack hf5 hS hFo.2 scaled_le
      · rw [e51, e52, hn3]; exact hr
      · rw [e51, e52, hn3]; exact ho
      · rw [e50, e51, e52, hn3]; exact ha
      · rw [e53]; simpa using local_readable hS hf5 (o := 0) (n := 24) (by native_decide)
      · rw [e53]; exact local_offStack hS hf5 scaled_le
      · rw [e50, e53]; simpa using output_local hpre (o := 0) (n := 24) (by native_decide)
    refine Fr.leaf hf5 hN scaled_le keep_callee slots_le (outs_frame hpre)
      (Bus.Spec.withFact (hadd (g m j) f) fun s ↦ s.regs.X0 = m.regs.X4)
      (fun _ _ h ↦ ⟨NativeRustcVm.SameOutside.mono h.1.2.1 fun q hq ↦ hq.elim
        (fun h' ↦ .inr (by show InRange m.regs.X4.toBitVec formBufBytes q; rw [← h.2]; exact h')) .inl,
        h.1.2.2⟩) hpc5 ⟨hP5, e50⟩ fun m6 hf6 hq6 cs6 ↦ ?_
    have K6 : KeepRegs loopRegs st1.data m6 := K5.trans (KeepRegs.of_call cs6 rfl)
    have hres := hq6.1.1
    have hg : (g m j).addScaled f (ewOf st5.data.dmem st5.data.regs.X3.toBitVec) = g m (j + 1) := by
      rw [hd5, e53, hw4]; exact (bf_succ _ _ _ _).symm
    rw [hg, e50] at hres
    refine advance hp hpre hj rfl hf6 ?_ ?_ ?_ ?_ ?_ ?_ ?_ hres
    · rw [K6 _ (by simp), K1 _ (by simp), hI.x19]
    · rw [K6 _ (by simp), K1 _ (by simp), hI.x20]
    · rw [K6 _ (by simp), K1 _ (by simp), hI.x21]
    · rw [K6 _ (by simp), e22]
    · rw [K6 _ (by simp), K1 _ (by simp), hI.x23]
    · rw [K6 _ (by simp), K1 _ (by simp), hI.x24]
    · rw [K6 _ (by simp), K1 _ (by simp), hI.x25]

/-- The placed ARM `block_form` implements its callable contract. -/
theorem blockForm_spec (hp : Placed code k) (hmc : Copy) (hft : FormTerms) (hadd : AddScaled) :
    Spec (Labels.label entryLabel) BlockFormPre BlockFormPost := by
  intro m hpre
  refine start hp hmc hpre fun st hpc hi ↦ ?_
  refine Sym.loop (fun n st' ↦ st'.pc = Host.addrOf (k + b9Offset) ∧ ∃ j, (tsp m).len - j = n ∧
    Inv m j st'.data) (fun n st' ⟨hpc', j, hn, hI⟩ ↦ ?_) ⟨hpc, 0, rfl, hi⟩
  refine Eventually.mono (step hp hft hadd hpre hpc' hI) fun st'' h ↦ ?_
  rcases h with h | ⟨hpc'', hI', hlt⟩
  · exact Or.inl h
  · exact Or.inr ⟨(tsp m).len - (j + 1), by omega, hpc'', j + 1, rfl, hI'⟩

end
end NativeRustcVmArm.Bus.BlockForm
