module

public import NativeRustcVmArm.Arrays.MultilinearEvalByOfMultilinearEval.Step

/-! `multilinear_eval_by` on AArch64: a streaming reduction through at most five dimensions.
The current cubic value is in the caller's indirect result slot. The prologue initializes
five pending flags, the carry sites call `EW::mul` on 24-byte arguments, and the epilogue
restores SP and the saved registers. -/

namespace NativeRustcVmArm.Arrays.MleOfMultilinearEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval
open NativeRustcVmArm.Arrays.MleFrame NativeVm.Model
open NativeRustcVm (EWAt wordOf)
open NativeRustcVm.Mle (stream)

set_option linter.concreteInstances false

private theorem prologue :
    (after b0 entryS).sp = .ptr 0 0 ∧
    (∀ q ∈ slots, q.1 + 8 ≤ F ∧ ∀ i < 8, findWrite 0 (q.1 + i) (after b0 entryS).mem = some (.reg q.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ F) ∧
    (∀ j < 5, findWrite 0 (flagAt j) (after b0 entryS).mem = some (.lit 0, 0)) := by native_decide

private theorem initStores :
    (∀ w ∈ (after b2 frameS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    (∀ q < 8, findWrite 0 (8 + q) (after b2 frameS).mem = some (.ptr 0 120, q)) ∧
    (∀ q < 8, findWrite 0 (16 + q) (after b2 frameS).mem = some (.ptr 0 96, q)) := by native_decide

private theorem flagInit [Labels] {m st : MachineData}
    (hm : Match (frameEnv m m F) (after b0 entryS) st) :
    ∀ j < 5, st.dmem.get? (loc (fb m) (flagAt j)) = some 0 := by
  intro j hj
  exact byteWrite hm (r := 0) rfl (Nat.lt_of_le_of_lt (Nat.sub_le ..) (by native_decide))
    (by native_decide) (prologue.2.2.2 j hj)

private theorem ptrInit [Labels] {m s t : MachineData} {o p : Nat}
    (hm : Match (frameEnv m s F) (after b2 frameS) t) (ho : o + 8 ≤ F)
    (hw : ∀ q < 8, findWrite 0 (o + q) (after b2 frameS).mem = some (.ptr 0 p, q)) :
    (wordOf t.dmem (loc (fb m) o)).toBitVec = loc (fb m) p := by
  have he := Whir.Match.wordAt_write hm (r := 0) rfl ho hw
  rw [NativeRustcVm.wordOf_of_wordAt he, UInt64.toBitVec_ofBitVec]
  rfl

variable [Host] {k : Nat} {m : MachineData}

private theorem outerLoop (hp : Placed code k) (h : MleOfMultilinearEvalPre m)
    (hmul : Spec (Labels.label mulLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b5Offset)) (hl : Loop m 0 st.data)
    (hi : 0 < count m) (hpos : 0 < dim m)
    (he : pending m st.data = fun _ ↦ none) : Eventually (step1 Host.exe) (Goal m) st := by
  refine Sym.loop (fun n t ↦ t.pc = Host.addrOf (k + b5Offset) ∧ ∃ i,
    count m - i = n ∧ i < count m ∧ Loop m i t.data ∧
      stream (point m) ((entries m).drop i) (pending m t.data) = target m)
    (fun n t ⟨hpc', i, hn, hi', hl', hs⟩ ↦ ?_) ⟨hpc, 0, rfl, hi, hl, by rw [he, List.drop_zero]⟩
  refine Eventually.mono (outer hp h hmul hi' hpos hpc' hl' hs) fun t' ht' ↦ ?_
  rcases ht' with hdone | ⟨hpc', hi'', hl'', hs'⟩
  · exact .inl hdone
  · exact .inr ⟨count m - (i + 1), by omega, hpc', i + 1, rfl, hi'', hl'', hs'⟩

/-- The ARM evaluator implements the exact multilinear polynomial on its input slices. -/
public theorem mleOfMultilinearEval_spec (hp : Placed code k)
    (hmul : Spec (Labels.label mulLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost := by
  intro m h
  have hS := h.1
  have hsize : F ≤ N := by native_decide
  obtain ⟨hwf, hm⟩ := entry_match hS hsize rfl
  rw [jumpEntry hp]
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf hm fun s0 hm0 hpc0 ↦ ?_
  have he0 : Match (frameEnv m m F) (after b0 entryS) s0.data := after_eq run_b0 ▸ hm0
  have hb0 : MleFrame.Body m s0.data := Whir.Frame.of_entry hS hsize hwf he0 prologue.1 prologue.2.1
    (fun _ hr ↦ by rw [noFree] at hr; exact (List.not_mem_nil hr).elim) prologue.2.2.1
  have ho0 : s0.data.regs.X19.toBitVec = out m := hm0.regs .X19 (.reg .X0) rfl
  have hz0 := flagInit he0
  have heq : m.regs.X1.toNat = count m := congrArg UInt64.toNat h.2.1
  simp only [PcOk] at hpc0
  sym_simp at hpc0
  have hz1 : ((m.regs.getXReg .X1).toBitVec == 0#64) = true ↔ count m = 0 := by
    rw [beq_iff_eq]
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      change m.regs.X1.toNat = 0 at this
      omega
    · intro he
      apply BitVec.eq_of_toNat_eq
      change m.regs.X1.toNat = 0
      omega
  by_cases hn : count m = 0
  · exact finishZero hp h (((pc_cond hpc0).1 (hz1.mpr hn)).trans (hp.label (j := b31Offset) label_22_at))
      hb0 ho0 (target_zero hn)
  · have hi : 0 < count m := Nat.pos_of_ne_zero hn
    have hpc1 := (pc_cond hpc0).2 (fun hc ↦ hn (hz1.mp hc))
    have he := regs_eq_of hm hm0 [.X1, .X2, .X3, .X4, .X5] (by native_decide)
    have hr1 : s0.data.regs.X1 = m.regs.X3 := (he .X1 (by simp)).trans h.2.1
    have hr2 : s0.data.regs.X2 = m.regs.X2 := he .X2 (by simp)
    have hr3 : s0.data.regs.X3 = m.regs.X3 := he .X3 (by simp)
    have hr4 : s0.data.regs.X4 = m.regs.X4 := he .X4 (by simp)
    have hr5 : s0.data.regs.X5 = m.regs.X5 := he .X5 (by simp)
    have hm1 : Match (Env.ofMachine s0.data []) regsS s0.data := match_nil _
    refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) run_b1 (Env.wf_nil _) hpc1 hm1 fun s1 hm1' hpc1' ↦ ?_
    have hb1 := keepFrame hb0 hm1 hm1' (Env.wf_nil _) rfl (by native_decide) (by native_decide)
    have hd1 : s1.data.dmem = s0.data.dmem := hm1'.dmem_eq (Env.wf_nil _) (by native_decide)
    have ho1 : s1.data.regs.X19.toBitVec = out m := (hm1'.regs .X19 (.reg .X19) rfl).trans ho0
    have hs21 : s1.data.regs.X21 = m.regs.X2 := (reg_of hm1' (r := .X21) (v := .reg .X2) rfl).trans hr2
    have hs22 : s1.data.regs.X22 = m.regs.X5 := (reg_of hm1' (r := .X22) (v := .reg .X5) rfl).trans hr5
    have hs23 : s1.data.regs.X23 = m.regs.X3 := (reg_of hm1' (r := .X23) (v := .reg .X3) rfl).trans hr3
    have h1 : s1.data.regs.X1 = m.regs.X3 := (reg_of hm1' (r := .X1) (v := .reg .X1) rfl).trans hr1
    have h4 : s1.data.regs.X4 = m.regs.X4 := (reg_of hm1' (r := .X4) (v := .reg .X4) rfl).trans hr4
    simp only [PcOk] at hpc1'
    sym_simp at hpc1'
    have hz5 : ((s0.data.regs.getXReg .X5).toBitVec == 0#64) = true ↔ dim m = 0 := by
      change (s0.data.regs.X5.toBitVec == 0#64) = true ↔ _
      rw [hr5, beq_iff_eq]
      constructor
      · intro hh; exact congrArg BitVec.toNat hh
      · intro hh; exact BitVec.eq_of_toNat_eq hh
    by_cases hz : dim m = 0
    · have hpc29 := ((pc_cond hpc1').1 (hz5.mpr hz)).trans (hp.label (j := b29Offset) label_20_at)
      have hm29 : Match (Env.ofMachine s1.data []) regsS s1.data := match_nil _
      refine exec_at (b29_in_code.trans hp.1 (by simp [b29])) run_b29 (Env.wf_nil _) hpc29 hm29
        fun s2 hm2 hpc2 ↦ ?_
      simp only [PcOk] at hpc2
      sym_simp at hpc2
      have hpc30 := (pc_cond hpc2).2 (by
        show ¬((s1.data.regs.getXReg .X23).toBitVec == 0#64) = true
        rw [beq_iff_eq]
        intro hh
        exact hn ((congrArg UInt64.toNat hs23).symm.trans (congrArg BitVec.toNat hh)))
      exact finishFirst hp h hpc30 (keepFrame hb1 hm29 hm2 (Env.wf_nil _) rfl (by native_decide) (by native_decide))
        ((hm2.regs .X19 (.reg .X19) rfl).trans ho1) ((reg_of hm2 (r := .X21) (v := .reg .X21) rfl).trans hs21) hi hz
    · have hpos : 0 < dim m := Nat.pos_of_ne_zero hz
      have hpc2 := (pc_cond hpc1').2 (fun hc ↦ hz (hz5.mp hc))
      have hwf2 := Arrays.wf_one (hb1.readable (frameRead hS)).1 (frameRead hS).2
      have hm2 := frame_match hS hb1
      refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hwf2 hpc2 hm2 fun s2 hm2' hpc2' ↦ ?_
      rw [← after_eq run_b2] at hm2'
      obtain ⟨hw, f4, f3⟩ := initStores
      have hb2 := blockFrame hS hb1 hm2 hm2' hwf2 (by native_decide) fun w hh ↦
        have e := hw w hh; ⟨e.1, Nat.le_trans e.2 (by native_decide)⟩
      have hz2 : ∀ j < 5, s2.data.dmem.get? (loc (fb m) (flagAt j)) = some 0 := by
        intro j hj
        rw [frameByte hm2' hwf2 (by dsimp [flagAt, F]; omega) (fun w h ↦
          have e := hw w h; ⟨e.1, .inr (by dsimp [flagAt]; omega)⟩), hd1]
        exact hz0 j hj
      refine outerLoop hp h hmul (hpc2'.trans (hp.label (j := b5Offset) label_5_at))
        ⟨hb2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ptrInit hm2' (by native_decide) f4,
          ptrInit hm2' (by native_decide) f3, fun j hj ↦ .inl (hz2 j hj)⟩ hi hpos (pendEmpty hz2)
      · exact (hm2'.regs .X19 (.reg .X19) rfl).trans ho1
      · exact (hm2'.regs .X20 (.reg .X4) rfl).trans (congrArg UInt64.toBitVec h4)
      · change (s2.data.regs.getXReg .X21).toBitVec = _
        simpa [elt, loc] using (hm2'.regs .X21 (.reg .X21) rfl).trans (congrArg UInt64.toBitVec hs21)
      · exact (reg_of hm2' (r := .X22) (v := .reg .X22) rfl).trans hs22
      · exact (reg_of hm2' (r := .X23) (v := .reg .X23) rfl).trans hs23
      · exact (reg_of hm2' (r := .X24) (v := .reg .X1) rfl).trans h1
      · exact congrArg BitVec.toNat (hm2'.regs .X25 (.lit 0) rfl)
      · exact hm2'.regs .X26 (.ptr 0 48) rfl
      · exact hm2'.regs .X27 (.ptr 0 72) rfl
      · exact reg_of hm2' (r := .X28) (v := .lit 1) rfl
      · exact hm2'.regs .X29 (.ptr 0 24) rfl

end NativeRustcVmArm.Arrays.MleOfMultilinearEval
