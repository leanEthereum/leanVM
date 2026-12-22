module

public import NativeRustcVmArm.Arrays.MultilinearEvalByOfMultilinearEval.Loop
public meta import NativeRustcVmArm.Arrays.MultilinearEvalByOfMultilinearEval.Exec

/-! A carry whose pending slot is empty waits there; the common push block advances the outer
cursor, or writes zero at the end of the entries. -/

namespace NativeRustcVmArm.Arrays.MleOfMultilinearEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval
open NativeRustcVmArm.Arrays.MleFrame NativeVm.Model
open NativeRustcVm (EWAt ewOf addr_add_add)
open NativeRustcVm.Mle (cont stream setP)

set_option linter.concreteInstances false

local macro "levels " j:ident : tactic =>
  `(tactic| rcases finCases5 $j with h | h | h | h | h <;> subst $j)

private abbrev pushPrepAfter (j : Fin 5) := after (pushPrepCode j) frameS
private abbrev pushAfter (j : Fin 5) := after b4 (pushS j)

private def pushPtr (j : Fin 5) : Sym := ![.ptr 0 24, .reg .X26, .reg .X27, .load 0 16 8, .load 0 8 8] j

private theorem pushPrepFacts (j : Fin 5) :
    (pushPrepAfter j).sp = frameS.sp ∧ (pushPrepAfter j).mem = [] ∧
    (pushPrepAfter j).reg .X8 = some (pushPtr j) ∧
    (pushPrepAfter j).reg .X9 = some (.ptr 0 (flagAt j.val)) ∧
    (loopRegs.all fun r ↦ (frameS.reg r).isSome && (pushPrepAfter j).reg r == frameS.reg r) = true ∧
    exitOf (pushPrepCode j) frameS = (if j.val = 0 then .fall else .jump label_4) := by
  levels j <;> native_decide

private theorem pushPrepNext : pushPrepOff 0 + (pushPrepCode 0).length = b4Offset := by native_decide

private theorem pushFacts (j : Fin 5) :
    (pushAfter j).sp = (pushS j).sp ∧
    (∀ w ∈ (pushAfter j).mem, w.r = 0 ∧
      ((w.off = flagAt j ∧ w.n = 1) ∨ (pendingAt j.val ≤ w.off ∧ w.off + w.n ≤ pendingAt j.val + 24))) ∧
    (fixedRegs.all fun r ↦ ((pushS j).reg r).isSome && (pushAfter j).reg r == (pushS j).reg r) = true ∧
    (pushAfter j).reg .X21 = some (.bin .add .W64 (.reg .X21) (.lit 24)) ∧
    (pushAfter j).reg .X25 = some (.bin .add .W64 (.reg .X25) (.lit 1)) ∧
    findWrite 0 (flagAt j) (pushAfter j).mem = some (.reg .X28, 0) ∧
    exitOf b4 (pushS j) = .cond (.cmp .eq .W64 (.reg .X24) (.bin .add .W64 (.reg .X25) (.lit 1))) label_22 := by
  levels j <;> native_decide

private theorem pushWrites (j : Fin 5) :
    (∀ i < 8, findWrite 0 (pendingAt j.val + i) (pushAfter j).mem = some (.load 1 0 8, i)) ∧
    (∀ i < 8, findWrite 0 (pendingAt j.val + 8 + i) (pushAfter j).mem = some (.load 1 8 8, i)) ∧
    (∀ i < 8, findWrite 0 (pendingAt j.val + 16 + i) (pushAfter j).mem = some (.load 1 16 8, i)) := by
  levels j <;> native_decide

private theorem zeroWrites : (∀ w ∈ (after b31 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 1 i (after b31 outS).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) (after b31 outS).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) (after b31 outS).mem = some (.lit 0, i)) := by native_decide

variable [Host] {k : Nat} {m : MachineData}

public abbrev Next (m : MachineData) (k i : Nat) (t : MachineState) :=
  Goal m t ∨ (t.pc = Host.addrOf (k + b5Offset) ∧ i + 1 < count m ∧ Loop m (i + 1) t.data ∧
    stream (point m) ((entries m).drop (i + 1)) (pending m t.data) = target m)

public theorem finishZero (hp : Placed code k) (h : MleOfMultilinearEvalPre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b31Offset)) (hb : MleFrame.Body m st.data)
    (hout : st.data.regs.X19.toBitVec = out m) (hv : target m = 0) :
    Eventually (step1 Host.exe) (Goal m) st := by
  have hwf := outWF h hb
  have hm := out_match h.1 hb hout
  refine exec_at (b31_in_code.trans hp.1 (by simp [b31])) run_b31 hwf hpc hm fun t ht hpc' ↦ ?_
  rw [← after_eq run_b31] at ht
  obtain ⟨hw, f0, f1, f2⟩ := zeroWrites
  have hb' := blockOut h.1 hb h.2.2.2.2.2.2.1 h.2.2.2.2.2.1 hm ht hwf (by native_decide) hw
  have he := writeEW ht (r := 1) (o := 0) rfl (by native_decide) (by simpa using f0)
    (by simpa using f1) (by simpa using f2) (x := 0) rfl rfl rfl
  rw [show loc (out m) 0 = out m by simp [loc], ← hv] at he
  exact finish hp h.1 hpc' hb' he

public theorem push (hp : Placed code k) (h : MleOfMultilinearEvalPre m)
    {st : MachineState} {i : Nat} (hi : i < count m) (j : Fin 5) (hj : j.val < dim m)
    (hpc : st.pc = Host.addrOf (k + pushPrepOff j)) (hl : Loop m i st.data)
    {v : EW} (hv : EWAt st.data.dmem (out m) v)
    (hempty : st.data.dmem.get? (loc (fb m) (flagAt j)) = some 0)
    (hcont : cont (point m) ((entries m).drop (i + 1)) (pending m st.data) j v = target m) :
    Eventually (step1 Host.exe) (Next m k i) st := by
  have hS := h.1
  have hwf := Arrays.wf_one (hl.frame.readable (frameRead hS)).1 (frameRead hS).2
  have hm := frame_match hS hl.frame
  refine exec_at ((pushPrepIn j).trans hp.1 (by levels j <;> native_decide)) (runPushPrep j) hwf hpc hm
    fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hsp1, hmem1, hx8, hx9, hregs1, he1⟩ := pushPrepFacts j
  have hd1 : s1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem1
  have hb1 := keepFrame hl.frame hm hm1 hwf rfl hsp1 hmem1
  have hl1 := hl.move hb1 (regs_eq_of hm hm1 _ hregs1) (fun _ _ _ ↦ by rw [hd1])
    (flagCongr hl.flags fun _ _ ↦ by rw [hd1])
  have he8 : s1.data.regs.X8.toBitVec = loc (fb m) (pendingAt j.val) := by
    change (s1.data.regs.getXReg .X8).toBitVec = _
    rw [hm1.regs _ _ hx8]
    levels j
    · rfl
    · exact hl.p1
    · exact hl.p2
    · change (frameEnv m st.data F).load 0 16 8 = _
      rw [load8_eq]; exact hl.p3
    · change (frameEnv m st.data F).load 0 8 8 = _
      rw [load8_eq]; exact hl.p4
  have he9 : s1.data.regs.X9.toBitVec = loc (fb m) (flagAt j.val) := hm1.regs _ _ hx9
  rw [he1] at hpc1
  have hpc4 : s1.pc = Host.addrOf (k + b4Offset) := by
    by_cases h0 : j.val = 0
    · have he : j = 0 := Fin.ext h0
      subst j
      change s1.pc = Host.addrOf (k + pushPrepOff 0 + (pushPrepCode 0).length) at hpc1
      rwa [Nat.add_assoc, pushPrepNext] at hpc1
    · rw [ite_eq_right h0] at hpc1
      exact hpc1.trans (hp.label (j := b4Offset) label_4_at)
  have hwf1 := outWF h hb1
  have hm4 : Match (Env.ofMachine s1.data [(fb m, F), (out m, 24)]) (pushS j) s1.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frameAlign hS, rfl, nofun, trivial⟩
      (by rw [hb1.sp]; simp [Sym.eval])
      ⟨by change s1.data.regs.X19.toBitVec = out m + 0#64; simpa using hl1.outPtr, he8, he9, trivial⟩
      trivial trivial trivial
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) (runPush j) hwf1 hpc4 hm4 fun s2 hm2 hpc2 ↦ ?_
  obtain ⟨hsp2, hw, hregs2, h21, h25, hf2, he2⟩ := pushFacts j
  have h5 := j.isLt
  have hb2 := blockFrame hS hb1 hm4 hm2 hwf1 hsp2 (fun w h ↦ by
    obtain ⟨hr, h | h⟩ := hw w h
    · exact ⟨hr, by dsimp [flagAt] at h; omega⟩
    · exact ⟨hr, by dsimp [pendingAt] at h; omega⟩)
  have hkeep : ∀ q < F, q ≠ flagAt j → (q < pendingAt j.val ∨ pendingAt j.val + 24 ≤ q) →
      s2.data.dmem.get? (loc (fb m) q) = s1.data.dmem.get? (loc (fb m) q) := by
    intro q hq hne hslot
    refine frameByte hm2 hwf1 hq fun w hh ↦ ?_
    obtain ⟨hr, h | h⟩ := hw w hh <;> exact ⟨hr, by omega⟩
  have hf : s2.data.dmem.get? (loc (fb m) (flagAt j)) = some 1 := by
    rw [hm2.mem 0 (fb m) F rfl (flagAt j) (by dsimp [flagAt, F]; omega)]
    simp [memByte, hf2, Sym.eval, Env.ofMachine_regs, show s1.data.regs.getXReg .X28 = 1 from hl1.one, byteOf]
  let env := Env.ofMachine s1.data [(fb m, F), (out m, 24)]
  have hval : EWAt env.mem0 (loc (env.base 1) 0) v := by
    change EWAt s1.data.dmem (loc (out m) 0) v
    simpa [hd1, loc] using hv
  obtain ⟨l0, l1, l2⟩ := loadEW hval
  obtain ⟨f0, f1, f2⟩ := pushWrites j
  have hv2 : EWAt s2.data.dmem (loc (fb m) (pendingAt j.val)) v :=
    writeEW hm2 (r := 0) rfl (by dsimp [pendingAt, F]; omega) f0 f1 f2 l0 l1 l2
  have hflagSame : ∀ q < 5, q ≠ j.val →
      s2.data.dmem.get? (loc (fb m) (flagAt q)) = s1.data.dmem.get? (loc (fb m) (flagAt q)) := by
    intro q hq hqj
    exact hkeep _ (by dsimp [flagAt, F]; omega) (by dsimp [flagAt]; omega)
      (.inr (by dsimp [flagAt, pendingAt]; omega))
  have hflags2 : Flags m s2.data := by
    intro q hq
    by_cases he : q = j.val
    · subst q; exact .inr hf
    · rw [hflagSame q hq he]; exact hl1.flags q hq
  have hpend2 : pending m s2.data = setP (pending m st.data) j.val (some v) := by
    have he : pending m s1.data = pending m st.data := by unfold pending; rw [hd1]
    rw [← he]
    refine pend_set h5 hf hv2 fun q hq hqj ↦ ⟨hflagSame q hq hqj, fun z hz ↦ ?_⟩
    refine hkeep _ (by dsimp [pendingAt, F]; omega) (by dsimp [pendingAt, flagAt]; omega) ?_
    dsimp [pendingAt]
    omega
  have hcont2 : stream (point m) ((entries m).drop (i + 1)) (pending m s2.data) = target m := by
    have he : pending m st.data j.val = none := by unfold pending; rw [hempty]; simp
    rw [hpend2, ← NativeRustcVm.Mle.cont_none _ (pointLength ▸ hj) he]
    exact hcont
  have hincr : (st.data.regs.X25.toNat + 1) < 2 ^ 64 := by
    rw [hl.index]
    have := m.regs.X3.toNat_lt
    unfold count at hi
    omega
  have hi1 := hl1.index
  have hbound : i + 1 < 2 ^ 64 := hl.index ▸ hincr
  rw [he2] at hpc2
  simp only [PcOk] at hpc2
  sym_simp at hpc2
  have hcmp : ((s1.data.regs.getXReg .X24).toBitVec == (s1.data.regs.getXReg .X25).toBitVec + 1#64) = true ↔
      count m = i + 1 := by
    rw [beq_iff_eq]
    have hnext : ((s1.data.regs.getXReg .X25).toBitVec + 1#64).toNat = i + 1 := by
      change (s1.data.regs.X25.toBitVec + 1#64).toNat = _
      rw [BitVec.toNat_add, UInt64.toNat_toBitVec, hi1]
      exact Nat.mod_eq_of_lt hbound
    change s1.data.regs.X24.toBitVec = _ ↔ _
    rw [hl1.n]
    exact ⟨fun h ↦ (congrArg BitVec.toNat h).trans hnext,
      fun h ↦ BitVec.eq_of_toNat_eq (h.trans hnext.symm)⟩
  have hr2 := regs_eq_of hm4 hm2 _ hregs2
  have hout2 : s2.data.regs.X19.toBitVec = out m :=
    (congrArg UInt64.toBitVec (hr2 .X19 (by simp [fixedRegs]))).trans hl1.outPtr
  by_cases he : count m = i + 1
  · have hdone : target m = 0 := by
      rw [← hcont2, ← he, ← entriesLength, List.drop_length]
      rfl
    exact Eventually.mono (finishZero hp h (((pc_cond hpc2).1 (hcmp.mpr he)).trans
      (hp.label (j := b31Offset) label_22_at)) hb2 hout2 hdone) fun _ hh ↦ Or.inl hh
  · have hd : i + 1 < count m := by omega
    have hpc5 := (pc_cond hpc2).2 (fun hh ↦ he (hcmp.mp hh))
    refine .done _ (.inr ⟨hpc5, hd, ⟨hb2, hout2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hflags2⟩, hcont2⟩)
    · exact (congrArg UInt64.toBitVec (hr2 .X20 (by simp [fixedRegs]))).trans hl1.pointPtr
    · change (s2.data.regs.getXReg .X21).toBitVec = _
      rw [hm2.regs _ _ h21]
      simp only [Sym.eval, Env.ofMachine_regs, BinOp.apply, ext_W64, low_W64]
      change s1.data.regs.X21.toBitVec + 24#64 = _
      rw [hl1.eltPtr, show 24#64 = BitVec.ofNat 64 24 from rfl, addr_add_add]
      exact congrArg (loc m.regs.X2.toBitVec) (by omega)
    · exact (hr2 .X22 (by simp [fixedRegs])).trans hl1.pointLen
    · exact (hr2 .X23 (by simp [fixedRegs])).trans hl1.inputLen
    · exact (hr2 .X24 (by simp [fixedRegs])).trans hl1.n
    · rw [← UInt64.toNat_toBitVec]
      change (s2.data.regs.getXReg .X25).toBitVec.toNat = _
      rw [hm2.regs _ _ h25]
      simp only [Sym.eval, Env.ofMachine_regs, BinOp.apply, ext_W64, low_W64]
      change (s1.data.regs.X25.toBitVec + 1#64).toNat = _
      rw [BitVec.toNat_add, UInt64.toNat_toBitVec, hi1]
      exact Nat.mod_eq_of_lt hbound
    · exact (congrArg UInt64.toBitVec (hr2 .X26 (by simp [fixedRegs]))).trans hl1.p1
    · exact (congrArg UInt64.toBitVec (hr2 .X27 (by simp [fixedRegs]))).trans hl1.p2
    · exact (hr2 .X28 (by simp [fixedRegs])).trans hl1.one
    · exact (congrArg UInt64.toBitVec (hr2 .X29 (by simp [fixedRegs]))).trans hl1.p0
    · rw [NativeRustcVm.wordOf_congr (d := s1.data.dmem) fun q hq ↦ by
        rw [addr_add_add]; exact hkeep _ (by dsimp [F]; omega) (by dsimp [flagAt]; omega) (.inl (by dsimp [pendingAt]; omega))]
      exact hl1.p4
    · rw [NativeRustcVm.wordOf_congr (d := s1.data.dmem) fun q hq ↦ by
        rw [addr_add_add]; exact hkeep _ (by dsimp [F]; omega) (by dsimp [flagAt]; omega) (.inl (by dsimp [pendingAt]; omega))]
      exact hl1.p3

end NativeRustcVmArm.Arrays.MleOfMultilinearEval
