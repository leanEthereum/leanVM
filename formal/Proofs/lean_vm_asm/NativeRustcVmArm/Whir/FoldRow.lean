module

public import NativeRustcVmArm.Whir.FoldRow.Entry
public import Bridge.NativeRustcVmArm.Code.Vm.FoldRow.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names

/-! `fold_row` runs an outer loop over alphas and an inner in-place pass over adjacent lanes.
Only the live prefix participates in each pass. The result is stored through X0, which need not
be disjoint from the lane array. -/

namespace NativeRustcVmArm.Whir.FoldRow

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FoldRow NativeVm.Model
open NativeRustcVm.Whir
open NativeRustcVmArm.Whir.EachRow (frameWf frameMatch loadEW writeEW)
open NativeRustcVm (EWAt Region InAny)
open NativeRustcVm.Transcript (off off_zero)

public section

variable [Host] {k : Nat} {m st : MachineData}

private abbrev Done (m : MachineData) (s : MachineState) := s.pc = retOf m ∧ FoldRowPost m s.data
private abbrev resultOuts (m : MachineData) : List Region := [⟨out m, 24⟩, ⟨lanes m, lanesBytes⟩]

private theorem atPC {s : MachineState} {p : Int64} (h : s.pc = p)
    (hr : Eventually (step1 Host.exe) (Done m) ⟨s.data, p⟩) :
    Eventually (step1 Host.exe) (Done m) s := by cases s; cases h; exact hr

private theorem retStep (hp : Placed code k) (pre : FoldRowPre m)
    (h : Frame m 144 foldRowStack slots (resultOuts m) st)
    (hv : EWAt st.dmem (out m) (foldRow (ewSlice m (lanes m) (count m)) (alphas m))) :
    Eventually (step1 Host.exe) (Done m) ⟨st, Host.addrOf (k + b12Offset)⟩ := by
  have hwf := frameWf h pre.1 stackFrame
  have hm := frameMatch h pre.1 stackFrame rfl
  refine exec_then (b12_in_code.trans hp.1 (by decide)) run_b12 hwf hm fun s hm' pc ↦ .done _ ?_
  obtain ⟨hs, hlr⟩ := h.ret hm' hwf (by simp [slots]) b12_restores.1
  have hd : s.data.dmem = st.dmem := hm'.dmem_eq hwf b12_restores.2
  refine ⟨pc.trans (by simp only [retOf, hlr]), hd.symm ▸ hv, ?_, hs⟩
  intro p hp
  rw [hd]
  exact h.same p hp

private theorem storeFrame (pre : FoldRowPre m) (hf : Fr m st) {st' : MachineData} {S : SState}
    (hm : Match (Env.ofMachine st [(out m, 24)]) resultS st)
    (hm' : Match (Env.ofMachine st [(out m, 24)]) S st')
    (hwf : (Env.ofMachine st [(out m, 24)]).WF)
    (hk : keepsRegs resultS S (freeRegs slots) = true)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 24) :
    Frame m 144 foldRowStack slots (resultOuts m) st' := by
  have hf' : Frame m 144 foldRowStack slots (resultOuts m) st :=
    ⟨hf.sp, hf.frame, hf.regs, ChangesIn.mono hf.same (by
      intro r hr
      exact List.mem_cons_of_mem _ hr), hf.kept⟩
  refine hf'.of_block hm hm' hwf rfl hk (r := 0) rfl le_rfl hw
    (fun p h ↦ .inl ⟨⟨out m, 24⟩, by simp only [resultOuts, List.mem_cons, true_or], h⟩) ?_
  intro p hp i hi
  rw [addr_add]
  exact not_inRange_of_apart (apart_frame pre.2.1.2 stackFrame pre.1.2.1).symm
    (frame_ok pre.1 stackFrame).2.1 pre.2.1.1.2 (by have := (slotBound p hp).2; omega)

private theorem zeroResult (hp : Placed code k) (pre : FoldRowPre m) (hf : Fr m st)
    (ho : st.regs.X19.toBitVec = out m) (hz : size m (rounds m) = 0) :
    Eventually (step1 Host.exe) (Done m) ⟨st, Host.addrOf (k + b11Offset)⟩ := by
  have ho' := hf.readable pre.2.1.1
  have hwf := wf_one ho'.1 ho'.2
  have hm : Match (Env.ofMachine st [(out m, 24)]) resultS st :=
    match_one (by change st.regs.X19.toBitVec = out m + 0#64; rwa [BitVec.add_zero])
  refine exec_then (b11_in_code.trans hp.1 (by decide)) run_b11 hwf hm fun s hm' pc ↦ ?_
  have hf' := storeFrame pre hf hm hm' hwf (by decide +kernel) (by decide +kernel)
  have hw := writeEW hm' (r := 0) (o := 0) (b := out m) rfl (by decide : 0 + 24 ≤ 24)
    (.lit 0) (.lit 0) (.lit 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hw' : EWAt s.data.dmem (out m) (foldRow (ewSlice m (lanes m) (count m)) (alphas m)) := by
    rw [rowResult pre, hz, ite_eq_left rfl]
    change EWAt s.data.dmem (off (out m) 0) 0 at hw
    simpa only [off_zero] using hw
  have hn : k + b11Offset + b11.length = k + b12Offset := by rw [Nat.add_assoc]; rfl
  exact atPC (pc.trans (congrArg Host.addrOf hn)) (retStep hp pre hf' hw')

private theorem storeLane (hp : Placed code k) (pre : FoldRowPre m) (hf : Fr m st)
    (ho : st.regs.X19.toBitVec = out m) (v : EW)
    (h0 : st.regs.X8.toBitVec = v.c0.toBitVec) (h1 : st.regs.X9.toBitVec = v.c1.toBitVec)
    (h2 : st.regs.X10.toBitVec = v.c2.toBitVec)
    (hv : v = foldRow (ewSlice m (lanes m) (count m)) (alphas m)) :
    Eventually (step1 Host.exe) (Done m) ⟨st, Host.addrOf (k + b10Offset + 2)⟩ := by
  have ho' := hf.readable pre.2.1.1
  have hwf := wf_one ho'.1 ho'.2
  have hm : Match (Env.ofMachine st [(out m, 24)]) resultS st :=
    match_one (by change st.regs.X19.toBitVec = out m + 0#64; rwa [BitVec.add_zero])
  have hk : writeResult.IsInfixAt Host.prog (k + b10Offset + 2) := by
    rw [Nat.add_assoc]
    exact writeResult_in.trans hp.1 (by decide)
  refine exec_then hk run_writeResult hwf hm fun s hm' pc ↦ ?_
  have hf' := storeFrame pre hf hm hm' hwf (by decide +kernel) (by decide +kernel)
  have hw := writeEW hm' (r := 0) (o := 0) (b := out m) rfl (by decide : 0 + 24 ≤ 24)
    (.reg .X8) (.reg .X9) (.reg .X10) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  sym_simp at hw
  change EWAt s.data.dmem (off (out m) 0) ⟨UInt64.ofBitVec st.regs.X8.toBitVec,
    UInt64.ofBitVec st.regs.X9.toBitVec, UInt64.ofBitVec st.regs.X10.toBitVec⟩ at hw
  rw [off_zero, h0, h1, h2] at hw
  simp only [UInt64.ofBitVec_toBitVec] at hw
  have hw' : EWAt s.data.dmem (out m) v := by cases v; exact hw
  exact atPC (pc.trans (hp.label label_11_at)) (retStep hp pre hf' (hv ▸ hw'))

private theorem loadLane (hp : Placed code k) (pre : FoldRowPre m) (h : Round m (rounds m) st)
    (hn : size m (rounds m) ≠ 0) :
    Eventually (step1 Host.exe) (Done m) ⟨st, Host.addrOf (k + b10Offset)⟩ := by
  let E := Env.ofMachine st [(lanes m, 24)]
  have hr := h.fr.readable (Readable.mono (valsIn pre).1 (by decide : 24 ≤ lanesBytes))
  have hwf : E.WF := wf_one hr.1 hr.2
  have hm : Match E laneS st :=
    match_one (by change st.regs.X20.toBitVec = lanes m + 0#64; rw [BitVec.add_zero]; exact h.v)
  refine exec_then (loadResult_in.trans hp.1 (by decide)) run_loadResult hwf hm fun s hm' pc ↦ ?_
  have hf := h.fr.of_regs hm hm' hwf rfl (by decide +kernel) rfl
  have ho : s.data.regs.X19.toBitVec = out m := (hm'.regs .X19 (.reg .X19) rfl).trans h.o
  have hv := h.mem 0 (by decide)
  rw [show lanePtr m 0 = lanes m by simp only [lanePtr, Nat.mul_zero, off_zero]] at hv
  have hv' : EWAt E.mem0 (off (E.base 0) 0) (rowAt m (rounds m) 0) := by
    rw [off_zero, show E.base 0 = lanes m from rfl, ← hv]
    exact NativeRustcVm.ewAt_of_mapped hr.1
  obtain ⟨l0, l1, l2⟩ := loadEW hv'
  exact atPC pc (storeLane hp pre hf ho _ ((hm'.regs .X8 (.load 0 0 8) rfl).trans l0)
    ((hm'.regs .X9 (.load 0 8 8) rfl).trans l1) ((hm'.regs .X10 (.load 0 16 8) rfl).trans l2)
    (by rw [rowResult pre, ite_eq_right hn]))

private theorem exit (hp : Placed code k) (pre : FoldRowPre m) (h : Round m (rounds m) st) :
    Eventually (step1 Host.exe) (Done m) ⟨st, Host.addrOf (k + b9Offset)⟩ := by
  refine exec_then (b9_in_code.trans hp.1 (by decide)) run_b9 (Env.wf_nil st) (match_nil st)
    fun s hm pc ↦ ?_
  have hf := h.fr.of_regs (match_nil st) hm (Env.wf_nil st) rfl (by decide +kernel) rfl
  have hd := hm.dmem_eq (Env.wf_nil st) rfl
  have ho : s.data.regs.X19.toBitVec = out m := (hm.regs .X19 (.reg .X19) rfl).trans h.o
  simp only [PcOk] at pc
  sym_simp at pc
  change s.pc = (if st.regs.X21.toBitVec == 0#64 then Kraken.Labels.label! label_10
    else Host.addrOf (k + b9Offset + b9.length)) at pc
  rw [bv_beq_toNat, show st.regs.X21.toBitVec.toNat = _ from h.n] at pc
  by_cases hn : size m (rounds m) = 0
  · have hb : s.pc = Kraken.Labels.label! label_10 := by simpa [hn] using pc
    exact atPC (hb.trans (hp.label label_10_at)) (zeroResult hp pre hf ho hn)
  · have hn' : k + b9Offset + b9.length = k + b10Offset := by rw [Nat.add_assoc]; rfl
    have hb : s.pc = Host.addrOf (k + b10Offset) := by simpa [hn, hn'] using pc
    exact atPC hb (loadLane hp pre ⟨hf, (hm.regs .X20 (.reg .X20) rfl).trans h.v, ho,
      (congrArg BitVec.toNat (hm.regs .X21 (.reg .X21) rfl)).trans h.n, by rw [hd]; exact h.mem⟩ hn)

/-- `fold_row` returns the exact recurrence's value, touching only its stack, result and lanes. -/
theorem foldRow_spec (hp : Placed code k)
    (hmul : Spec (Kraken.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Kraken.label! NativeRustcVmArm.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost := by
  intro m hpre
  rw [show Kraken.Labels.label! NativeRustcVmArm.Vm.FoldRow.entryLabel = Host.addrOf (k + b0Offset) from
    hp.label NativeRustcVmArm.Vm.FoldRow.entry_at]
  exact toResult hp hpre hmul (fun _ h ↦ exit hp hpre h)

end

end NativeRustcVmArm.Whir.FoldRow
