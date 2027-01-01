module

public import NativeRustcVmArm.Bus.AccumulateSide.Vals

/-! Caller-frame operands and read retention for `accumulate_side`'s callees. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout

public section

abbrev frameWord (m0 : MachineData) (o : Nat) : BitVec 64 := base m0 F + BitVec.ofNat 64 o

variable [Labels] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW}

/-- A callee's stack below the frame. -/
theorem stackBelow_toNat (h : Pre L rows bl Fm SL m0) {st : MachineData}
    (hfr : Fr m0 F N slots keep (outs m0) st) {N' : Nat} (hle : F + N' ≤ N) :
    (stackBelow st N').toNat = m0.regs.SP.toNat - (F + N') := by
  have hN : N ≤ m0.regs.SP.toNat := h.stack.2.1
  rw [stackBelow_eq hfr.sp (by omega)]
  exact base_toNat (by omega)

/-- A local operand is mapped and does not overlap a callee's stack. -/
theorem frame_operand (h : Pre L rows bl Fm SL m0) {st : MachineData}
    (hfr : Fr m0 F N slots keep (outs m0) st) {o n N' : Nat} (hon : o + n ≤ F)
    (hn : 0 < n) (hle : F + N' ≤ N) :
    Readable st (frameWord m0 o) n ∧ OffStack st (frameWord m0 o) n N' := by
  have hF : F ≤ m0.regs.SP.toNat := F_le h
  have hbase := base_toNat (m0 := m0) hF
  have hN : N ≤ m0.regs.SP.toNat := h.stack.2.1
  have hfw : (frameWord m0 o).toNat = m0.regs.SP.toNat - F + o := by
    unfold frameWord
    rw [NativeRustcVm.toNat_add_ofNat, hbase]
    rw [hbase]
    have := m0.regs.SP.toNat_lt
    omega
  refine ⟨⟨fun i hi ↦ hfr.kept _ ?_, ?_⟩, ?_⟩
  · rw [frameWord, NativeRustcVm.addr_add_add]
    exact (Bus.frame_mapped h.stack (show F ≤ N by decide)).1 (o + i) (by omega)
  · unfold NoWrap
    rw [hfw]
    have := m0.regs.SP.toNat_lt
    omega
  · unfold OffStack Apart
    rw [stackBelow_toNat h hfr hle, hfw]
    exact .inr (by omega)

/-- The selector's empty slice pointer is below its machine stack even at minimum entry SP. -/
theorem selector_empty_offStack (h : Pre L rows bl Fm SL m0) {st : MachineData}
    (hfr : Fr m0 F N slots keep (outs m0) st) : 8 ≤ (stackBelow st eqEvalFnStack).toNat := by
  rw [stackBelow_toNat h hfr le_ee, ee_eq]
  have hs : N ≤ m0.regs.SP.toNat := h.stack.2.1
  rw [N_eq] at hs
  change 8 ≤ m0.regs.SP.toNat - (368 + 736)
  omega

omit [Labels] in
private theorem body_writes {st : MachineData} (hfr : Fr m0 F N slots keep (outs m0) st) :
    SameOutside m0.dmem st.dmem (fun q ↦ outsO m0 q ∨ InRange (stackBelow m0 N) N q) :=
  fun q hq ↦ hfr.same q (fun he ↦ hq (he.elim .inr (fun ho ↦ .inl (.inr ho))))

/-- The point's value is retained even across writes to the forms and scratch. -/
theorem pt_eq (h : Pre L rows bl Fm SL m0) {st : MachineData}
    (hfr : Fr m0 F N slots keep (outs m0) st) :
    slice st (stackArg m0 40) (stackArg m0 48) = ptA m0 := by
  change slice st (stackArg m0 40) (stackArg m0 48) = slice m0 _ _
  unfold slice
  rw [NativeRustcVm.ewsOf_congr (fun i hi ↦ h.input_kept (body_writes hfr)
    (x := ((stackArg m0 40).toBitVec, 24 * (stackArg m0 48).toNat)) (by simp [inputs]) hi)]

/-- Likewise, reading the two other slices and the two scalar inputs gives their entry values. -/
theorem weights_eq (h : Pre L rows bl Fm SL m0) {st : MachineData}
    (hfr : Fr m0 F N slots keep (outs m0) st) :
    slice st (stackArg m0 16) (stackArg m0 24) = wA m0 := by
  change slice st (stackArg m0 16) (stackArg m0 24) = slice m0 _ _
  unfold slice
  rw [NativeRustcVm.ewsOf_congr (fun i hi ↦ h.input_kept (body_writes hfr)
    (x := ((stackArg m0 16).toBitVec, 24 * (stackArg m0 24).toNat)) (by simp [inputs]) hi)]


/-- Every rodata item remains available to each callee. -/
theorem callee_rodata (h : Pre L rows bl Fm SL m0) {st : MachineData}
    (hfr : Fr m0 F N slots keep (outs m0) st) {N' : Nat} (hle : F + N' ≤ N) :
    RodataAt st N' := by
  refine Bus.Fr.rodataAt hfr h.rodata h.stack.2.1 hle fun t i hi ↦ ?_
  have ho (y : BitVec 64 × Nat) (hy : y ∈ written m0) :=
    NativeRustcVm.Apart.not_inRange_add
      (NativeRustcVm.Apart.symm ((h.outputOk y hy).2 t)) (h.rodata t).2.1 (h.outputOk y hy).1.1.2 hi
  rintro (hf | hs)
  · exact ho (m0.regs.X1.toBitVec, formsBytes) (by simp [written]) hf
  · exact ho (m0.regs.X2.toBitVec, formBufBytes) (by simp [written]) hs
/-- A scalar read through a retained input pointer. -/
theorem inputEW_eq (h : Pre L rows bl Fm SL m0) {st : MachineData}
    (hfr : Fr m0 F N slots keep (outs m0) st) {a : BitVec 64}
    (ha : (a, 24) ∈ inputs m0 bl.length) :
    NativeRustcVm.ewOf st.dmem a = NativeRustcVm.ewOf m0.dmem a := by
  have he := NativeRustcVm.ewsOf_congr (n := 1) (a := a) fun _ hi ↦
    h.input_kept (body_writes hfr) ha hi
  simpa [NativeRustcVm.ewsOf] using he

omit [Labels] in
/-- The compiler's two affine strides select the owner's FormBuf on this side. -/
theorem form_address (a s : BitVec 64) (o : Nat) :
    BitVec.ofNat 64 o * (BitVec.ofNat 64 lit% (3 * formBufBytes)) + (s * (BitVec.ofNat 64 lit% formBufBytes) + a) =
      a + BitVec.ofNat 64 (formBufBytes * (3 * o + s.toNat)) := by
  have hbytes : formBufBytes = lit% formBufBytes := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hbytes, Nat.reducePow]
  omega

/-- A successful block form call represents exactly the affine tuple's form at scratch. -/
theorem blockForm_result (h : Pre L rows bl Fm SL m0) {st m' : MachineData} {j : Nat}
    (hj : j < bl.length) (hfr : Fr m0 F N slots keep (outs m0) st)
    (h0 : st.regs.X0.toNat = bl[j].tuple) (h1 : st.regs.X1 = stackArg m0 16)
    (h2 : st.regs.X2 = stackArg m0 24) (h3 : st.regs.X3 = stackArg m0 32)
    (h4 : st.regs.X4 = m0.regs.X2) (hq : BlockFormPost st m') :
    m'.regs.X0 = 1 ∧ FormBufAt m'.dmem m0.regs.X2.toBitVec (gf m0 (BA L rows bl) j) := by
  have hs : j < (BA L rows bl).size := by simpa [BA] using hj
  have hb : (BA L rows bl).getD j default = blockW L.tableLogHeights rows bl[j] := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs]
    simp [BA]
  have hfit : (gf m0 (BA L rows bl) j).size ≤ formCap := by
    refine h.fits.1 _ ?_
    change (BA L rows bl).getD j default ∈ BA L rows bl
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs]
    exact Array.getElem_mem hs
  have hbeta := inputEW_eq h hfr (a := (stackArg m0 32).toBitVec) (by simp [inputs])
  have he : blockForm ⟨0, 0, tupleOf st.regs.X0.toNat, 0⟩ (slice st st.regs.X1 st.regs.X2)
      (NativeRustcVm.ewOf st.dmem st.regs.X3.toBitVec) = gf m0 (BA L rows bl) j := by
    rw [h0, h1, h2, h3, weights_eq h hfr, hbeta]
    change _ = blockForm ((BA L rows bl).getD j default) (wA m0) (betaA m0)
    rw [hb]
    rfl
  have hr := hq.1
  rw [he, ite_eq_left hfit, h4] at hr
  exact hr

end
end NativeRustcVmArm.Bus.AccumulateSide
