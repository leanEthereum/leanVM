module

public import NativeRustcVmArm.Whir.FoldRow.Common

namespace NativeRustcVmArm.Whir.FoldRow

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FoldRow NativeVm.Model
open NativeRustcVm.Whir
open NativeRustcVmArm.Whir.EachRow (frameWf_arg frameMatch_arg loadEW writeEW argIn localIn callRegion)
open NativeRustcVm.Transcript (off off_add off_off off_zero toNat_off)
open NativeRustcVm (EWAt ewOf InAny)

public section

variable {m st : MachineData} {r i : Nat}

private theorem keepLanes (pre : FoldRowPre m) {st' : MachineData} {W : BitVec 64 → Prop}
    (hs : SameOutside st.dmem st'.dmem W) (hW : ∀ p, W p → InRange (stackBelow m foldRowStack) foldRowStack p)
    {j : Nat} (hj : j < laneCap) : ewOf st'.dmem (lanePtr m j) = ewOf st.dmem (lanePtr m j) := by
  have h := lane_sub pre hj
  exact NativeRustcVm.ewOf_congr fun t ht ↦ hs _ fun hw ↦
    not_inRange_of_apart h.2 h.1.2 (stack_noWrap pre.1) ht (hW _ hw)

private theorem lanesApart (pre : FoldRowPre m) {i j : Nat} (hi : i < laneCap) (hj : j < laneCap)
    (hne : i ≠ j) : Apart (lanePtr m i) 24 (lanePtr m j) 24 := by
  have hn : (lanes m).toNat + 1536 ≤ 2 ^ 64 := (valsIn pre).1.2
  change i < 64 at hi
  change j < 64 at hj
  unfold Apart lanePtr
  rw [toNat_off (by omega), toNat_off (by omega)]
  omega

private theorem cursorMove {st' : MachineData} (h : Cursor m r i st) (hf : Fr m st')
    (hs : ∀ x, calleeSaved x = true → st'.regs.getXReg x = st.regs.getXReg x) : Cursor m r i st' := by
  refine ⟨hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg UInt64.toBitVec (hs .X20 rfl)).trans h.v
  · exact (congrArg UInt64.toBitVec (hs .X19 rfl)).trans h.o
  · exact (congrArg UInt64.toNat (hs .X21 rfl)).trans h.n
  · exact (congrArg UInt64.toBitVec (hs .X22 rfl)).trans h.a
  · exact (congrArg UInt64.toBitVec (hs .X23 rfl)).trans h.endA
  · exact (congrArg UInt64.toNat (hs .X24 rfl)).trans h.turn
  · exact (congrArg UInt64.toBitVec (hs .X25 rfl)).trans h.src
  · exact (congrArg UInt64.toBitVec (hs .X26 rfl)).trans h.dst

variable [Host] {k : Nat}

private theorem writeStep (hp : Placed code k) (pre : FoldRowPre m) (h : Turn m r i st)
    (hi : i < size m (r + 1))
    (h0 : st.regs.X27 = (rowAt m r (2 * i)).c0)
    (h1 : st.regs.X28 = (rowAt m r (2 * i)).c1)
    (h2 : st.regs.X29 = (rowAt m r (2 * i)).c2)
    (prod : EWAt st.dmem (fb m) (ewOf m.dmem (alphaPtr m r) *
      (rowAt m r (2 * i) + rowAt m r (2 * i + 1))))
    {Q : MachineState → Prop}
    (cont : ∀ d, Cursor m r i d → (∀ j < laneCap, ewOf d.dmem (lanePtr m j) =
      foldPart (ewOf m.dmem (alphaPtr m r)) (i + 1) (rowAt m r) j) →
        Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b5Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨st, Host.addrOf (k + b8Offset)⟩ := by
  have hn := halfSize pre r
  have hil : i < laneCap := by change i < 64; omega
  have hin := lane_sub pre hil
  let E := EachRow.frameEnv m st 144 [(lanePtr m i, 24)]
  have hwf : E.WF := frameWf_arg h.fr pre.1 stackFrame hin
  have hm : Match E writeS st := frameMatch_arg h.fr pre.1 stackFrame rfl h.dst
  refine exec_then (b8_in_code.trans hp.1 (by native_decide)) run_b8 hwf hm fun s hm' pc ↦ ?_
  have hsame : SameOutside st.dmem s.data.dmem (InRange (lanePtr m i) 24) :=
    same_region hm' hwf (r := 1) rfl (by native_decide)
  have hf := h.fr.of_block hm hm' hwf rfl (by native_decide) (r := 1) rfl (Nat.le_refl 24)
    (by native_decide) (fun p hw ↦ .inl ⟨⟨lanes m, lanesBytes⟩, by simp,
      NativeRustcVm.InRange.of_sub hw (valsIn pre).1.2 (by change 24 * i + 24 ≤ 1536; omega)⟩)
    (fun p hp j hj ↦ by
      rw [addr_add]
      exact not_inRange_of_apart (apart_frame hin.2 stackFrame pre.1.2.1).symm
        (frame_ok pre.1 stackFrame).2.1 hin.1.2 (by have := (slotBound p hp).2; omega))
  have hkeep : ∀ x, calleeSaved x = true → s.data.regs.getXReg x = st.regs.getXReg x := by
    intro x hx
    have he : ∀ z ∈ calleeRegs, (after b8 writeS).reg z = (init [(144, true), (24, false)]
        (.ptr 0 0) [(.X26, .ptr 1 16)]).reg z := by native_decide
    rw [← after_eq run_b8] at hm'
    obtain ⟨v, hv⟩ : ∃ v, writeS.reg x = some v := by
      have hsome : ∀ z ∈ calleeRegs, (writeS.reg z).isSome = true := by native_decide
      exact Option.isSome_iff_exists.mp (hsome x (mem_calleeRegs hx))
    exact Match.reg_eq hm hm' hv ((he x (mem_calleeRegs hx)).trans hv)
  have hprod : EWAt E.mem0 (off (E.base 0) 0) (ewOf m.dmem (alphaPtr m r) *
      (rowAt m r (2 * i) + rowAt m r (2 * i + 1))) := by rwa [off_zero]
  obtain ⟨l0, l1, l2⟩ := loadEW hprod
  have hew := writeEW hm' (r := 1) (o := 0) (b := lanePtr m i) rfl (by decide : 0 + 24 ≤ 24)
    (.bin .eor .W64 (.load 0 0 8) (.reg .X27)) (.bin .eor .W64 (.load 0 8 8) (.reg .X28))
    (.bin .eor .W64 (.load 0 16 8) (.reg .X29)) (by native_decide) (by native_decide) (by native_decide)
  sym_simp at hew
  rw [off_zero, l0, l1, l2] at hew
  change EWAt s.data.dmem (lanePtr m i) ⟨UInt64.ofBitVec (_ ^^^ st.regs.X27.toBitVec),
    UInt64.ofBitVec (_ ^^^ st.regs.X28.toBitVec), UInt64.ofBitVec (_ ^^^ st.regs.X29.toBitVec)⟩ at hew
  simp only [← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec] at hew
  have hres : ewOf s.data.dmem (lanePtr m i) = rowAt m r (2 * i) +
      ewOf m.dmem (alphaPtr m r) * (rowAt m r (2 * i) + rowAt m r (2 * i + 1)) := by
    rw [NativeRustcVm.ewOf_of_ewAt hew]
    rw [h0, h1, h2]
    simp only [HAdd.hAdd, Add.add, EW.add, UInt64.xor_comm]
  have hpc : s.pc = Host.addrOf (k + b5Offset) := pc.trans (hp.label label_5_at)
  obtain ⟨d, p⟩ := s
  cases hpc
  refine cont d (cursorMove h.toCursor hf hkeep) fun j hj ↦ ?_
  rw [foldPart_succ]
  by_cases he : j = i
  · subst j; simpa using hres
  · rw [Function.update_of_ne he, ← h.mem j hj]
    exact NativeRustcVm.ewOf_congr fun t ht ↦ hsame _
      (not_inRange_of_apart (lanesApart pre hj hil he) (lane_sub pre hj).1.2 hin.1.2 ht)

/-- Read one lane pair, multiply `α` by its sum, then replace only lane `i`. -/
theorem turnStep (hp : Placed code k) (pre : FoldRowPre m)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hr : r < rounds m) (hi : i < size m (r + 1)) (h : Turn m r i st)
    {Q : MachineState → Prop}
    (cont : ∀ d, Cursor m r i d → (∀ j < laneCap, ewOf d.dmem (lanePtr m j) =
      foldPart (ewOf m.dmem (alphaPtr m r)) (i + 1) (rowAt m r) j) →
        Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b5Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨st, Host.addrOf (k + b6Offset)⟩ := by
  have hn := halfSize pre r
  have hb : (st.regs.X24.toBitVec).toNat = i := h.turn
  refine exec_then (b6_in_code.trans hp.1 (by native_decide)) run_b6 (Env.wf_nil st) (match_nil st)
    fun s hm pc ↦ ?_
  have hf := h.fr.of_regs (match_nil st) hm (Env.wf_nil st) rfl (by native_decide) rfl
  have hd : s.data.dmem = st.dmem := hm.dmem_eq (Env.wf_nil st) rfl
  have hregs : ∀ x, calleeSaved x = true → s.data.regs.getXReg x = st.regs.getXReg x := by
    intro x hx
    have he : ∀ z ∈ calleeRegs, (after b6 regsS).reg z = some (.reg z) := by native_decide
    exact UInt64.toBitVec_inj.mp (hm.regs x (.reg x) ((after_eq run_b6).symm ▸ he x (mem_calleeRegs hx)))
  have ht : Turn m r i s.data := ⟨cursorMove h.toCursor hf hregs, by rw [hd]; exact h.mem⟩
  simp only [PcOk] at pc
  sym_simp at pc
  have hic : i < 31 ∨ i = 31 := by omega
  have hbe : ((st.regs.X24.toBitVec == 31#64)) = decide (i = 31) := by rw [bv_beq_toNat, hb]; rfl
  have hlt : st.regs.X24.toBitVec.ult 31#64 = decide (i < 31) := by rw [bv_ult_toNat, hb]; rfl
  simp only [Env.ofMachine_regs] at pc
  change s.pc = if !st.regs.X24.toBitVec.ult 31#64 && !(st.regs.X24.toBitVec == 31#64)
    then Labels.label _ else _ at pc
  rw [hbe, hlt] at pc
  suffices hpc : s.pc = Host.addrOf (k + b7Offset) by
    have pair : WhirIn m (lanePtr m (2 * i)) 48 foldRowStack :=
      WhirIn.sub (o := 24 * (2 * i)) (n := 48) (valsIn pre) (by change 24 * (2 * i) + 48 ≤ 1536; omega)
    let E := EachRow.frameEnv m s.data 144 [(lanePtr m (2 * i), 48)]
    have hwf : E.WF := frameWf_arg ht.fr pre.1 stackFrame pair
    have hm' : Match E loadS s.data := frameMatch_arg ht.fr pre.1 stackFrame rfl ht.src
    refine exec_at (b7_in_code.trans hp.1 (by native_decide)) run_b7 hwf hpc hm' fun c hc cp ↦ ?_
    have a0 := hc.regs .X0 _ rfl
    have a1 := hc.regs .X1 _ rfl
    have a2 := hc.regs .X2 _ rfl
    change c.data.regs.X0.toBitVec = fb m + 0#64 at a0
    change c.data.regs.X1.toBitVec = s.data.regs.X22.toBitVec at a1
    change c.data.regs.X2.toBitVec = off (fb m) 24 at a2
    rw [BitVec.add_zero] at a0
    rw [ht.a] at a1
    have hfc : Fr m c.data := ht.fr.of_block hm' hc hwf rfl (by native_decide)
      (r := 0) rfl (by decide : 48 ≤ 144) (by native_decide)
      (fun p hq ↦ .inr (inRange_frame (show InRange (fb m) 144 p from
        Nat.lt_trans hq (by decide : 48 < 144)) stackFrame pre.1.2.1))
      (fun p hp j hj ↦ by
        simpa only [BitVec.add_zero, stackBelow] using not_inRange_slot pre.1 stackFrame (o := 0)
          (by decide : 0 + 48 ≤ 144) (slotBound p hp).2 hj (.inl (slotBound p hp).1))
    have memc : ∀ j < laneCap, ewOf c.data.dmem (lanePtr m j) = ewOf s.data.dmem (lanePtr m j) :=
      fun j hj ↦ keepLanes pre (same_region hc hwf (r := 0) rfl (by native_decide))
        (fun _ hw ↦ inRange_frame hw stackFrame pre.1.2.1) hj
    have old0 := ht.mem (2 * i) (by change 2 * i < 64; omega)
    have old1 := ht.mem (2 * i + 1) (by change 2 * i + 1 < 64; omega)
    rw [foldPart_old _ _ (by omega)] at old0 old1
    have l0 : EWAt E.mem0 (off (E.base 1) 0) (rowAt m r (2 * i)) := by
      rw [off_zero, show E.base 1 = lanePtr m (2 * i) from rfl, ← old0]
      exact NativeRustcVm.ewAt_of_mapped (ht.fr.readable (Readable.mono pair.1 (by decide : 24 ≤ 48))).1
    have l1 : EWAt E.mem0 (off (E.base 1) 24) (rowAt m r (2 * i + 1)) := by
      have he : off (E.base 1) 24 = lanePtr m (2 * i + 1) := by
        change off (lanePtr m (2 * i)) 24 = _
        simp only [lanePtr, off_off, Nat.mul_add, Nat.mul_one]
      rw [he, ← old1]
      exact NativeRustcVm.ewAt_of_mapped (ht.fr.readable (lane_sub pre (i := 2 * i + 1)
        (by change 2 * i + 1 < 64; omega)).1).1
    obtain ⟨l00, l01, l02⟩ := loadEW (env := E) (r := 1) (o := 0) l0
    obtain ⟨l10, l11, l12⟩ := loadEW (env := E) (r := 1) (o := 24) l1
    have e27 := hc.regs .X27 _ rfl
    have e28 := hc.regs .X28 _ rfl
    have e29 := hc.regs .X29 _ rfl
    change c.data.regs.X27.toBitVec = E.load 1 0 8 at e27
    change c.data.regs.X28.toBitVec = E.load 1 8 8 at e28
    change c.data.regs.X29.toBitVec = E.load 1 16 8 at e29
    rw [l00] at e27; rw [l01] at e28; rw [l02] at e29
    have hew := writeEW hc (r := 0) (o := 24) (b := fb m) rfl (by decide : 24 + 24 ≤ 144)
      (.bin .eor .W64 (.load 1 24 8) (.load 1 0 8)) (.bin .eor .W64 (.load 1 32 8) (.load 1 8 8))
      (.bin .eor .W64 (.load 1 40 8) (.load 1 16 8)) (by native_decide) (by native_decide) (by native_decide)
    sym_simp at hew
    rw [l00, l01, l02, l10, l11, l12] at hew
    have sumAt : EWAt c.data.dmem (off (fb m) 24) (rowAt m r (2 * i) + rowAt m r (2 * i + 1)) := by
      simpa only [← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec, HAdd.hAdd, Add.add, EW.add,
        UInt64.xor_comm] using hew
    have hpre : EWMulPre c.data := by
      rw [EWMulPre, a0, a1, a2]
      have ho : WhirIn c.data (off (fb m) 0) 24 ewMulStack :=
        localIn hfc pre.1 (o := 0) (n := 24) (by native_decide) mulFrame rfl
      rw [off_zero] at ho
      have hα := argIn hfc pre.1 (alpha_sub pre hr) mulFrame
      have ht := localIn hfc pre.1 (o := 24) (n := 24) (by native_decide) mulFrame rfl
      exact ⟨hfc.stackOk pre.1 rfl mulFrame, ho.1, ho.2, hα.1, hα.2, ht.1, ht.2⟩
    refine call_then cp hmul hpre fun d dp hpost ↦ ?_
    have hcng : ChangesIn c.data d.data ewMulStack [⟨off (fb m) 0, 24⟩] := by
      rw [off_zero, ← a0]
      intro p hp
      exact hpost.2.1 p fun hh ↦ hp (hh.elim (fun hh ↦
        .inl ⟨⟨c.data.regs.X0.toBitVec, 24⟩, by simp, hh⟩) .inr)
    have hfd := callRegion hfc pre.1 mulFrame (by native_decide) (fun p hp ↦
      ⟨Nat.le_trans (by native_decide) (slotBound p hp).1, (slotBound p hp).2⟩) hcng hpost.2.2
    have prod := hpost.1 _ _ (by rw [a1]; exact alphaAt pre hfc hr) (by rw [a2]; exact sumAt)
    rw [a0] at prod
    have hfdmem : ∀ j < laneCap, ewOf d.data.dmem (lanePtr m j) = ewOf c.data.dmem (lanePtr m j) :=
      fun j hj ↦ keepLanes pre hcng (fun p hq ↦ by
        rcases hq with ⟨region, hm, hq⟩ | hq
        · simp only [List.mem_singleton] at hm
          subst region
          exact inRange_frame_sub pre.1 stackFrame (by decide : 0 + 24 ≤ 144) hq
        · exact inRange_stack_sub hq hfc.sp mulFrame pre.1.2.1) hj
    let rs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26]
    have hcr : ∀ x, x ∈ rs →
        d.data.regs.getXReg x = s.data.regs.getXReg x := by
      intro x hx
      have hsave : ∀ y ∈ rs, calleeSaved y = true := by native_decide
      have hreg : ∀ y ∈ rs,
          (after b7 loadS).reg y = loadS.reg y ∧ (loadS.reg y).isSome := by native_decide
      obtain ⟨he, he'⟩ := hreg x hx
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp he'
      exact (hpost.2.2.1 x (hsave x hx)).trans
        (Match.reg_eq hm' hc hv ((after_eq run_b7) ▸ (he.trans hv)))
    have htd : Turn m r i d.data := ⟨⟨hfd,
      (congrArg UInt64.toBitVec (hcr .X20 (by simp [rs]))).trans ht.v,
      (congrArg UInt64.toBitVec (hcr .X19 (by simp [rs]))).trans ht.o,
      (congrArg UInt64.toNat (hcr .X21 (by simp [rs]))).trans ht.n,
      (congrArg UInt64.toBitVec (hcr .X22 (by simp [rs]))).trans ht.a,
      (congrArg UInt64.toBitVec (hcr .X23 (by simp [rs]))).trans ht.endA,
      (congrArg UInt64.toNat (hcr .X24 (by simp [rs]))).trans ht.turn,
      (congrArg UInt64.toBitVec (hcr .X25 (by simp [rs]))).trans ht.src,
      (congrArg UInt64.toBitVec (hcr .X26 (by simp [rs]))).trans ht.dst⟩,
      fun j hj ↦ (hfdmem j hj).trans ((memc j hj).trans (ht.mem j hj))⟩
    obtain ⟨dd, pc⟩ := d
    have hdpc : pc = Host.addrOf (k + b8Offset) := dp
    cases hdpc
    exact writeStep hp pre htd hi ((hpost.2.2.1 .X27 rfl).trans (UInt64.toBitVec_inj.mp e27))
      ((hpost.2.2.1 .X28 rfl).trans (UInt64.toBitVec_inj.mp e28))
      ((hpost.2.2.1 .X29 rfl).trans (UInt64.toBitVec_inj.mp e29)) prod cont
  have hnext : k + b6Offset + b6.length = k + b7Offset := by rw [Nat.add_assoc]; rfl
  rcases hic with hh | hh
  · simpa only [hh, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnext] using pc
  · simpa [hh, hnext] using pc

end

end NativeRustcVmArm.Whir.FoldRow
