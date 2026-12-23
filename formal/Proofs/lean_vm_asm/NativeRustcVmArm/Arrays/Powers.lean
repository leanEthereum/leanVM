module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Arrays.Powers.Exec
public meta import NativeRustcVmArm.Arrays.Powers.Exec

/-! `powers` writes the current power from `[sp]` and multiplies it by the indirect base.
The multiplication returns at `[sp, #24]`; the loop body copies it back to `[sp]`. -/
namespace NativeRustcVmArm.Arrays.Powers

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Powers NativeVm.Model
open NativeRustcVm (ewOf EWsAt EWAt)

public section

set_option linter.concreteInstances false

abbrev out (m : MachineData) : BitVec 64 := m.regs.X1.toBitVec
abbrev len (m : MachineData) : Nat := m.regs.X2.toNat
abbrev base (m : MachineData) : EW := ewOf m.dmem m.regs.X0.toBitVec

@[expose] def P (b : EW) (n : Nat) : Array EW × EW :=
  (List.range n).foldl (fun (acc : Array EW × EW) _ ↦ (acc.1.push acc.2, acc.2 * b)) (#[], 1)

theorem P_succ (b : EW) (n : Nat) : P b (n + 1) = ((P b n).1.push (P b n).2, (P b n).2 * b) := by
  unfold P
  rw [List.range_succ, List.foldl_append]
  rfl

theorem length_P (b : EW) (n : Nat) : (P b n).1.toList.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [P_succ]; simp [ih]

abbrev B (m : MachineData) := Body m 80 powersStack slots (out m) (24 * len m)

structure Inv (m : MachineData) (i : Nat) (s : MachineData) : Prop where
  body : B m s
  lt : i < len m
  ptr : s.regs.X20.toBitVec = out m + BitVec.ofNat 64 (24 * i)
  rem : s.regs.X21.toNat = 24 * (len m - i)
  basePtr : s.regs.X19 = m.regs.X0
  power : EWAt s.dmem (stackBelow m 80) (P (base m) i).2
  written : EWsAt s.dmem (out m) (P (base m) i).1.toList

private theorem keepBase {m s : MachineData} (hpre : PowersPre m) (hb : B m s) :
    EWAt s.dmem m.regs.X0.toBitVec (base m) := by
  obtain ⟨hs, ⟨hr, _⟩, hB, hBS, hsep⟩ := hpre
  refine Field.ewAt_keep (Field.ewAt_readable hB) hb.same fun p hp ↦ ?_
  rw [not_or]
  refine ⟨?_, Field.data_offStack hs hB.2 hBS hp⟩
  intro ho
  rw [inRange_iff, NativeRustcVm.inRange_iff hB.2] at hp
  rw [inRange_iff, NativeRustcVm.inRange_iff hr.2] at ho
  unfold Apart at hsep
  omega

private theorem stride (x : BitVec 64) :
    UnOp.apply (.ubfm 61 60) .W64 (x + (x <<< 1)) = BitVec.ofNat 64 (24 * x.toNat) := by
  rw [lsl3]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

variable [Host] {k : Nat}

private theorem place (hp : Placed code k) {b : List Directive} {j : Nat}
    (h : b.IsInfixAt code j) (hn : b ≠ [] := by native_decide) :
    b.IsInfixAt Host.prog (k + j) := h.trans hp.1 (by simpa using hn)

abbrev Post (m : MachineData) (s : MachineState) := s.pc = retOf m ∧ PowersPost m s.data

private theorem finish (hp : Placed code k) {m : MachineData} (hs : StackOk m powersStack)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b4Offset)) (hb : B m s.data)
    (hw : EWsAt s.data.dmem (out m) (P (base m) (len m)).1.toList) :
    Eventually (step1 Host.exe) (Post m) s := by
  obtain ⟨wf, hm⟩ := hb.exit_match hs (by native_decide) rfl
  refine exec_at (place hp b4_in_code) run_b4 wf hpc hm fun s' hm' hpc' ↦ .done _ ?_
  obtain ⟨hsaved, hx30, hd⟩ := hb.saved hm' wf (by simp [slots]) (by native_decide) rfl
  refine ⟨?_, ?_, ?_, hsaved⟩
  · simp only [PcOk, retOf] at hpc' ⊢
    rw [hpc', hx30]
  · rw [hd]; exact hw
  · intro p hp'; rw [hd]; exact hb.same p hp'

private theorem turn (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} (hpre : PowersPre m) {i : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b2Offset)) (h : Inv m i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Post m s' ∨
      (s'.pc = Host.addrOf (k + b2Offset) ∧ Inv m (i + 1) s'.data)) s := by
  have hpre' := hpre
  obtain ⟨hs, ⟨hO, hoff⟩, hB, hBS, _⟩ := hpre
  have g : Field.Geo m 80 powersStack := ⟨hs, by native_decide, by decide⟩
  have hi := h.lt
  obtain ⟨wf, hm⟩ := h.body.exit_match hs (by native_decide) rfl
  have blocks := place hp b2_in_code
  rw [← List.take_append_drop 6 b2] at blocks
  have blocks : b2a.IsInfixAt Host.prog (k + b2Offset) ∧
      b2b.IsInfixAt Host.prog (k + b2Offset + 6) := blocks.append
  refine exec_at blocks.1 run_b2a wf hpc hm fun s1 hm1 hp1 ↦ ?_
  have hb1 := h.body.of_block hm hm1 wf rfl (by native_decide)
  have hd1 := hm1.dmem_eq wf rfl
  let cell := out m + BitVec.ofNat 64 (24 * i)
  have hc : Readable s1.data cell 24 := elem_mapped hO hb1.kept hi
  have hin : ∀ p, InRange cell 24 p → InRange (out m) (24 * len m) p :=
    fun p hp ↦ inRange_mono hp (by omega)
  have hn : (out m).toNat + 24 * len m ≤ 2 ^ 64 := hO.2
  have cellOff : OffStack m cell 24 powersStack := by
    change OffStack m (out m) (24 * len m) powersStack at hoff
    unfold OffStack Apart at hoff ⊢
    dsimp only [cell]
    rw [toNat_add_ofNat' (by omega)]
    omega
  have wf1 := wf_one hc.1 hc.2
  have hm1' : Match (Env.ofMachine s1.data [(cell, 24)]) storeS s1.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
      ⟨by
        change (s1.data.regs.getXReg .X20).toBitVec = cell + 0#64
        rw [BitVec.add_zero]
        exact (hm1.regs .X20 _ rfl).trans h.ptr,
        trivial⟩ trivial trivial trivial
  obtain ⟨hk, hmem, h0, h1, h2⟩ := store_facts
  refine exec_at blocks.2 run_b2b wf1 hp1 hm1' fun s2 hm2 hp2 ↦ ?_
  have hb2 := hb1.of_write hs hm1' hm2 wf1 hin (after_eq run_b2b ▸ hk)
    (after_eq run_b2b ▸ hmem) cellOff g.le (fun p hp ↦ (scratch_before_slots p hp).2)
  have hsame2 := same_of_region0 hm2 wf1 (after_eq run_b2b ▸ hmem)
  have lw := loadEW (env := frameEnv m s.data 80) (r := 0) (o := 0) (by
    rw [add_ofNat_zero]; exact h.power)
  have reg8 : s1.data.regs.X8.toBitVec = (P (base m) i).2.c0.toBitVec :=
    (hm1.regs .X8 _ rfl).trans lw.1
  have reg9 : s1.data.regs.X9.toBitVec = (P (base m) i).2.c1.toBitVec :=
    (hm1.regs .X9 _ rfl).trans lw.2.1
  have reg10 : s1.data.regs.X10.toBitVec = (P (base m) i).2.c2.toBitVec :=
    (hm1.regs .X10 _ rfl).trans lw.2.2
  have wCell : EWAt s2.data.dmem cell (P (base m) i).2 := by
    have res := writeEW (r := 0) (o := 0) (n := 24) hm2
      (show (Env.ofMachine s1.data [(cell, 24)]).regions[0]? = some (cell, 24) from rfl) (by native_decide)
      (after_eq run_b2b ▸ h0) (after_eq run_b2b ▸ h1) (after_eq run_b2b ▸ h2)
    simp only [add_ofNat_zero, Sym.eval, Env.ofMachine_regs] at res
    change EWAt s2.data.dmem cell
      ⟨UInt64.ofBitVec s1.data.regs.X8.toBitVec, UInt64.ofBitVec s1.data.regs.X9.toBitVec,
        UInt64.ofBitVec s1.data.regs.X10.toBitVec⟩ at res
    simpa only [reg8, reg9, reg10, UInt64.ofBitVec_toBitVec] using res
  have written2 : EWsAt s2.data.dmem (out m) (P (base m) (i + 1)).1.toList := by
    rw [P_succ, Array.toList_push, NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_singleton, length_P]
    refine ⟨bytesAt_congr h.written (fun j hj ↦ (hsame2 _ ?_).trans (by
      rw [hd1]; rfl)), wCell⟩
    rw [length_flatMap_ewBytes, length_P] at hj
    intro h'
    rw [inRange_iff, NativeRustcVm.inRange_iff hc.2] at h'
    change (cell.toNat ≤ (out m + BitVec.ofNat 64 j).toNat ∧ _) at h'
    have he : cell.toNat = (out m).toNat + 24 * i := toNat_add_ofNat' (by omega)
    rw [he, toNat_add_ofNat' (by omega)] at h'
    omega
  have hp2a : s2.data.regs.X0.toBitVec = s2.data.regs.SP.toBitVec + 24#64 := by
    rw [hb2.sp]
    exact (hm2.regs .X0 _ rfl).trans (hm1.regs .X0 _ rfl)
  have hp2b : s2.data.regs.X1.toBitVec = s2.data.regs.SP.toBitVec := by
    rw [hb2.sp]
    exact (hm2.regs .X1 _ rfl).trans ((hm1.regs .X1 _ rfl).trans (by simp [Sym.eval]))
  have hp2c : s2.data.regs.X2.toBitVec = m.regs.X0.toBitVec :=
    (hm2.regs .X2 _ rfl).trans ((hm1.regs .X2 _ rfl).trans (congrArg UInt64.toBitVec h.basePtr))
  have r0 := hb2.localEW g (o := 24) (C := ewMulStack) (by native_decide) (by native_decide)
  have r1 := hb2.localEW g (o := 0) (C := ewMulStack) (by native_decide) (by native_decide)
  have hcall : EWMulPre s2.data := by
    refine ⟨hb2.stackOk hs rfl (by native_decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp2a]; exact r0.1
    · rw [hp2a]; exact r0.2
    · rw [hp2b, ← add_ofNat_zero s2.data.regs.SP.toBitVec]; exact r1.1
    · rw [hp2b, ← add_ofNat_zero s2.data.regs.SP.toBitVec]; exact r1.2
    · rw [hp2c]; exact Field.Readable.keep hB hb2.kept
    · rw [hp2c]; exact hb2.offCallee g (by native_decide) hBS
  have oldPower : EWAt s2.data.dmem s2.data.regs.X1.toBitVec (P (base m) i).2 := by
    rw [hp2b, hb2.sp]
    refine Field.ewAt_keep (by rw [hd1]; exact h.power) hsame2 fun p hp ↦ ?_
    intro ha
    exact Field.data_offStack hs (a := cell) hc.2 cellOff ha
      (hb1.localRange g (o := 0) (n := 24) (by native_decide) (by rw [hb1.sp, add_ofNat_zero]; exact hp))
  refine call_then hp2 hmul hcall fun s3 pc3 hpost ↦ ?_
  have hb3 := hb2.mulLocal g (by native_decide) (by native_decide) scratch_before_slots hp2a hpost
  have hProd := hpost.1 _ _ oldPower (hp2c.symm ▸ keepBase hpre' hb2)
  rw [hp2a, hb2.sp] at hProd
  have keepOut3 : ∀ p, InRange (out m) (24 * len m) p → s3.data.dmem.get? p = s2.data.dmem.get? p := by
    intro p hp
    refine hpost.2.1 p ?_
    have off := Field.data_offStack hs hO.2 hoff hp
    rintro (ha | ha)
    · rw [hp2a] at ha
      exact off (hb2.localRange g (o := 24) (n := 24) (by native_decide) ha)
    · unfold stackBelow at ha
      rw [hb2.sp] at ha
      exact off (inRange_stack (F := 80) (n := ewMulStack) (by native_decide) hs.2.1 ha)
  obtain ⟨wf3, hm3⟩ := hb3.exit_match hs (by native_decide) rfl
  refine exec_at (place hp b3_in_code) run_b3 wf3 pc3 hm3 fun s4 hm4 pc4 ↦ ?_
  obtain ⟨hregs, hw, hlow, hmid, hhigh⟩ := advance_facts
  obtain ⟨hb4, same4⟩ := hb3.of_scratch g (o := 0) (n := 24) hm4 rfl
    (fun r hr hnot ↦ (after_eq run_b3 ▸ hregs) r (mem_calleeRegs hr) (inSlots_false hnot))
    (after_eq run_b3 ▸ hw) (by native_decide)
    (fun p hp ↦ ⟨by have := (scratch_before_slots p hp).1; omega, (scratch_before_slots p hp).2⟩)
  have written4 : EWsAt s4.data.dmem (out m) (P (base m) (i + 1)).1.toList := by
    refine bytesAt_keep (n := 24 * len m) written2
      (by rw [length_flatMap_ewBytes, length_P]; omega) hO.2 fun p hp ↦ ?_
    refine (same4 p fun ha ↦ Field.data_offStack hs hO.2 hoff hp
      (hb3.localRange g (o := 0) (n := 24) (by native_decide) ha)).trans (keepOut3 p hp)
  have rem3 : s3.data.regs.X21.toNat = 24 * (len m - i) := by
    exact (congrArg UInt64.toNat ((hpost.2.2.1 .X21 rfl).trans
      ((Match.reg_eq hm1' hm2 rfl rfl).trans (Match.reg_eq hm hm1 rfl rfl)))).trans h.rem
  have test : (s3.data.regs.getXReg .X21).toBitVec = 24#64 ↔ i + 1 = len m := by
    rw [← BitVec.toNat_inj]
    change s3.data.regs.X21.toNat = 24 ↔ _
    rw [rem3]; omega
  simp only [PcOk] at pc4
  sym_simp at pc4
  have br := pc_ne pc4
  by_cases last : i + 1 = len m
  · exact Eventually.mono (finish hp hs (br.2 (test.mpr last)) hb4 (last ▸ written4)) fun _ q ↦ Or.inl q
  · refine .done _ (Or.inr ⟨(br.1 (fun e ↦ last (test.mp e))).trans (hp.label label_2_at),
      hb4, by omega, ?_, ?_, ?_, ?_, written4⟩)
    · have eq := hm2.regs .X20 _ rfl
      have pres := Match.reg_eq (r := .X20) hm3 hm4 rfl rfl
      change (s4.data.regs.getXReg .X20).toBitVec = _
      rw [pres, hpost.2.2.1 .X20 rfl, eq]
      change cell + BitVec.ofNat 64 24 = _
      dsimp only [cell]
      rw [NativeRustcVm.addr_add]
      congr 2
    · have e := hm4.regs .X21 _ rfl
      sym_simp at e
      change (s4.data.regs.getXReg .X21).toBitVec.toNat = _
      rw [e, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 24 ≤ s3.data.regs.X21.toNat; omega)]
      change s3.data.regs.X21.toNat - 24 = _
      omega
    · exact (Match.reg_eq (r := .X19) hm3 hm4 rfl rfl).trans ((hpost.2.2.1 .X19 rfl).trans
        ((Match.reg_eq hm1' hm2 rfl rfl).trans ((Match.reg_eq hm hm1 rfl rfl).trans h.basePtr)))
    · have load := loadEW (env := frameEnv m s3.data 80) (r := 0) (o := 24) hProd
      have res := writeEW (r := 0) (o := 0) (n := 80) hm4
        (show (frameEnv m s3.data 80).regions[0]? = some (stackBelow m 80, 80) from rfl) (by native_decide)
        (after_eq run_b3 ▸ hlow) (after_eq run_b3 ▸ hmid) (after_eq run_b3 ▸ hhigh)
      rw [P_succ]
      simpa only [add_ofNat_zero, Sym.eval, load.1, show (frameEnv m s3.data 80).load 0 32 8 = _ from load.2.1,
        show (frameEnv m s3.data 80).load 0 40 8 = _ from load.2.2, UInt64.ofBitVec_toBitVec] using res

/-- `powers` initializes its output slice and meets its exact frame contract. -/
theorem powers_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmArm.Vm.Powers.entryLabel) PowersPre PowersPost := by
  intro m hpre
  rw [hp.label entry_at]
  have hs := hpre.1
  have hn : (out m).toNat + 24 * len m ≤ 2 ^ 64 := hpre.2.1.1.2
  obtain ⟨wf, hm⟩ := entry_match hs (show 80 ≤ powersStack by native_decide) rfl
  refine exec_then (place hp b0_in_code) run_b0 wf hm fun s0 hm0 pc0 ↦ ?_
  obtain ⟨hslots, hmem, hregs, hw0, hw1, hw2⟩ := entry_frame
  have hb : B m s0.data := Body.of_entry hs (by native_decide) hm0 rfl (after_eq run_b0 ▸ hslots)
    (after_eq run_b0 ▸ hregs) (after_eq run_b0 ▸ hmem)
  simp only [PcOk] at pc0
  sym_simp at pc0
  have br := pc_cond pc0
  have test : ((m.regs.getXReg .X2).toBitVec == 0#64) = true ↔ len m = 0 := by
    rw [beq_iff_eq, ← BitVec.toNat_inj]; rfl
  by_cases hz : len m = 0
  · refine finish hp hs ((br.1 (test.mpr hz)).trans (hp.label label_3_at)) hb ?_
    rw [hz]; exact NativeRustcVm.ewsAt_nil _ _
  · refine exec_at (place hp b1_in_code) (exec_after run_b0 run_b1) wf (br.2 (fun e ↦ hz (test.mp e)))
      hm0 fun s1 hm1 pc1 ↦ ?_
    have hI : Inv m 0 s1.data := by
      refine ⟨Body.of_entry hs (by native_decide) hm1 rfl (by native_decide) (by native_decide)
        (by native_decide), Nat.pos_of_ne_zero hz, ?_, ?_, ?_, ?_, NativeRustcVm.ewsAt_nil _ _⟩
      · rw [Nat.mul_zero, add_ofNat_zero]; exact hm1.regs .X20 _ rfl
      · have e := hm1.regs .X21 _ rfl
        change (s1.data.regs.getXReg .X21).toBitVec.toNat = _
        rw [e]
        simp only [Sym.eval, BinOp.apply, UnOp.apply, shiftW, Sym.ext_W64, Sym.low_W64, Env.ofMachine_regs]
        have hscale := stride m.regs.X2.toBitVec
        simp only [UnOp.apply, Sym.ext_W64, Sym.low_W64] at hscale
        rw [show m.regs.getXReg .X2 = m.regs.X2 from rfl, hscale, BitVec.toNat_ofNat, Nat.sub_zero]
        change (24 * len m) % (2 ^ 64) = 24 * len m
        omega
      · exact (Field.reg_word hm1 (r := .X19) rfl).trans (UInt64.ofBitVec_toBitVec _)
      · have res := writeEW (r := 0) (o := 0) (n := 80) hm1
          (show (frameEnv m m 80).regions[0]? = some (stackBelow m 80, 80) from rfl) (by native_decide)
          (by exact after_eq run_b0 ▸ hw0) (by exact after_eq run_b0 ▸ hw1) (by exact after_eq run_b0 ▸ hw2)
        rw [add_ofNat_zero] at res
        exact res
    simp only [PcOk, b1_length, b1Length] at pc1
    refine Sym.loop (fun n s ↦ s.pc = Host.addrOf (k + b2Offset) ∧ ∃ i, len m - i = n ∧ Inv m i s.data)
      (fun n s ⟨pc, i, hn, hi⟩ ↦ ?_) ⟨pc1, 0, rfl, hI⟩
    refine Eventually.mono (turn hp hmul hpre pc hi) fun s' h ↦ ?_
    rcases h with h | ⟨pc', hi'⟩
    · exact Or.inl h
    · exact Or.inr ⟨len m - (i + 1), by have := hi'.lt; omega, pc', i + 1, rfl, hi'⟩

end
end NativeRustcVmArm.Arrays.Powers
