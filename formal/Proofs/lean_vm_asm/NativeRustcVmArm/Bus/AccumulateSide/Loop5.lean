module

public import NativeRustcVmArm.Bus.AccumulateSide.LoopEnv
public import Bridge.NativeRustcVmArm.Code.Vm.PaddingWeight.Names

/-! Accumulate the selector and call `padding_weight` for the owner's row geometry. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout

public section

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW} {k : Nat}

omit [Host] in
theorem tableScratchOnStack [Labels] (h : Pre L rows bl Fm SL m0) {d d' : DataMem} {f : FormW}
    (hc : SameOutside d d' (InRange (stackBelow m0 N) N)) (hf : FormBufAt d m0.regs.X2.toBitVec f) :
    FormBufAt d' m0.regs.X2.toBitVec f := by
  have ho : InOk m0 m0.regs.X2.toBitVec formBufBytes N :=
    (h.outputOk (m0.regs.X2.toBitVec, formBufBytes) (by simp [written])).1
  exact NativeRustcVm.Tables.FormBufAt.of_same hf (Same.of_sameOutside hc fun _ hi ↦
    not_inRange_of_apart ho.2 ho.1.2 (Bus.stack_noWrap h.stack) hi)

omit [Host] in
theorem tableLocalApart [Labels] {m' m'' : MachineData} (h : Pre L rows bl Fm SL m0)
    (hsp : m'.regs.SP.toBitVec = base m0 F) {s o a : Nat} (hs : F + s ≤ N)
    (ho : o + 24 ≤ F) (ha : a + 24 ≤ F) (hap : a + 24 ≤ o ∨ o + 24 ≤ a)
    (hchg : Changes m' m'' s (frameWord m0 o) 24) {x : EW}
    (hx : NativeRustcVm.EWAt m'.dmem (frameWord m0 a) x) :
    NativeRustcVm.EWAt m''.dmem (frameWord m0 a) x := by
  exact EWAt.of_same hx (same_call hsp (hs.trans (N_le h)) (outs_frame h)
    (NativeRustcVm.SameOutside.mono hchg fun _ hq ↦ hq.elim (fun hq ↦ .inr (.inl hq)) .inl) ha ho hap) le_rfl

/-- `b29`: advance the two cursors, accumulate all selector limbs and read the row count. -/
theorem tablePaddingWeight (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hpw : Spec (Labels.label NativeRustcVmArm.Vm.PaddingWeight.entryLabel) PaddingWeightPre PaddingWeightPost)
    {j : Nat} (hj : j < bl.length) {m : MachineData}
    (hst : St m0 (TV SL m0 L rows bl Fm j) tableAddKept m)
    (hg : FormBufAt m.dmem m0.regs.X2.toBitVec (gf m0 (BA L rows bl) j))
    (hsel : NativeRustcVm.EWAt m.dmem (frameWord m0 248) (tsl SL m0 j))
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm (j + 1)).1)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (TV SL m0 L rows bl Fm j) tablePadKept m' →
      FormBufAt m'.dmem m0.regs.X2.toBitVec (gf m0 (BA L rows bl) j) →
      NativeRustcVm.EWAt m'.dmem (frameWord m0 248) (tsl SL m0 j) →
      NativeRustcVm.EWAt m'.dmem (frameWord m0 224) (pw m0 (BA L rows bl) j) →
      FormsAt m'.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm (j + 1)).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b30Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b29Offset)⟩ := by
  let rs := [(m0.regs.X6.toBitVec, 128)]
  let env := Env.ofMachine m ((base m0 F, F + 0) :: rs)
  let B := BA L rows bl
  let b := blk B j
  have hown : b.owner < 6 := blockOwner h hj
  have howner : b.owner < nTables := by simpa only [nTables_eq_six] using hown
  have hwf := tableLayoutWf h hst.fr.kept
  have hh := hst.lift (by native_decide) 0 rs
  have hm := matchTableLayout h hj hst
  have hstart : env.regs .X29 = (tableWord b.owner 2).toBitVec := Holds.evc hh (s := .reg .X29) (i := 44) (by native_decide)
  have hlen : env.regs .X28 = (tableWord b.owner 3).toBitVec := Holds.evc hh (s := .reg .X28) (i := 45) (by native_decide)
  have hguard := tablePaddingGuard_ok hown hstart hlen
  have hht : (tableLayoutRead 32).eval env = b.logRows.toUInt64.toBitVec := by
    rw [tableLayoutWord h hj hst (.inl rfl), ht_word h howner]
    have hb : b.logRows = L.tableLogHeights.getD b.owner 0 := by
      dsimp only [b, B]; rw [blk_eq hj]; rfl
    rw [hb]
  have hrw : (tableLayoutRead 80).eval env = b.rows.toUInt64.toBitVec := by
    rw [tableLayoutWord h hj hst (.inr rfl), rw_word h howner]
    have hb : b.rows = rows.getD b.owner 0 := by
      dsimp only [b, B]; rw [blk_eq hj]; rfl
    rw [hb]
  have hlog : b.logRows ≤ 30 := by
    have hb : b.logRows = L.tableLogHeights.getD b.owner 0 := by
      dsimp only [b, B]; rw [blk_eq hj]; rfl
    rw [hb]
    exact ht_le h b.owner
  have hlen' : b.logRows.toUInt64.toNat = b.logRows :=
    UInt64.toNat_ofNat_of_lt' (by change b.logRows < 2 ^ 64; omega)
  let E : List (Sym × Nat) := [(.load 0 168 8, 127), (.reg .X29, 128), (.load 0 160 8, 129),
    (.reg .X25, 134), (.reg .X21, 135), (.reg .X26, 36), (.reg .X22, 48), (.reg .X20, 45)]
  let D := tablePadKept.filter (fun p ↦ !(E.contains p))
  refine St.run (A := 0) (rs := rs) (sz := [368, 128]) h.stack rfl
    (b29_in_code.trans hp.1 (by simp [b29])) run_b29 hst.fr hh hwf hm rfl (by native_decide)
    (D' := D) (E := E) (by native_decide) (by native_decide) ?_ ?_
  · intro st hs p hp
    simp only [E, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [Prod.fst, Prod.snd]
    · rw [tval_write hs rfl rfl (by native_decide) (by intro i hi; interval_cases i <;> rfl), ofBitVec_eor,
        Holds.evc hh (i := 40) (by native_decide), Holds.evc hh (i := 27) (by native_decide)]
      change _ = (onesT SL (ptA m0) (j + 1)).c0
      rw [onesT_succ, add_c0, UInt64.xor_comm]
      rfl
    · rw [tval_reg_of hs rfl, ofBitVec_eor, Holds.evc hh (i := 41) (by native_decide), Holds.evc hh (i := 28) (by native_decide)]
      change _ = (onesT SL (ptA m0) (j + 1)).c1
      rw [onesT_succ, add_c1, UInt64.xor_comm]
      rfl
    · rw [tval_write hs rfl rfl (by native_decide) (by intro i hi; interval_cases i <;> rfl), ofBitVec_eor,
        Holds.evc hh (i := 42) (by native_decide), Holds.evc hh (i := 29) (by native_decide)]
      change _ = (onesT SL (ptA m0) (j + 1)).c2
      rw [onesT_succ, add_c2, UInt64.xor_comm]
      rfl
    · rw [tval_reg_of hs rfl, tableAdd, Holds.evc hh (i := 34) (by native_decide)]
      change UInt64.ofBitVec ((m0.regs.X7.toBitVec + BitVec.ofNat 64 (80 + 16 * j)) + BitVec.ofNat 64 16) = _
      rw [NativeRustcVm.addr_add_add, show 80 + 16 * j + 16 = 80 + 16 * (j + 1) by omega]
      rfl
    · rw [tval_reg_of hs rfl, tableAdd, Holds.evc hh (i := 35) (by native_decide)]
      change UInt64.ofBitVec ((m0.regs.X4.toBitVec + BitVec.ofNat 64 (8 + 16 * j)) + BitVec.ofNat 64 16) = _
      rw [NativeRustcVm.addr_add_add, show 8 + 16 * j + 16 = 8 + 16 * (j + 1) by omega]
      rfl
    · rw [tval_reg_of hs rfl]
      rfl
    · rw [tval_reg_of hs rfl, tableEvalIte hguard, tablePaddingPointer hstart]
      rfl
    · rw [tval_reg_of hs rfl, tableEvalIte hguard, Holds.evc hh (i := 45) (by native_decide), UInt64.ofBitVec_toBitVec]
  · intro st hs pc hs'
    have stc : St m0 (TV SL m0 L rows bl Fm j) tablePadKept st.data :=
      ⟨hs'.fr, Holds.sub hs'.hd (by native_decide)⟩
    have hp0 : st.data.regs.X0.toBitVec = frameWord m0 224 := hs.regs .X0 _ rfl
    have hp1 : st.data.regs.X1 = stackArg m0 40 :=
      reg_of hh hs (r := .X1) (s := .load 0 112 8) (i := 13) rfl (List.contains_iff_mem.mp (by native_decide))
    have hp2 : st.data.regs.X2.toNat = min b.logRows (stackArg m0 48).toNat := by
      change (st.data.regs.getXReg .X2).toBitVec.toNat = _
      rw [hs.regs .X2 _ rfl]
      change (if (SBool.cmp .ult .W64 (tableLayoutRead 32) (.reg .X27)).eval env
        then (tableLayoutRead 32).eval env else (Sym.reg .X27).eval env).toNat = _
      have hn : (Sym.reg .X27).eval env = (stackArg m0 48).toBitVec := Holds.evc hh (i := 14) (by native_decide)
      rw [cmp_ult env hht hn, hlen']
      by_cases hc : b.logRows < (stackArg m0 48).toNat
      · rw [ite_eq_left (by simp [hc]), hht, UInt64.toNat_toBitVec, hlen', Nat.min_eq_left (by omega)]
      · rw [ite_eq_right (by simp [hc]), hn, UInt64.toNat_toBitVec, Nat.min_eq_right (by omega)]
    have hp3 : st.data.regs.X3.toNat = b.rows % 2 ^ 64 := by
      change (st.data.regs.getXReg .X3).toBitVec.toNat = _
      rw [hs.regs .X3 _ rfl, hrw]
      rfl
    have hp2le : st.data.regs.X2.toNat ≤ (stackArg m0 48).toNat := by rw [hp2]; exact Nat.min_le_right _ _
    have hpt : InOk m0 (stackArg m0 40).toBitVec (24 * (stackArg m0 48).toNat) N :=
      (h.inputOk ((stackArg m0 40).toBitVec, 24 * (stackArg m0 48).toNat) (by simp [inputs])).1
    have hsmall : InOk m0 (stackArg m0 40).toBitVec (24 * st.data.regs.X2.toNat) N := by
      refine ⟨⟨fun i hi ↦ hpt.1.1 i (by omega), ?_⟩, ?_⟩
      · have ht := hpt.1.2
        unfold NoWrap at ht ⊢
        omega
      · exact NativeRustcVm.Apart.mono hpt.2 (Nat.le_refl _) (by omega) (Nat.le_refl _) (Nat.le_refl _)
    have hmaps := frame_operand h stc.fr (o := 224) (n := 24) (by native_decide) (by native_decide) le_pw
    have hPre : PaddingWeightPre st.data := by
      refine ⟨stc.fr.stackOk h.stack (by native_decide) le_pw, lt_of_le_of_lt hp2le h.pn, ?_, hp0 ▸ hmaps.1, hp0 ▸ hmaps.2⟩
      rw [show st.data.regs.X1 = stackArg m0 40 from hp1]
      exact ⟨Bus.Fr.readable stc.fr hsmall.1, Bus.Fr.offStack stc.fr h.stack hsmall.2 le_pw⟩
    rw [show k + b29Offset + b29.length = k + b30Offset by rw [Nat.add_assoc, b29_next]] at pc
    refine St.call h stc le_pw (lo := 224) (n := 24) (by native_decide) (by native_decide) hpw pc hPre ?_ ?_
    · intro m' hq
      have hc : Changes st.data m' paddingWeightStack (frameWord m0 224) 24 := hp0 ▸ hq.2.1
      exact ⟨NativeRustcVm.SameOutside.mono hc fun _ hq ↦ hq.elim (fun hq ↦ .inr (.inl hq)) .inl, hq.2.2⟩
    · intro m' hf hq _
      have hc : Changes st.data m' paddingWeightStack (frameWord m0 224) 24 := hp0 ▸ hq.2.1
      have hpval := hq.1
      have he : slice st.data st.data.regs.X1 st.data.regs.X2 = (ptA m0).extract 0 b.logRows := by
        rw [hp1, slice_low (n := stackArg m0 48) hp2, pt_eq h stc.fr]
      rw [hp0, hp3, he, paddingWeight_mod64 _ _ (by
        have hs : (ptA m0).size = (stackArg m0 48).toNat := by simp [ptA, accArgs, slice]
        simpa [Array.size_extract, hs] using lt_of_le_of_lt (Nat.min_le_right b.logRows (stackArg m0 48).toNat) h.pn)] at hpval
      have hB := frameworkWrites h.stack hs hwf (by native_decide)
      have hC := sameLocalCall h.stack stc.fr.sp le_pw (by native_decide) hc
      exact cont m' hf (tableScratchOnStack h hC (tableScratchOnStack h hB hg))
        (tableLocalApart h stc.fr.sp le_pw (by native_decide) (by native_decide) (.inr (by native_decide)) hc
          (EWAt.of_same hsel (same_block (F_le h) hs hwf (by native_decide) (by native_decide)) le_rfl))
        hpval (tableFormsOnStack h hC (tableFormsOnStack h hB hG))

end
end NativeRustcVmArm.Bus.AccumulateSide
