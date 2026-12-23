module

public import NativeRustcVmArm.Bus.AccumulateSide.Loop7
public import NativeRustcVmArm.Bus.AccumulateSide.Exit

/-! Accumulate the padding limbs and branch on the decremented table count. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout

public section

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW} {k : Nat}

private theorem advanceValue {j i : Nat} (hi : i < 38 ∨ i = 47) :
    TV SL m0 L rows bl Fm j (if 27 ≤ i && i ≤ 35 then i + 100 else i) =
      TV SL m0 L rows bl Fm (j + 1) i := by
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases ht : 27 ≤ i ∧ i ≤ 35
  · have hn : ¬(127 ≤ i ∧ i ≤ 135) := by omega
    have hs : 127 ≤ i + 100 ∧ i + 100 ≤ 135 := by omega
    rw [ite_eq_left ht]
    simp only [TV, tableValues, ite_eq_left hs, ite_eq_right hn, ite_eq_left ht, Nat.add_sub_cancel]
  · have hn : ¬(127 ≤ i ∧ i ≤ 135) := by omega
    have hs : ¬(40 ≤ i ∧ i ≤ 52 ∧ i ≠ 47) := by omega
    rw [ite_eq_right ht]
    simp only [TV, tableValues, ite_eq_right hn, ite_eq_right ht, ite_eq_right hs]

private theorem advanceHead {m : MachineData} {j : Nat}
    (hs : St m0 (TV SL m0 L rows bl Fm j) nextHead m) :
    St m0 (TV SL m0 L rows bl Fm (j + 1)) tableHead m := by
  refine ⟨hs.fr, ?_⟩
  intro p hp
  have he := hs.hd _ (List.mem_map_of_mem hp)
  change tval (rs0 m0) m p.1 = _ at he
  have hsmall : p.2 < 38 ∨ p.2 = 47 := of_decide_eq_true (List.all_eq_true.mp
    (show tableHead.all (fun p ↦ decide (p.2 < 38 ∨ p.2 = 47)) = true by native_decide) p hp)
  exact he.trans (advanceValue hsmall)

/-- `b33` performs the three XORs, reloads the scratch and beta cursors, and decides whether
another input block remains. -/
theorem tableLatch (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {j : Nat} (hj : j < bl.length) {m : MachineData} (hst : St m0 (TV SL m0 L rows bl Fm j) tablePadKept m)
    (ht : NativeRustcVm.EWAt m.dmem (frameWord m0 224) (pterm SL m0 (BA L rows bl) j))
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm (j + 1)).1)
    {R : MachineState → Prop}
    (again : ∀ m', j + 1 < bl.length → St m0 (TV SL m0 L rows bl Fm (j + 1)) tableHead m' →
      FormsAt m'.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm (j + 1)).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b23Offset)⟩)
    (done : ∀ m', j + 1 = bl.length → St m0 (TV SL m0 L rows bl Fm j) tableExit m' →
      FormsAt m'.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm (j + 1)).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b34Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b33Offset)⟩ := by
  let B := BA L rows bl
  let env := Env.ofMachine m [(base m0 F, F)]
  have hwf := wf0 h hst.fr.kept
  have hh := hst.lift (by native_decide) 0 []
  have hv : (Sym.load 0 144 8).eval env = (bl.length - j).toUInt64.toBitVec := by
    rw [Holds.evc hh (i := 33) (by native_decide)]
    change (B.size - j).toUInt64.toBitVec = _
    rw [BA_size]
  have hlim := tableCountBound h
  have hn : (bl.length - j).toUInt64.toNat = bl.length - j :=
    UInt64.toNat_ofNat_of_lt' (by change bl.length - j < 2 ^ 64; omega)
  have hdec : (BitVec.ofNat 64 (bl.length - j) - 1#64) = BitVec.ofNat 64 (bl.length - (j + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by show 1 ≤ (bl.length - j) % 18446744073709551616; omega)]
    change (bl.length - j) % 18446744073709551616 - 1 = (bl.length - (j + 1)) % 18446744073709551616
    omega
  let E : List (Sym × Nat) := [(.reg .X11, 130), (.reg .X23, 131), (.reg .X22, 132),
    (.reg .X12, 133), (.reg .X13, 37)]
  let D := nextHead.filter (fun p ↦ !(E.contains p))
  refine St.run (A := 0) (rs := []) (sz := [368]) h.stack rfl
    (b33_in_code.trans hp.1 (by simp [b33])) run_b33 hst.fr hh hwf (matchF h hst.fr.sp)
    rfl (by native_decide) (D' := D) (E := E) (by native_decide) (by native_decide) ?_ ?_
  · intro st hs p hp
    have h0 := tableLocalWord ht.limb0
    have h1 : (Sym.load 0 232 8).eval env = (pterm SL m0 B j).c1.toBitVec :=
      tableLocalWord (by simpa only [frameWord, NativeRustcVm.addr_add_add] using ht.limb1)
    have h2 : (Sym.load 0 240 8).eval env = (pterm SL m0 B j).c2.toBitVec :=
      tableLocalWord (by simpa only [frameWord, NativeRustcVm.addr_add_add] using ht.limb2)
    simp only [E, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only [Prod.fst, Prod.snd]
    · rw [tval_reg_of hs rfl, ofBitVec_eor, h0, Holds.evc hh (i := 30) (by native_decide)]
      change _ = (stAt Fm m0.regs.X3.toNat B SL (wA m0) (betaA m0) (ptA m0) (j + 1)).2.c0
      rw [stAt_succ]
      change _ = ((sta SL m0 B Fm j).2 + pterm SL m0 B j).c0
      rw [add_c0, UInt64.xor_comm, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]
      rfl
    · rw [tval_reg_of hs rfl, ofBitVec_eor, h1, Holds.evc hh (i := 31) (by native_decide)]
      change _ = (stAt Fm m0.regs.X3.toNat B SL (wA m0) (betaA m0) (ptA m0) (j + 1)).2.c1
      rw [stAt_succ]
      change _ = ((sta SL m0 B Fm j).2 + pterm SL m0 B j).c1
      rw [add_c1, UInt64.xor_comm, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]
      rfl
    · rw [tval_reg_of hs rfl, ofBitVec_eor, h2, Holds.evc hh (i := 32) (by native_decide)]
      change _ = (stAt Fm m0.regs.X3.toNat B SL (wA m0) (betaA m0) (ptA m0) (j + 1)).2.c2
      rw [stAt_succ]
      change _ = ((sta SL m0 B Fm j).2 + pterm SL m0 B j).c2
      rw [add_c2, UInt64.xor_comm, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]
      rfl
    · rw [tval_reg_of hs rfl, tableSub, hv]
      change UInt64.ofBitVec (BitVec.ofNat 64 (bl.length - j) - 1#64) = (B.size - (j + 1)).toUInt64
      rw [hdec, BA_size]
      rfl
    · rw [tval_reg_of hs rfl]
      rfl
  · intro st hs pc hf
    have hG' := forms_wrOk h (.inl rfl) hs hwf (by native_decide) hG
    let c := SBool.not (.cmp .eq .W64 (.load 0 144 8) (.lit 1))
    have he : c.eval env = decide (j + 1 < bl.length) := by
      change (!(SBool.cmp .eq .W64 (.load 0 144 8) (.lit 1)).eval env) = _
      rw [cmp_eq_lit env hv (by native_decide), hn]
      by_cases hj' : j + 1 < bl.length
      · have : bl.length - j ≠ 1 := by omega
        simp [hj', this]
      · have : bl.length - j = 1 := by omega
        simp [hj', this]
    change st.pc = (if c.eval env then _ else _) at pc
    rw [he] at pc
    by_cases hj' : j + 1 < bl.length
    · rw [ite_eq_left (by simp [hj']), hp.label (j := b23Offset) label_14_at] at pc
      cases st with | mk data ptr =>
        dsimp at pc
        subst ptr
        exact again data hj' (advanceHead ⟨hf.fr, Holds.sub hf.hd (by native_decide)⟩) hG'
    · rw [ite_eq_right (by simp [hj']), Nat.add_assoc, b33_next] at pc
      cases st with | mk data ptr =>
        dsimp at pc
        subst ptr
        exact done data (by omega) ⟨hf.fr, Holds.sub hf.hd (by native_decide)⟩ hG'

/-- The non-branching latch path jumps past the unreachable invalid-count case. -/
theorem tableExitJump (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {j : Nat} {m : MachineData} (hst : St m0 (TV SL m0 L rows bl Fm j) tableExit m)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (TV SL m0 L rows bl Fm j) tableExit m' → m'.dmem = m.dmem →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b36Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b34Offset)⟩ := by
  have hwf := wf0 h hst.fr.kept
  have hh := hst.lift (by native_decide) 0 []
  refine St.run (A := 0) (rs := []) (sz := [368]) h.stack rfl
    (b34_in_code.trans hp.1 (by simp [b34])) run_b34 hst.fr hh hwf (matchF h hst.fr.sp)
    rfl (by native_decide) (D' := tableExit) (E := []) (by native_decide) (by native_decide)
    (fun _ _ ↦ holds_nil _ _ _) ?_
  intro st hs pc hf
  change st.pc = Labels.label ".LAccumulateSide_19" at pc
  rw [hp.label (j := b36Offset) label_19_at] at pc
  have hm := hs.dmem_eq hwf rfl
  cases st with | mk data ptr =>
    dsimp at pc
    subst ptr
    exact cont data (by simpa only [List.append_nil] using hf) hm

end
end NativeRustcVmArm.Bus.AccumulateSide
