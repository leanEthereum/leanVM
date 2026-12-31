module

public import NativeRustcVmArm.Bus.AccumulateSide.Loop2
public import NativeRustcVmArm.Bus.AccumulateSide.LoopUpdate

/-! Read the current block, call `block_form` into caller scratch, and check its owner. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout

public section

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW} {k : Nat}

abbrev blockAddress (m0 : MachineData) (j : Nat) : BitVec 64 :=
  m0.regs.X4.toBitVec + BitVec.ofNat 64 (16 * j)

omit [Host] in
theorem blockRegion [Labels] (h : Pre L rows bl Fm SL m0) {j : Nat} (hj : j < bl.length) :
    ROk m0 0 (blockAddress m0 j, 16) :=
  ROk.sub (h.inputOk (m0.regs.X4.toBitVec, 16 * bl.length) (by simp [inputs])).1 (by omega) (by decide)

omit [Host] in
theorem blockCursor [Labels] {j : Nat} {m : MachineData} {D : List (Sym × Nat)}
    (hst : St m0 (TV SL m0 L rows bl Fm j) D m) {r : XReg}
    (hr : D.contains (.reg r, 35) = true) :
    (m.regs.getXReg r).toBitVec = blockAddress m0 j + BitVec.ofNat 64 8 := by
  rw [Holds.regv hst.hd hr]
  change m0.regs.X4.toBitVec + BitVec.ofNat 64 (8 + 16 * j) = _
  rw [blockAddress, NativeRustcVm.addr_add_add, Nat.add_comm 8]

omit [Host] in
theorem blockWord [Labels] (h : Pre L rows bl Fm SL m0) {j : Nat} (hj : j < bl.length)
    {m : MachineData} (hf : Fr m0 F N slots keep (outs m0) m) {o : Nat} (ho : o + 8 ≤ 16) :
    (Sym.load 1 o 8).eval (Env.ofMachine m [(base m0 F, F), (blockAddress m0 j, 16)]) =
      (NativeRustcVm.wordOf m0.dmem (m0.regs.X4.toBitVec + BitVec.ofNat 64 (16 * j + o))).toBitVec := by
  rw [load_rk (m := m) (b := blockAddress m0 j) (n := 16) rfl, blockAddress,
    NativeRustcVm.addr_add_add, word_in h hf (n := 16 * bl.length) (by simp [inputs]) (by omega)]

omit [Host] in
theorem tagOneFalls [Labels] {env : Env} (h : (Sym.reg .X0).eval env = 1#64) :
    (SBool.not (.bit .W32 (.reg .X0) 0)).eval env = false := by
  change env.regs .X0 = 1#64 at h
  simp only [SBool.eval, Sym.eval, h]
  decide

/-- `b25`: construct the owner’s form into the mutable scratch argument. -/
theorem tableForm (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hbf : Spec (Labels.label NativeRustcVmArm.Vm.BlockForm.entryLabel) BlockFormPre BlockFormPost)
    {j : Nat} (hj : j < bl.length) {m : MachineData}
    (hst : St m0 (TV SL m0 L rows bl Fm j) tableEqKept m)
    (hsel : NativeRustcVm.EWAt m.dmem (frameWord m0 637) (tsl SL m0 j))
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm j).1)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (TV SL m0 L rows bl Fm j) tableTag m' →
      FormBufAt m'.dmem m0.regs.X2.toBitVec (gf m0 (BA L rows bl) j) →
      NativeRustcVm.EWAt m'.dmem (frameWord m0 637) (tsl SL m0 j) →
      FormsAt m'.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm j).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b26Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b25Offset)⟩ := by
  let rs := [(blockAddress m0 j, 16)]
  have hwf := wf1 h hst.fr.kept (blockRegion h hj)
  have hm : Match (Env.ofMachine m ((base m0 F, F + 0) :: rs)) sB m :=
    matchR h hst.fr.sp (blockCursor hst (r := .X23) (by decide))
  have h0 := tval_load (rs := (base m0 F, F + 0) :: rs) (r := 0) (o := 637) rfl hsel.limb0
  have h1 := tval_load (rs := (base m0 F, F + 0) :: rs) (r := 0) (o := 256) rfl
    (by simpa only [frameWord, NativeRustcVm.addr_add_add] using hsel.limb1)
  have h2 := tval_load (rs := (base m0 F, F + 0) :: rs) (r := 0) (o := 264) rfl
    (by simpa only [frameWord, NativeRustcVm.addr_add_add] using hsel.limb2)
  let dSel : List (Sym × Nat) := [(.load 0 637 8, 40), (.load 0 256 8, 41), (.load 0 264 8, 42)]
  have hS : Holds ((base m0 F, F + 0) :: rs) (TV SL m0 L rows bl Fm j) dSel m := by
    intro p hp
    simp only [dSel, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  have hh := Holds.append (hst.lift (by decide) 0 rs) hS
  let kept := tableBlockKept.filter (fun p ↦ p.1 != .reg .X23)
  refine St.run (A := 0) (rs := rs) (sz := [368, 16]) h.stack rfl
    (b25_in_code.trans hp.1 (by simp [b25])) run_b25 hst.fr hh hwf hm rfl (by decide)
    (D' := kept) (E := [(.reg .X23, 35)]) (by decide) (by decide) ?_ ?_
  · intro st hs
    apply holds_reg hs rfl
    change UInt64.ofBitVec (blockAddress m0 j + BitVec.ofNat 64 8) = _
    rw [← blockCursor hst (r := .X23) (by decide), Holds.regv hst.hd (i := 35) (by decide),
      UInt64.ofBitVec_toBitVec]
  · intro st hs pc hst'
    have hp0 : st.data.regs.X0.toNat = bl[j].tuple := by
      change (st.data.regs.getXReg .X0).toBitVec.toNat = _
      rw [hs.regs .X0 _ rfl, blockWord h hj hst.fr (by decide), (bl_words h hj).2,
        UInt64.toNat_toBitVec, Nat.toUInt64, UInt64.toNat_ofNat_of_lt']
      have ht := (h.bown bl[j] (List.getElem_mem hj)).2
      exact Nat.lt_trans ht (by decide +kernel)
    have hp1 : st.data.regs.X1 = stackArg m0 16 :=
      reg_of hh hs (r := .X1) (s := .load 0 80 8) (i := 10) rfl (List.contains_iff_mem.mp (by decide))
    have hp2 : st.data.regs.X2 = stackArg m0 24 :=
      reg_of hh hs (r := .X2) (s := .load 0 88 8) (i := 11) rfl (List.contains_iff_mem.mp (by decide))
    have hp3 : st.data.regs.X3 = stackArg m0 32 :=
      reg_of hh hs (r := .X3) (s := .reg .X19) (i := 12) rfl (List.contains_iff_mem.mp (by decide))
    have hp4 : st.data.regs.X4 = m0.regs.X2 :=
      reg_of hh hs (r := .X4) (s := .reg .X24) (i := 2) rfl (List.contains_iff_mem.mp (by decide))
    rw [show k + b25Offset + b25.length = k + b26Offset by rw [Nat.add_assoc, b25_next]] at pc
    have hb : St m0 (TV SL m0 L rows bl Fm j) tableBlockKept st.data :=
      ⟨hst'.fr, Holds.sub hst'.hd (by decide)⟩
    refine St.blockFormCall h hbf hb hj (by decide) pc hp0 hp1 hp2 hp3 hp4 fun m' hs' htag hg hc ↦ ?_
    have hf := forms_wrOk h (.inl rfl) hs hwf (by decide) hG
    have hforms : InOk m0 m0.regs.X1.toBitVec formsBytes N :=
      (h.outputOk (m0.regs.X1.toBitVec, formsBytes) (by simp [written])).1
    have hscratch : InOk m0 m0.regs.X2.toBitVec formBufBytes N :=
      (h.outputOk (m0.regs.X2.toBitVec, formBufBytes) (by simp [written])).1
    have ha := (List.pairwise_cons.mp (List.pairwise_cons.mp h.outputApart).2).1
      (m0.regs.X2.toBitVec, formBufBytes) (by simp)
    have hmore : FormsAt m'.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm j).1 := by
      refine FormsAt.of_same hf (Same.of_sameOutside hc fun i hi ho ↦ ?_)
      rcases ho with ho | ho
      · exact not_inRange_of_apart ha hforms.1.2 hscratch.1.2 hi ho
      · exact not_inRange_of_apart hforms.2 hforms.1.2 (Bus.stack_noWrap h.stack) hi
          (Bus.inRange_callee h.stack.2.1 hb.fr.sp le_bf ho)
    have hsame := same_block (F_le h) hs hwf (o := 637) (n := 24) (by decide) (by decide)
    have hcall := same_call hb.fr.sp (le_bf.trans (N_le h)) (outs_frame h)
      (lo := 0) (n' := 0) (NativeRustcVm.SameOutside.mono hc fun _ hq ↦
        hq.elim (fun hq ↦ .inr (.inr (.inr hq))) .inl)
      (o := 637) (n := 24) (by decide) (by decide) (.inr (by decide))
    exact cont m' ⟨hs'.fr, Holds.cons hs'.hd htag⟩ hg
      (EWAt.of_same hsel (hsame.trans hcall) le_rfl) hmore

/-- `b26` really tests bit zero of the scratch call's success word. -/
theorem tableFormTag (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {j : Nat} {m : MachineData} (hst : St m0 (TV SL m0 L rows bl Fm j) tableTag m)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (TV SL m0 L rows bl Fm j) tableBlockKept m' → m'.dmem = m.dmem →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b27Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b26Offset)⟩ := by
  let env := Env.ofMachine m [(base m0 F, F)]
  have hwf := wf0 h hst.fr.kept
  have hh := hst.lift (by decide) 0 []
  have hc := tagOneFalls (env := env) (Holds.evc hh (i := 49) (by decide))
  refine St.run (A := 0) (rs := []) (sz := [368]) h.stack rfl
    (b26_in_code.trans hp.1 (by simp [b26])) run_b26 hst.fr hh hwf (matchF h hst.fr.sp)
    rfl (by decide) (D' := tableBlockKept) (E := []) (by decide) (by decide)
    (fun _ _ ↦ holds_nil _ _ _) ?_
  intro st hs pc hf
  change st.pc = (if (SBool.not (.bit .W32 (.reg .X0) 0)).eval env then _ else _) at pc
  rw [hc, ite_eq_right Bool.false_ne_true, Nat.add_assoc, b26_next] at pc
  have hm : st.data.dmem = m.dmem := hs.dmem_eq hwf rfl
  cases st with | mk data ptr =>
    dsimp at pc
    subst ptr
    exact cont data (by simpa only [List.append_nil] using hf) hm

/-- `b27`: the owner word is in the six-entry table range. -/
theorem tableOwnerCheck (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {j : Nat} (hj : j < bl.length) {m : MachineData}
    (hst : St m0 (TV SL m0 L rows bl Fm j) tableBlockKept m)
    (hg : FormBufAt m.dmem m0.regs.X2.toBitVec (gf m0 (BA L rows bl) j))
    (hsel : NativeRustcVm.EWAt m.dmem (frameWord m0 637) (tsl SL m0 j))
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm j).1)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (TV SL m0 L rows bl Fm j) tableOwner m' →
      FormBufAt m'.dmem m0.regs.X2.toBitVec (gf m0 (BA L rows bl) j) →
      NativeRustcVm.EWAt m'.dmem (frameWord m0 637) (tsl SL m0 j) →
      FormsAt m'.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm j).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b28Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b27Offset)⟩ := by
  let rs := [(blockAddress m0 j, 16)]
  let env := Env.ofMachine m ((base m0 F, F + 0) :: rs)
  let o := (blk (BA L rows bl) j).owner
  have hol := blockOwner h hj
  have hwf := wf1 h hst.fr.kept (blockRegion h hj)
  have hm : Match env sB m := matchR h hst.fr.sp (blockCursor hst (r := .X23) (by decide))
  have hh := hst.lift (by decide) 0 rs
  have he : (Sym.load 1 0 8).eval env = o.toUInt64.toBitVec := by
    rw [blockWord h hj hst.fr (by decide), Nat.add_zero, (bl_words h hj).1]
    dsimp only [o]
    rw [blk_eq hj]
    rfl
  have hn : o.toUInt64.toNat = o :=
    UInt64.toNat_ofNat_of_lt' (by change o < 2 ^ 64; omega)
  have hc1 : (Sym.reg .X21).eval env = (sta SL m0 (BA L rows bl) Fm j).2.c1.toBitVec :=
    Holds.evc hh (i := 31) (by decide)
  let E : List (Sym × Nat) := [(.reg .X21, 43), (.reg .X23, 35), (.load 0 128 8, 31)]
  let D := tableOwner.filter (fun p ↦ !(E.contains p))
  refine St.run (A := 0) (rs := rs) (sz := [368, 16]) h.stack rfl
    (b27_in_code.trans hp.1 (by simp [b27])) run_b27 hst.fr hh hwf hm rfl (by decide)
    (D' := D) (E := E) (by decide) (by decide) ?_ ?_
  · intro st hs
    refine Holds.append (D := [(.reg .X21, 43)]) (D' := [(.reg .X23, 35), (.load 0 128 8, 31)]) ?_
      (Holds.append (D := [(.reg .X23, 35)]) (D' := [(.load 0 128 8, 31)]) ?_ ?_)
    · apply holds_reg hs rfl
      rw [he, UInt64.ofBitVec_toBitVec]
      rfl
    · apply holds_reg hs rfl
      change UInt64.ofBitVec (blockAddress m0 j + BitVec.ofNat 64 8) = _
      rw [← blockCursor hst (r := .X23) (by decide), Holds.regv hst.hd (i := 35) (by decide),
        UInt64.ofBitVec_toBitVec]
    · refine holds_one ?_
      rw [tval_write hs rfl rfl (by decide) (v := .reg .X21) (by intro i hi; interval_cases i <;> rfl),
        hc1, UInt64.ofBitVec_toBitVec]
      rfl
  · intro st hs pc hf
    let c := SBool.and (.not (.cmp .ult .W64 (.load 1 0 8) (.lit 5)))
      (.not (.cmp .eq .W64 (.load 1 0 8) (.lit 5)))
    have hc : c.eval env = false := by
      change (!(SBool.cmp .ult .W64 (.load 1 0 8) (.lit 5)).eval env &&
        !(SBool.cmp .eq .W64 (.load 1 0 8) (.lit 5)).eval env) = false
      rw [cmp_ult_lit env he (by decide), cmp_eq_lit env he (by decide), hn]
      by_cases ho : o < 5
      · simp [ho]
      · have : o = 5 := by omega
        simp [this]
    change st.pc = (if c.eval env then _ else _) at pc
    rw [hc, ite_eq_right Bool.false_ne_true, Nat.add_assoc, b27_next] at pc
    have hg' : FormBufAt st.data.dmem m0.regs.X2.toBitVec (gf m0 (BA L rows bl) j) := by
      have ho : InOk m0 m0.regs.X2.toBitVec formBufBytes N :=
        (h.outputOk (m0.regs.X2.toBitVec, formBufBytes) (by simp [written])).1
      exact NativeRustcVm.Tables.FormBufAt.of_same hg (Same.of_sameOutside
        (frameworkWrites h.stack hs hwf (by decide)) fun _ hi ↦
          not_inRange_of_apart ho.2 ho.1.2 (Bus.stack_noWrap h.stack) hi)
    have hsel' := EWAt.of_same hsel
      (same_block (F_le h) hs hwf (o := 637) (n := 24) (by decide) (by decide)) le_rfl
    have hG' := forms_wrOk h (.inl rfl) hs hwf (by decide) hG
    cases st with | mk data ptr =>
      dsimp at pc
      subst ptr
      exact cont data ⟨hf.fr, Holds.sub hf.hd (by decide)⟩ hg' hsel' hG'

end
end NativeRustcVmArm.Bus.AccumulateSide
