module

public import NativeRustcVmArm.Bus.AccumulateSide.Kit
public import NativeRustcVmArm.Bus.AccumulateSide.LoopKit

/-! Read the checked table count and prepare the cubic table loop's registers and spills. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout

public section

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW} {k : Nat}

omit [Host] in
theorem tableCountBound [Labels] (h : Pre L rows bl Fm SL m0) : bl.length ≤ 56 := by
  have ht := h.sl.tables.1
  rw [h.sl_size] at ht
  exact ht

omit [Host] in
theorem tableCountWord [Labels] (h : Pre L rows bl Fm SL m0) : m0.regs.X5 = bl.length.toUInt64 := by
  rw [← h.count, Nat.toUInt64, UInt64.ofNat_toNat]

private theorem prepValues {i : Nat} (hi : i < 30) :
    frameworkValues SL m0 i = TV SL m0 L rows bl Fm 0 i := by
  by_cases hlo : i < 27
  · have h1 : ¬(127 ≤ i ∧ i ≤ 135) := by omega
    have h2 : ¬(27 ≤ i ∧ i ≤ 35) := by omega
    have h3 : ¬(40 ≤ i ∧ i ≤ 52 ∧ i ≠ 47) := by omega
    simp only [TV, tableValues, h1, h2, h3, ite_false, stableValues]
    split <;> first | omega | rfl
  · have : i = 27 ∨ i = 28 ∨ i = 29 := by omega
    rcases this with rfl | rfl | rfl <;> rfl

omit [Host] in
theorem tableAdd [Labels] (env : Env) (a b : Sym) :
    (Sym.bin .add .W64 a b).eval env = a.eval env + b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

omit [Host] in
theorem tableSub [Labels] (env : Env) (a b : Sym) :
    (Sym.bin .sub .W64 a b).eval env = a.eval env - b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- The nonempty, bounded table count agrees with the number of input blocks. -/
theorem tableCheck (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {m : MachineData} (hst : FrameworkReady SL m0 m) (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (TV SL m0 L rows bl Fm 0) tablePrep m' →
      FormsAt m'.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b22Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b21Offset)⟩ := by
  let rs := [(m0.regs.X7.toBitVec, busLayoutBytes)]
  let env := Env.ofMachine m ((base m0 F, F + 0) :: rs)
  have hok := (h.inputOk (m0.regs.X7.toBitVec, busLayoutBytes) (by simp [inputs])).1
  have hwf : env.WF := wf1 h hst.fr.kept (ROk.whole hok (by native_decide))
  have hx : (m.regs.getXReg .X20).toBitVec = m0.regs.X7.toBitVec + BitVec.ofNat 64 0 := by
    rw [Holds.regv hst.hd (i := 7) (by native_decide)]
    exact (BitVec.add_zero _).symm
  have hm : Match env sL m := matchR h hst.fr.sp (n := busLayoutBytes) hx
  have hh0 := hst.lift (by native_decide) 0 rs
  have hh := Holds.congrV hh0 (fun p hp ↦ prepValues (SL := SL) (m0 := m0) (L := L) (rows := rows)
    (bl := bl) (Fm := Fm) (show p.2 < 30 from
      List.all_eq_true.mp (show frameworkSlots.all (fun p ↦ decide (p.2 < 30)) = true by native_decide)
        p hp |> of_decide_eq_true))
  have hw : (Sym.load 1 64 8).eval env = bl.length.toUInt64.toBitVec := by
    rw [load_rk (m := m) (b := m0.regs.X7.toBitVec) (n := busLayoutBytes) rfl,
      word_in h hst.fr (n := busLayoutBytes) (by simp [inputs]) (by native_decide), tb_word h]
  have hf : (Sym.load 0 144 8).eval env = bl.length.toUInt64.toBitVec := by
    rw [Holds.evc hh0 (i := 5) (by native_decide), show frameworkValues SL m0 5 = m0.regs.X5 from rfl, tableCountWord h]
  have hn := tableCountBound h
  have hpos := h.blen
  have hdec : ((BitVec.ofNat 64 bl.length) - 1#64).toNat = bl.length - 1 := by
    rw [BitVec.toNat_sub_of_le (by show 1 ≤ bl.length % 18446744073709551616; omega)]
    change bl.length % 18446744073709551616 - 1 = bl.length - 1
    omega
  let kept := frameworkSlots.filter (fun p ↦ p.1 != .reg .X20)
  refine St.run (A := 0) (rs := rs) (sz := [368, 968]) h.stack rfl
    (b21_in_code.trans hp.1 (by simp [b21])) run_b21 hst.fr hh hwf hm rfl (by native_decide)
    (D' := (.load 0 160 8, 29) :: kept) (E := [(.reg .X12, 33), (.reg .X20, 7)])
    (by native_decide) (by native_decide) ?_ ?_
  · intro st hs
    refine Holds.append (D := [(.reg .X12, 33)]) (D' := [(.reg .X20, 7)]) ?_ ?_
    · apply holds_reg hs rfl
      change UInt64.ofBitVec (if CmpOp.apply .ult .W64 ((Sym.load 0 144 8).eval env)
        ((Sym.load 1 64 8).eval env) then (Sym.load 0 144 8).eval env else (Sym.load 1 64 8).eval env) = _
      rw [hf, hw, ite_self, UInt64.ofBitVec_toBitVec]
      change bl.length.toUInt64 = ((BA L rows bl).size - 0).toUInt64
      simp [BA]
    · apply holds_reg hs rfl
      change UInt64.ofBitVec (m0.regs.X7.toBitVec + 0#64) = m0.regs.X7
      rw [BitVec.add_zero, UInt64.ofBitVec_toBitVec]
  · intro st hs pc hst'
    let x := Sym.bin .sub .W64 (.load 1 64 8) (.lit 1)
    let w := UInt64.ofBitVec (BitVec.ofNat 64 bl.length - 1#64)
    have hx : x.eval env = w.toBitVec := by
      change (Sym.bin .sub .W64 (.load 1 64 8) (.lit 1)).eval env = _
      rw [tableSub, hw]
      rfl
    have hw' : w.toNat = bl.length - 1 := hdec
    let c := SBool.and (.not (.cmp .ult .W64 x (.lit 55))) (.not (.cmp .eq .W64 x (.lit 55)))
    have hc : c.eval env = false := by
      change (!(SBool.cmp .ult .W64 x (.lit 55)).eval env &&
        !(SBool.cmp .eq .W64 x (.lit 55)).eval env) = false
      rw [cmp_ult_lit env hx (by native_decide), cmp_eq_lit env hx (by native_decide), hw']
      by_cases hl : bl.length - 1 < 55
      · simp [hl]
      · have : bl.length - 1 = 55 := by omega
        simp [this]
    change st.pc = (if c.eval env then _ else _) at pc
    rw [hc, ite_eq_right Bool.false_ne_true] at pc
    rw [Nat.add_assoc, b21_next] at pc
    cases st with | mk data ptr =>
      dsimp at pc
      subst ptr
      exact cont data ⟨hst'.fr, Holds.sub hst'.hd (by native_decide)⟩
        (forms_wrOk h (.inl rfl) hs hwf (by native_decide) hG)

/-- Set the two cursors, initialize all three padding limbs, and spill retained slice operands. -/
theorem tablePrepare (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {m : MachineData} (hst : St m0 (TV SL m0 L rows bl Fm 0) tablePrep m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (cont : ∀ m', St m0 (TV SL m0 L rows bl Fm 0) tableHead m' →
      FormsAt m'.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b23Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b22Offset)⟩ := by
  let rs := [(base m0 F, F + argsBytes)]
  let env := Env.ofMachine m rs
  have hwf : env.WF := wfB h hst.fr.kept (.inr rfl) (fun _ hw ↦ nomatch hw) List.Pairwise.nil
  have hm : Match env sA m :=
    match_ofMachine (sregions := [(F + argsBytes, true)]) (regions := rs)
      ⟨rfl, fun _ ↦ Bus.base_aligned h.stack (by native_decide) rfl, trivial⟩ (sp_eval hst.fr.sp _ _)
      trivial trivial trivial trivial
  have hh := Holds.append (hst.lift (by native_decide) argsBytes [])
    (Holds.congrV (holds_args h hst.fr) (fun p hp ↦ by
      simp only [DArgs, List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl))
  let E : List (Sym × Nat) :=
    [(.reg .X11, 30), (.reg .X23, 31), (.reg .X22, 32), (.reg .X25, 34), (.reg .X21, 35),
      (.reg .X26, 36), (.reg .X13, 37), (.load 0 48 8, 21), (.load 0 56 8, 20),
      (.load 0 64 8, 47), (.load 0 72 8, 22)]
  let D := tableHead.filter (fun p ↦ !(E.contains p))
  refine St.run (A := argsBytes) (sz := [432]) h.stack rfl
    (b22_in_code.trans hp.1 (by simp [b22])) run_b22 hst.fr hh hwf hm rfl (by native_decide)
    (D' := D) (E := E) (by native_decide) (by native_decide) ?_ ?_
  · intro st hs p hp
    simp only [E, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only [Prod.fst, Prod.snd]
    all_goals first
      | rw [tval_reg_of hs rfl]; rfl
      | rw [tval_reg_of hs rfl, tableAdd]
        first
        | rw [Holds.evc hh (s := .reg .X20) (i := 7) (by native_decide)]; rfl
        | rw [Holds.evc hh (s := .reg .X4) (i := 4) (by native_decide)]; rfl
      | rw [tval_write hs rfl rfl (by native_decide) (by intro i hi; interval_cases i <;> rfl)]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        first
        | change UInt64.ofBitVec (((Sym.reg .X21).eval env) + _) = _
          rw [Holds.evc hh (s := .reg .X21) (i := 6) (by native_decide)]; rfl
        | change UInt64.ofBitVec (((Sym.reg .X24).eval env) + _) = _
          rw [Holds.evc hh (s := .reg .X24) (i := 2) (by native_decide)]; rfl
        | change UInt64.ofBitVec (((Sym.reg .X25).eval env) * _ + (Sym.load 0 136 8).eval env) = _
          rw [Holds.evc hh (s := .reg .X25) (i := 3) (by native_decide), Holds.evc hh (s := .load 0 136 8) (i := 1) (by native_decide)]
          rfl
  · intro st hs pc hst'
    change st.pc = Host.addrOf (k + b22Offset + b22.length) at pc
    rw [Nat.add_assoc, b22_next] at pc
    cases st with | mk data ptr =>
      dsimp at pc
      subst ptr
      exact cont data ⟨hst'.fr, Holds.sub hst'.hd (by native_decide)⟩
        (forms_wrOk h (.inr rfl) hs hwf (by native_decide) hG)

end
end NativeRustcVmArm.Bus.AccumulateSide
