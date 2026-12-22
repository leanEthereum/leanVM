module

public import NativeRustcVmArm.Bus.AccumulateSide.Loop1

/-! Read the current placement and evaluate its cubic selector into the local slot. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout

public section

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW} {k : Nat}

omit [Host] in
theorem tableFormsOnStack [Labels] (h : Pre L rows bl Fm SL m0) {d d' : DataMem}
    (hs : SameOutside d d' (InRange (stackBelow m0 N) N))
    {G : Array (Array FormW)} (hG : FormsAt d m0.regs.X1.toBitVec G) :
    FormsAt d' m0.regs.X1.toBitVec G := by
  have ho : InOk m0 m0.regs.X1.toBitVec formsBytes N :=
    (h.outputOk (m0.regs.X1.toBitVec, formsBytes) (by simp [written])).1
  exact FormsAt.of_same hG (Same.of_sameOutside hs fun _ hj ↦
    not_inRange_of_apart ho.2 ho.1.2 (Bus.stack_noWrap h.stack) hj)

/-- `b23`: evaluate the selector above the current table placement. -/
theorem tableSelector (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hee : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    {j : Nat} (hj : j < bl.length) {m : MachineData}
    (hst : St m0 (TV SL m0 L rows bl Fm j) tableHead m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm j).1)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (TV SL m0 L rows bl Fm j) tableEqKept m' →
      NativeRustcVm.EWAt m'.dmem (frameWord m0 248) (tsl SL m0 j) →
      FormsAt m'.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm j).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b24Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b23Offset)⟩ := by
  let a := m0.regs.X7.toBitVec
  let p := a + BitVec.ofNat 64 (72 + 16 * j)
  let rs := [(p, 16)]
  let env := Env.ofMachine m ((base m0 F, F + 0) :: rs)
  have hok := (h.inputOk (a, busLayoutBytes) (by simp [a, inputs])).1
  have hmax := tableCountBound h
  have hwf : env.WF := wf1 h hst.fr.kept (ROk.sub hok (by change 72 + 16 * j + 16 ≤ 968; omega) (by native_decide))
  have hptr : (m.regs.getXReg .X25).toBitVec = p + BitVec.ofNat 64 8 := by
    rw [Holds.regv hst.hd (i := 34) (by native_decide)]
    change a + BitVec.ofNat 64 (80 + 16 * j) = p + BitVec.ofNat 64 8
    dsimp only [p]
    rw [NativeRustcVm.addr_add_add, show 72 + 16 * j + 8 = 80 + 16 * j by omega]
  have hm : Match env sP m := matchR h hst.fr.sp hptr
  have hh := hst.lift (by native_decide) 0 rs
  have hj' : j < SL.tables.size := h.sl_size ▸ hj
  obtain ⟨hs, hi, hsw, hiw⟩ := tb_p h hj'
  have hread (i : Nat) (hb : i + 8 ≤ 16) :
      (Sym.load 1 i 8).eval env =
        (NativeRustcVm.wordOf m0.dmem (a + BitVec.ofNat 64 (72 + 16 * j + i))).toBitVec := by
    rw [load_rk (m := m) (b := p) (n := 16) rfl]
    dsimp only [p]
    rw [NativeRustcVm.addr_add_add,
      word_in h hst.fr (n := busLayoutBytes) (by simp [a, inputs]) (by change _ ≤ 968; omega)]
  have hc : ((Sym.load 1 0 8).eval env).toNat = SL.tables[j].variableCount := by
    rw [hread 0 (by native_decide), Nat.add_zero, hsw, UInt64.toNat_toBitVec, Nat.toUInt64,
      UInt64.toNat_ofNat_of_lt' hs]
  have hidx : ((Sym.load 1 8 8).eval env).toNat = SL.tables[j].index := by
    rw [hread 8 (by native_decide), show 72 + 16 * j + 8 = 80 + 16 * j by omega, hiw,
      UInt64.toNat_toBitVec, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hi]
  have hn : ((Sym.reg .X28).eval env).toNat = (stackArg m0 48).toNat := by
    rw [Holds.evc hh (i := 14) (by native_decide), UInt64.toNat_toBitVec]; rfl
  have ha : (Sym.reg .X27).eval env = (stackArg m0 40).toBitVec := Holds.evc hh (i := 13) (by native_decide)
  let D := tableEqKept.filter (fun p ↦ p.1 != .reg .X25)
  refine St.run (A := 0) (rs := rs) (sz := [368, 16]) h.stack rfl
    (b23_in_code.trans hp.1 (by simp [b23])) run_b23 hst.fr hh hwf hm rfl (by native_decide)
    (D' := D) (E := [(.reg .X25, 34)]) (by native_decide) (by native_decide) (fun st hm' ↦ ?_) ?_
  · apply holds_reg hm' rfl
    change UInt64.ofBitVec (p + BitVec.ofNat 64 8) = _
    rw [← hptr, Holds.regv hst.hd (i := 34) (by native_decide), UInt64.ofBitVec_toBitVec]
  · intro st hm' pc hs'
    have hkeep : St m0 (TV SL m0 L rows bl Fm j) tableEqKept st.data :=
      ⟨hs'.fr, Holds.sub hs'.hd (by native_decide)⟩
    have h0 : st.data.regs.X0.toBitVec = frameWord m0 248 := hm'.regs .X0 _ rfl
    have h1 : st.data.regs.X1.toNat = (stackArg m0 48).toNat - SL.tables[j].variableCount := by
      change (st.data.regs.getXReg .X1).toBitVec.toNat = _
      rw [hm'.regs .X1 _ rfl, ev_satSub, hn, hc]
    have h2 : st.data.regs.X2.toNat = SL.tables[j].index >>> SL.tables[j].variableCount := by
      change (st.data.regs.getXReg .X2).toBitVec.toNat = _
      rw [hm'.regs .X2 _ rfl, ev_shr, hc, hidx]
    have h3 : st.data.regs.X3.toBitVec = if (stackArg m0 48).toNat < SL.tables[j].variableCount
        then 8#64 else (stackArg m0 40).toBitVec + BitVec.ofNat 64 (24 * SL.tables[j].variableCount) := by
      rw [show st.data.regs.X3 = st.data.regs.getXReg .X3 from rfl, hm'.regs .X3 _ rfl]
      have e13 : (Sym.reg .X13).eval env = 8#64 := Holds.evc hh (i := 37) (by native_decide)
      have e26 : (Sym.reg .X26).eval env = 24#64 := Holds.evc hh (i := 36) (by native_decide)
      have he : (Sym.ite (.cmp .ult .W64 (.reg .X28) (.load 1 0 8)) (.reg .X13)
          (.bin .add .W64 (.bin .mul .W64 (.load 1 0 8) (.reg .X26)) (.reg .X27))).eval env =
          (Sym.ite (.cmp .ult .W64 (.reg .X28) (.load 1 0 8)) (.reg .X13)
          (.bin .add .W64 (.bin .mul .W64 (.load 1 0 8) (.lit 24)) (.reg .X27))).eval env := by
        simp [Sym.eval, show env.regs .X26 = 24#64 from e26]
      rw [he, ev_above _ _ _ _ _ e13, hc, hn, ha]
    have h4 : st.data.regs.X4.toNat = (stackArg m0 48).toNat - SL.tables[j].variableCount := by
      change (st.data.regs.getXReg .X4).toBitVec.toNat = _
      rw [hm'.regs .X4 _ rfl, ev_satSub, hn, hc]
    rw [show k + b23Offset + b23.length = k + b24Offset by rw [Nat.add_assoc, b23_next]] at pc
    refine St.eqLocalFrame h hee hkeep (by native_decide) SL.tables[j] (by native_decide) pc
      h0 h1 h2 h3 h4 fun m' hs' hv hchg ↦ ?_
    have hG' := tableFormsOnStack h (sameLocalCall h.stack hkeep.fr.sp le_ee (by native_decide) hchg)
      (forms_wrOk h (.inl rfl) hm' hwf (by native_decide) hG)
    exact cont m' hs' (by simpa [tsl, tsel, Array.getD_eq_getD_getElem?, hj'] using hv) hG'

end
end NativeRustcVmArm.Bus.AccumulateSide
