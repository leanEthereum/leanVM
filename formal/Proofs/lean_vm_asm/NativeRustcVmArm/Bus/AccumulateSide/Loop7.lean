module

public import NativeRustcVmArm.Bus.AccumulateSide.Loop6

/-! Add one to the padding evaluation and multiply the two cubic operands. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout

public section

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW} {k : Nat}

omit [Host] in
theorem tableLocalWord [Labels] {m : MachineData} {o : Nat} {w : UInt64}
    (hw : NativeRustcVm.WordAt m.dmem (frameWord m0 o) w) :
    (Sym.load 0 o 8).eval (Env.ofMachine m [(base m0 F, F)]) = w.toBitVec := by
  rw [load_rk (m := m) (b := base m0 F) (n := F) rfl, NativeRustcVm.wordOf_of_wordAt hw]

/-- `b32`: pack the three limbs of `evaluate(f, padding) + 1` into the input slot. -/
theorem tableTerm (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {j : Nat} {m : MachineData} (hst : St m0 (TV SL m0 L rows bl Fm j) tablePadKept m)
    (hsp : NativeRustcVm.EWAt m.dmem (frameWord m0 176) (sp1 SL m0 (BA L rows bl) j))
    (hev : NativeRustcVm.EWAt m.dmem (frameWord m0 224) (ev m0 (BA L rows bl) j))
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm (j + 1)).1)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (TV SL m0 L rows bl Fm j) tablePadKept m' →
      NativeRustcVm.EWAt m'.dmem (frameWord m0 224) (pterm SL m0 (BA L rows bl) j) →
      FormsAt m'.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm (j + 1)).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b33Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b32Offset)⟩ := by
  have hwf := wf0 h hst.fr.kept
  have hh := hst.lift (by native_decide) 0 []
  refine St.run (A := 0) (rs := []) (sz := [368]) h.stack rfl
    (b32_in_code.trans hp.1 (by simp [b32])) run_b32 hst.fr hh hwf (matchF h hst.fr.sp)
    rfl (by native_decide) (D' := tablePadKept) (E := []) (by native_decide) (by native_decide)
    (fun _ _ ↦ holds_nil _ _ _) ?_
  intro st hs pc hf
  have hs' : St m0 (TV SL m0 L rows bl Fm j) tablePadKept st.data := by
    simpa only [List.append_nil] using hf
  let e := ev m0 (BA L rows bl) j
  have h0 := tableLocalWord hev.limb0
  have h1 : (Sym.load 0 232 8).eval (Env.ofMachine m [(base m0 F, F)]) = e.c1.toBitVec :=
    tableLocalWord (by simpa only [frameWord, NativeRustcVm.addr_add_add] using hev.limb1)
  have h2 : (Sym.load 0 240 8).eval (Env.ofMachine m [(base m0 F, F)]) = e.c2.toBitVec :=
    tableLocalWord (by simpa only [frameWord, NativeRustcVm.addr_add_add] using hev.limb2)
  have hE : NativeRustcVm.EWAt st.data.dmem (frameWord m0 200) (e + 1) := by
    apply NativeRustcVm.ewAt_iff.mpr
    refine ⟨?_, ?_, ?_⟩
    · have hwrite := Bus.wordAt_write hs (r := 0) (o := 200) rfl (by native_decide)
        (by intro i hi; interval_cases i <;> rfl)
      rw [ofBitVec_eor, h0, UInt64.ofBitVec_toBitVec, show UInt64.ofBitVec ((Sym.lit 1).eval _) = 1 from rfl] at hwrite
      exact hwrite
    · have hwrite := Bus.wordAt_write hs (r := 0) (o := 208) rfl (by native_decide)
        (by intro i hi; interval_cases i <;> rfl)
      rw [h1, UInt64.ofBitVec_toBitVec] at hwrite
      rw [frameWord, NativeRustcVm.addr_add_add]
      simpa only [add_c1, c1_one, UInt64.xor_zero] using hwrite
    · have hwrite := Bus.wordAt_write hs (r := 0) (o := 216) rfl (by native_decide)
        (by intro i hi; interval_cases i <;> rfl)
      rw [h2, UInt64.ofBitVec_toBitVec] at hwrite
      rw [frameWord, NativeRustcVm.addr_add_add]
      simpa only [add_c2, c2_one, UInt64.xor_zero] using hwrite
  have hsp' := EWAt.of_same hsp (same_block (F_le h) hs hwf (o := 176) (n := 24) (by native_decide) (by native_decide)) le_rfl
  rw [show k + b32Offset + b32.length = k + b33Offset by rw [Nat.add_assoc, b32_next]] at pc
  refine St.mulLocalFrame h hmul hs' (o := 224) (a := 176) (b := 200) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) pc (hs.regs .X0 _ rfl) (hs.regs .X1 _ rfl) (hs.regs .X2 _ rfl) hsp' hE fun m' hs'' hv hc ↦ ?_
  exact cont m' hs'' hv (tableFormsOnStack h (sameLocalCall h.stack hs'.fr.sp le_mul (by native_decide) hc)
    (forms_wrOk h (.inl rfl) hs hwf (by native_decide) hG))

end
end NativeRustcVmArm.Bus.AccumulateSide
