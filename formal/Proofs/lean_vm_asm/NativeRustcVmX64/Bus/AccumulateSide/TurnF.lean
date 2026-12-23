module

public import NativeRustcVmX64.Bus.AccumulateSide.TurnE

/-! Lift the evaluation by one and compute the cubic padding contribution. -/
namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.AccumulateSide
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

public section

abbrev tableIncr : Sym := .bin .xor .W64 (Lw 24) (.lit 1)

variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

/-- **`b22`**: copy the evaluation with its constant limb toggled, then multiply. -/
theorem turnF (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {j : Nat} {m : MachineData} (hs : St m0 (outs m0) (TV h j) DAddedProduct 8 m)
    (hx : NativeRustcVm.EWAt m.dmem (localAt m0 160) (tsel SL (ptA m0) j * pwA L rows bl m0 j))
    (hy : NativeRustcVm.EWAt m.dmem (localAt m0 24) (evA L rows bl m0 j))
    (hG : FormsAt m.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 (j+1)).1) {R : MachineState → Prop}
    (cont : ∀ m', St m0 (outs m0) (TV h j) DAddedProduct 8 m' →
      NativeRustcVm.EWAt m'.dmem (localAt m0 24)
        (tsel SL (ptA m0) j * pwA L rows bl m0 j * (evA L rows bl m0 j + 1)) →
      FormsAt m'.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 (j+1)).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k+b23Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b22Offset)⟩ := by
  let ret := (Host.addrOf (k+b22Offset+b22.length)).toBitVec
  let e := envRo m0 m [] ret
  have hwf : e.WFRo := wfRo h hs.fr.kept (by simp)
  refine St.run h (rest := []) (sz := [296]) (ret := ret) (vs := fun _ ↦ 0) (o' := 0) rfl
    (infix_of (F := code) (k := k) b22_in_code (by simp [b22]) hp) run_b22 (fun _ _ ↦ rfl)
    hs.fr hs.same hs.hd (by native_decide) hwf hs.mt_frame (by native_decide) (by native_decide)
    (D' := DAddedProduct) (by native_decide) (by native_decide) fun st hm hpc hs' _ ↦ ?_
  let y := evA L rows bl m0 j
  have hw0 : e.load 0 32 8 = y.c0.toBitVec :=
    load_ofMachine (r := 0) (vs := fun _ ↦ 0) (ret := ret) rfl hy.limb0
  have hw1 : e.load 0 40 8 = y.c1.toBitVec :=
    load_ofMachine (r := 0) (vs := fun _ ↦ 0) (ret := ret) rfl (by simpa only [off_off] using hy.limb1)
  have hw2 : e.load 0 48 8 = y.c2.toBitVec :=
    load_ofMachine (r := 0) (vs := fun _ ↦ 0) (ret := ret) rfl (by simpa only [off_off] using hy.limb2)
  have ev0 : tableIncr.eval e = (y+1).c0.toBitVec := by
    change BinOp.apply .xor .W64 (e.load 0 32 8) 1#64 = _
    rw [table_xor64, hw0, ew_add_words]; rfl
  have ev1 : (Lw 32).eval e = (y+1).c1.toBitVec := by
    change e.load 0 40 8 = _
    rw [hw1, ew_add_words]; simp [show (1 : EW).c1 = 0 from rfl]
  have ev2 : (Lw 40).eval e = (y+1).c2.toBitVec := by
    change e.load 0 48 8 = _
    rw [hw2, ew_add_words]; simp [show (1 : EW).c2 = 0 from rfl]
  have bytes (i : Nat) (hi : i < 8) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  have w0 := wordAt_write hm (r := 0) (o := 192) rfl (by native_decide) (v := tableIncr) (by
    intro i hi
    rcases bytes i hi with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have w1 := wordAt_write hm (r := 0) (o := 200) rfl (by native_decide) (v := Lw 32) (by
    intro i hi
    rcases bytes i hi with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have w2 := wordAt_write hm (r := 0) (o := 208) rfl (by native_decide) (v := Lw 40) (by
    intro i hi
    rcases bytes i hi with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  rw [ev0, UInt64.ofBitVec_toBitVec] at w0
  rw [ev1, UInt64.ofBitVec_toBitVec] at w1
  rw [ev2, UInt64.ofBitVec_toBitVec] at w2
  have hy' : NativeRustcVm.EWAt st.data.dmem (localAt m0 184) (y+1) := by
    apply NativeRustcVm.ewAt_iff.mpr
    exact ⟨w0, by rwa [off_add], by rwa [off_add]⟩
  have hx' : NativeRustcVm.EWAt st.data.dmem (localAt m0 160) (tsel SL (ptA m0) j * pwA L rows bl m0 j) :=
    table_block_keep h hm hwf rfl (o := 168) (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (by rw [NativeRustcVm.length_ewBytes]; native_decide) hx
  have edi : reg st.data .rdi = localAt m0 24 := hm.regs .rdi _ rfl
  have esi : reg st.data .rsi = localAt m0 160 := hm.regs .rsi _ rfl
  have edx : reg st.data .rdx = localAt m0 184 := hm.regs .rdx _ rfl
  have hk := NativeRustcVm.SameOutside.mono (table_block_same h hm hwf rfl (by native_decide))
    (fun _ q ↦ Or.inl (b := False) q)
  refine table_mul_call h hmul hpc hs' (o := 24) (a := 160) (b := 184) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) edi esi edx hx' hy' fun d hd hprod hm' ↦ ?_
  have hsp : rspOf st.data = fb m0 := by rw [hs'.fr.sp,off_zero]
  exact cont d hd hprod
    (forms_kept h (table_call_same h hsp le_mul (by native_decide) hm') (fun _ _ q ↦ q)
      (forms_kept h hk (fun _ _ q ↦ q) hG))

end
end NativeRustcVmX64.Bus.AccumulateSide
