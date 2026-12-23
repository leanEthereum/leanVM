module

public import NativeRustcVmX64.Bus.AccumulateSide.TurnD
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Evaluate.Names

/-! Multiply the selector and padding weight, then evaluate the scratch form. -/
namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.AccumulateSide
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

public section

variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

/-- The two multiplies use three pointers to cubic elements in the frame. -/
theorem table_mul_call (h : Pre L rows bl Fm SL m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {env : Env} {st : MachineState} {next : Int64} (hpc : PcOk env (.call NativeRustcVmX64.Vm.EWMul.entryLabel) next st)
    {V D} (hs : St m0 (outs m0) V D 0 st.data) {o a b : Nat}
    (ho : o+8+24 ≤ 240) (ha : a+8+24 ≤ F) (hb : b+8+24 ≤ F)
    (hD : D.all (fun p ↦ callOk (o+8) 24 p.1) = true)
    (edi : reg st.data .rdi = localAt m0 o) (esi : reg st.data .rsi = localAt m0 a)
    (edx : reg st.data .rdx = localAt m0 b) {x y : EW}
    (hx : NativeRustcVm.EWAt st.data.dmem (localAt m0 a) x)
    (hy : NativeRustcVm.EWAt st.data.dmem (localAt m0 b) y) {R : MachineState → Prop}
    (cont : ∀ d, St m0 (outs m0) V D 8 d → NativeRustcVm.EWAt d.dmem (localAt m0 o) (x*y) →
      NativeRustcVm.SameOutside st.data.dmem d.dmem (fun q ↦
        NativeRustcVm.InRange (stackBelow st.data ewMulStack) ewMulStack q ∨
        NativeRustcVm.InRange (localAt m0 o) 24 q ∨ False) →
      Eventually (step1 Host.exe) R ⟨d,next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hpre : EWMulPre st.data := by
    refine ⟨hs.stackOk h le_mul, ?_, ?_, ?_⟩
    · rw [edi]; exact local_arg h hs le_mul (o := o) (by have hF : F = 288 := rfl; omega)
    · rw [esi]; exact local_arg h hs le_mul ha
    · rw [edx]; exact local_arg h hs le_mul hb
  refine table_call_local h hs le_mul ho hD hmul hpc hpre (fun _ q ↦ ⟨edi ▸ q.2.1,q.2.2⟩)
    fun d hd hq hsame ↦ ?_
  have he := hq.1
  change NativeRustcVm.EWAt d.dmem (reg st.data .rdi)
    ((NativeRustcVm.ewOf st.data.dmem (reg st.data .rsi)).mul
      (NativeRustcVm.ewOf st.data.dmem (reg st.data .rdx))) at he
  rw [edi,esi,edx,NativeRustcVm.ewOf_of_ewAt hx,NativeRustcVm.ewOf_of_ewAt hy] at he
  exact cont d hd he hsame

/-- **`b20` and `b21`**: compute `selector * paddingWeight` and the form's padding evaluation. -/
theorem turnE (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hev : ∀ f, Spec (Labels.label NativeRustcVmX64.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f))
    {j : Nat} (hj : j < bl.length) {m : MachineData}
    (hs : St m0 (outs m0) (TV h j) DPadded 8 m)
    (hx : NativeRustcVm.EWAt m.dmem (localAt m0 208) (tsel SL (ptA m0) j))
    (hy : NativeRustcVm.EWAt m.dmem (localAt m0 24) (pwA L rows bl m0 j))
    (hfb : FB m0 m.dmem (fmA L rows bl m0 j))
    (hG : FormsAt m.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 (j+1)).1) {R : MachineState → Prop}
    (cont : ∀ m', St m0 (outs m0) (TV h j) DAddedProduct 8 m' →
      NativeRustcVm.EWAt m'.dmem (localAt m0 160) (tsel SL (ptA m0) j * pwA L rows bl m0 j) →
      NativeRustcVm.EWAt m'.dmem (localAt m0 24) (evA L rows bl m0 j) →
      FormsAt m'.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 (j+1)).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k+b22Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b20Offset)⟩ := by
  let ret := (Host.addrOf (k+b20Offset+b20.length)).toBitVec
  let e := envRo m0 m [] ret
  have hwf : e.WFRo := wfRo h hs.fr.kept (by simp)
  refine St.run h (rest := []) (sz := [296]) (ret := ret) (vs := fun _ ↦ 0) (o' := 0) rfl
    (infix_of (F := code) (k := k) b20_in_code (by simp [b20]) hp) run_b20 (fun _ _ ↦ rfl)
    hs.fr hs.same hs.hd (by native_decide) hwf hs.mt_frame (by native_decide) (by native_decide)
    (D' := DPadded) (by native_decide) (by native_decide) fun st hm hpc hs' _ ↦ ?_
  have edi : reg st.data .rdi = localAt m0 160 := hm.regs .rdi _ rfl
  have esi : reg st.data .rsi = localAt m0 208 := hm.regs .rsi _ rfl
  have edx : reg st.data .rdx = localAt m0 24 := hm.regs .rdx _ rfl
  have hx' : NativeRustcVm.EWAt st.data.dmem (localAt m0 208) (tsel SL (ptA m0) j) :=
    table_block_keep h hm hwf rfl (o := 216) (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (by rw [NativeRustcVm.length_ewBytes]; native_decide) hx
  have hy' : NativeRustcVm.EWAt st.data.dmem (localAt m0 24) (pwA L rows bl m0 j) :=
    table_block_keep h hm hwf rfl (o := 32) (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (by rw [NativeRustcVm.length_ewBytes]; native_decide) hy
  have hk := NativeRustcVm.SameOutside.mono (table_block_same h hm hwf rfl (by native_decide))
    (fun _ q ↦ Or.inl (b := False) q)
  refine table_mul_call h hmul hpc hs' (o := 160) (a := 208) (b := 24) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) edi esi edx hx' hy' fun d hd hprod hm' ↦ ?_
  have hsp : rspOf st.data = fb m0 := by rw [hs'.fr.sp,off_zero]
  have hk' := table_call_same h hsp le_mul (by native_decide) hm'
  have hG' := forms_kept h hk' (fun _ _ q ↦ q) (forms_kept h hk (fun _ _ q ↦ q) hG)
  have hfb' := scratch_kept h hk' (fun _ _ q ↦ q) (scratch_kept h hk (fun _ _ q ↦ q) hfb)
  let ret' := (Host.addrOf (k+b21Offset+b21.length)).toBitVec
  let e' := envRo m0 d [] ret'
  have hwf' : e'.WFRo := wfRo h hd.fr.kept (by simp)
  refine St.run h (rest := []) (sz := [296]) (ret := ret') (vs := fun _ ↦ 0) (o' := 0) rfl
    (infix_of (F := code) (k := k) (j := b21Offset) b21_in_code (by simp [b21]) hp) run_b21
    (fun _ _ ↦ rfl) hd.fr hd.same hd.hd (by native_decide) hwf' hd.mt_frame (by native_decide) (by native_decide)
    (D' := DPadded) (by native_decide) (by native_decide) fun st' ht hpc' hd' _ ↦ ?_
  let g := fmA L rows bl m0 j
  have hlen : g.size ≤ 247 := hfb'.len_le
  have e0 : reg st'.data .rdi = localAt m0 24 := ht.regs .rdi _ rfl
  have e1 : reg st'.data .rsi = off (reg m0 .rdx) 8 :=
    (ht.regs .rsi _ rfl).trans (hd.hd.reg (r := .r12) (i := 8) (by native_decide))
  have e2 : (reg st'.data .rdx).toNat = g.size := by
    change (st'.data.regs.get64 .rdx).toNat = _
    rw [ht.regs .rdx _ rfl]
    change (d.regs.get64 .r15).toNat = _
    rw [hd.hd.reg (i := 29) (by native_decide)]
    change (BitVec.ofNat 64 g.size).toNat = g.size
    exact table_u64 (by omega)
  have e3 : reg st'.data .rcx = (TV h j 33).toBitVec :=
    (ht.regs .rcx _ rfl).trans (table_load hd.hd (o := 16) (i := 33) (by native_decide))
  have e4 : reg st'.data .r8 = (TV h j 32).toBitVec :=
    (ht.regs .r8 _ rfl).trans (table_load hd.hd (o := 8) (i := 32) (by native_decide))
  have hpads := padding_slice (table_rodata h hd' le_ev) (table_owner h hj).2 e3 (congrArg BitVec.toNat e4)
  have hterms := table_terms_ok h hd' le_ev hlen
  have hk'' := NativeRustcVm.SameOutside.mono (table_block_same h ht hwf' rfl (by native_decide))
    (fun _ q ↦ Or.inl (b := False) q)
  have hfb'' := scratch_kept h hk'' (fun _ _ q ↦ q) hfb'
  have hprod' : NativeRustcVm.EWAt st'.data.dmem (localAt m0 160) (tsel SL (ptA m0) j * pwA L rows bl m0 j) :=
    table_block_keep h ht hwf' rfl (o := 168) (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (by rw [NativeRustcVm.length_ewBytes]; native_decide) hprod
  have hpre : EvaluatePre g st'.data := by
    refine ⟨hd'.stackOk h le_ev,e2,?_,?_,?_,hpads.1,?_⟩
    · rw [e1]; exact hfb''.terms
    · rw [e1,e2]; exact hterms.1
    · rw [e1,e2]; exact hterms.2
    · rw [e0]; exact local_arg h hd' le_ev (o := 24) (by native_decide)
  have hc : St m0 (outs m0) (TV h j) DAddedProduct 0 st'.data := hd'.sub (by native_decide)
  refine table_call_local h hc le_ev (o := 24) (by native_decide) (by native_decide) (hev g) hpc' hpre
    (fun d q ↦ ⟨e0 ▸ q.2.1,q.2.2⟩) fun m' hs' hq hchg ↦ ?_
  have hsp' : rspOf st'.data = fb m0 := by rw [hc.fr.sp,off_zero]
  have hp' : NativeRustcVm.EWAt m'.dmem (localAt m0 160) (tsel SL (ptA m0) j * pwA L rows bl m0 j) :=
    keep_local h hsp' le_ev (by native_decide) (o := 168) (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (Or.inr (by native_decide)) (fun _ q ↦ q.elim) hchg hprod'
  have hev' := hq.1
  rw [e0,hpads.2] at hev'
  exact cont m' hs' hp' hev'
    (forms_kept h (table_call_same h hsp' le_ev (by native_decide) hchg) (fun _ _ q ↦ q)
      (forms_kept h hk'' (fun _ _ q ↦ q) hG'))

end
end NativeRustcVmX64.Bus.AccumulateSide
