module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Iota2

/-! `b22` and `b29` multiply the selected bit-weight sum by the corresponding segment factor. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (off TStateAt)
open NativeRustcVm (EWAt EWsAt WordAt)

@[expose] public section

abbrev scaleOff (second : Bool) : Nat := if second then b29Offset else b22Offset
abbrev scaleNext (second : Bool) : Nat := if second then b30Offset else b23Offset
abbrev segIdx (second : Bool) : Nat := if second then 1 else 0
abbrev roundIdx (second : Bool) (m : MachineData) : Nat := (if second then 23 else 11) - stepN m
abbrev segTerm (second : Bool) (m : MachineData) (c : KeccakClaimW) : EW :=
  (segK m c).getD (segIdx second) 0 * bitsOf c.weights (rcW (roundIdx second m))

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}
  {k : Nat} {p : Array EW} {s1 : TState}

private abbrev scaleB (q : Bool) := if q then b29 else b22
private abbrev scState (q : Bool) := ((exec (scaleB q) bodyS).getD (bodyS, .fall)).1

/-- The selected segment factor always exists, and the 24-byte argument is at the corresponding slot. -/
theorem segAtA (hpre : VerifyLayerPre a s c m0) {o : Nat} {d : MachineData}
    (h : ALive m0 a c p s1 o d) (q : Bool) :
    EWAt d.dmem (localAddr m0 (456 + 24 * segIdx q)) ((segK m0 c).getD (segIdx q) 0) := by
  have hidx : segIdx q < (segK m0 c).size := by have := (segBounds hpre).1; cases q <;> simp [segIdx] <;> omega
  have hv := h.seg.getElem (i := segIdx q) (by simpa using hidx)
  change EWAt _ (off (off (stackBelow m0 frameBytes) 456) (24 * segIdx q)) _ at hv
  rw [NativeRustcVm.Transcript.off_off, Array.getElem_toList] at hv
  simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx] using hv

/-- Both ABI-identical cubic multiplies preserve the live spills. The first call saves the count;
its successor requires that exact spill, which the second call leaves unchanged. -/
theorem iotaScale (q : Bool) (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hpre : VerifyLayerPre a s c m0) {d : MachineData} (h : ALive m0 a c p s1 8 d)
    (hcount : if q then WordAt d.dmem (localAddr m0 120) (UInt64.ofBitVec (BitVec.ofNat 64 c.point.size))
      else reg d .r12 = BitVec.ofNat 64 c.point.size)
    (hsum : ewArg (reg d .rcx) (reg d .rsi) (reg d .rdi) = bitsOf c.weights (rcW (roundIdx q m0)))
    {R : MachineState → Prop}
    (cont : ∀ d', ALive m0 a c p s1 8 d' →
      WordAt d'.dmem (localAddr m0 120) (UInt64.ofBitVec (BitVec.ofNat 64 c.point.size)) →
      EWAt d'.dmem (localAddr m0 576) (segTerm q m0 c) →
      (∀ r ∈ outerRegs, reg d' r = reg d r) →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + scaleNext q)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + scaleOff q)⟩ := by
  let E := envB m0 d [] (fun _ ↦ 0) (Host.addrOf (k + scaleOff q + (scaleB q).length)).toBitVec
  let g := geo_of hpre
  have hW := wFront_outs g
  have hwf : E.WF := wf0 (pre_stack hpre) h.body
  have hm : Match E bodyS d := match_ofMachine ⟨rfl, trivial⟩ ⟨h.body.rsp, trivial⟩ trivial trivial trivial
  have hB : (scaleB q).IsInfixAt Host.prog (k + scaleOff q) := by
    cases q
    · exact blk hp b22_in_code (by native_decide)
    · exact blk hp b29_in_code (by native_decide)
  have he : exec (scaleB q) bodyS = some (scState q, .call NativeRustcVmX64.Vm.EWMul.entryLabel) := by
    cases q <;> native_decide
  refine Body.blk (o' := 0) g h.body hwf hB he (fun _ _ ↦ rfl) hm
    (by cases q <;> native_decide) (hex0 (by cases q <;> native_decide)) ?_
  intro st hm' hpc hb _
  have hd : reg st.data .rdi = localAddr m0 576 :=
    (hm'.regs .rdi (.ptr 0 576) (by cases q <;> rfl)).trans (eval_ptr0 576)
  have ha : reg st.data .rsi = localAddr m0 (456 + 24 * segIdx q) :=
    (hm'.regs .rsi (.ptr 0 (456 + 24 * segIdx q)) (by cases q <;> rfl)).trans (eval_ptr0 _)
  have ht : reg st.data .rdx = localAddr m0 1368 :=
    (hm'.regs .rdx (.ptr 0 1368) (by cases q <;> rfl)).trans (eval_ptr0 1368)
  have hK := h.keep hb (tape_blk hpre hwf hm' (by cases q <;> native_decide) (by cases q <;> native_decide) h.tape)
    (frSame_blk hwf hm' (by cases q <;> native_decide) (by native_decide) (by cases q <;> native_decide))
    (frSame_blk hwf hm' (by cases q <;> native_decide) (by native_decide) (by cases q <;> native_decide))
    (frSame_blk hwf hm' (by cases q <;> native_decide) (by native_decide) (by cases q <;> native_decide))
    (frSame_blk hwf hm' (by cases q <;> native_decide) (by native_decide) (by cases q <;> native_decide))
    (hm'.regs .r13 (.reg .r13) (by cases q <;> rfl)) (hm'.regs .rbp (.reg .rbp) (by cases q <;> rfl))
    (hm'.regs .r14 (.reg .r14) (by cases q <;> rfl)) (segBounds hpre).2
  have hA := segAtA hpre hK q
  have hT : EWAt st.data.dmem (localAddr m0 1368) (bitsOf c.weights (rcW (roundIdx q m0))) := by
    rw [← hsum, NativeRustcVm.ewAt_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact frameWordWrite hm' (o := 1368) (v := .reg .rcx) (by native_decide) (by cases q <;> native_decide)
    · change WordAt _ (off (off (stackBelow m0 frameBytes) 1368) 8) _
      rw [NativeRustcVm.Transcript.off_off]
      exact frameWordWrite hm' (o := 1376) (v := .reg .rsi) (by native_decide) (by cases q <;> native_decide)
    · change WordAt _ (off (off (stackBelow m0 frameBytes) 1368) 16) _
      rw [NativeRustcVm.Transcript.off_off]
      exact frameWordWrite hm' (o := 1384) (v := .reg .rdi) (by native_decide) (by cases q <;> native_decide)
  have hcnt : WordAt st.data.dmem (localAddr m0 120) (UInt64.ofBitVec (BitVec.ofNat 64 c.point.size)) := by
    cases q
    · have hcnt := frameWordWrite hm' (o := 120) (v := .reg .r12) (by native_decide) (by native_decide)
      change WordAt _ _ (UInt64.ofBitVec (reg d .r12)) at hcnt
      exact hcount ▸ hcnt
    · exact (frSame_blk hwf hm' (by native_decide) (o := 120) (n := 8) (by native_decide) (by native_decide)).word hcount (by native_decide)
  have hbudget : 3920 + ewMulStack ≤ verifyLayerStack := by native_decide
  have hpre' : EWMulPre st.data := by
    rw [EWMulPre, hd, ha, ht]
    exact ⟨(ctx hpre (F := 3920) (by native_decide)).stackOk (hb.at_ hpre hW (by native_decide)) hbudget,
      localEWArg hpre hW hb hbudget (by native_decide) (by native_decide),
      localEWArg hpre hW hb hbudget (by cases q <;> native_decide) (by cases q <;> native_decide),
      localEWArg hpre hW hb hbudget (by native_decide) (by native_decide)⟩
  refine call_then hpc hmul hpre' fun st' hpc' hsp' hpost ↦ ?_
  obtain ⟨hout, hso, hsv⟩ := hpost
  simp only [hd, ha, ht, NativeRustcVm.ewOf_of_ewAt hA, NativeRustcVm.ewOf_of_ewAt hT] at hout hso
  obtain ⟨hb', hfr', ht'⟩ := localCallX hpre hb hbudget (o := 576) (len := 24) (by native_decide) (by native_decide) hsv hsp'
    (NativeRustcVm.SameOutside.mono hso fun _ hq ↦ hq.symm)
  have hl := keepR_regs hm' (rs := outerRegs) (by cases q <;> native_decide) (fun _ ↦ rfl)
  have hs : ∀ r ∈ outerRegs, reg st'.data r = reg st.data r := by
    intro r hr
    exact hsv.1 r (List.all_eq_true.mp (show outerRegs.all calleeSaved = true by native_decide) r hr)
  have hkeep := hK.keep hb' (ht' _ hK.tape) (hfr' _ _ (by native_decide) (by native_decide) (.inl (by native_decide)))
    (hfr' _ _ (by native_decide) (by native_decide) (.inl (by native_decide))) (hfr' _ _ (by native_decide) (by native_decide) (.inl (by native_decide)))
    (hfr' _ _ (by native_decide) (by native_decide) (.inr (by native_decide))) (hs .r13 (by simp [outerRegs]))
    (hs .rbp (by simp [outerRegs])) (hs .r14 (by simp [outerRegs])) (segBounds hpre).2
  have hcnt' := (hfr' 120 8 (by native_decide) (by native_decide) (.inl (by native_decide))).word hcnt (by native_decide)
  have e : st'.pc = Host.addrOf (k + scaleNext q) := hpc'.trans (by cases q <;> rw [Nat.add_assoc] <;> rfl)
  obtain ⟨d', pc⟩ := st'
  dsimp only at e
  subst pc
  exact cont d' hkeep hcnt' hout (fun r hr ↦ (hs r hr).trans (hl r hr))

/-- Save the first segment product in nonvolatiles, scan the second constant, and scale it. -/
theorem secondIota (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hpre : VerifyLayerPre a s c m0) {d : MachineData} (h : ALive m0 a c p s1 8 d)
    (hcount : WordAt d.dmem (localAddr m0 120) (UInt64.ofBitVec (BitVec.ofNat 64 c.point.size)))
    (hfirst : EWAt d.dmem (localAddr m0 576) (segTerm false m0 c)) {R : MachineState → Prop}
    (cont : ∀ d', ALive m0 a c p s1 8 d' →
      WordAt d'.dmem (localAddr m0 120) (UInt64.ofBitVec (BitVec.ofNat 64 c.point.size)) →
      EWAt d'.dmem (localAddr m0 576) (segTerm true m0 c) →
      ewArg (reg d' .rbx) (reg d' .r12) (reg d' .r15) = segTerm false m0 c →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b30Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b23Offset)⟩ := by
  let E := envB m0 d [(rcAddr, 192)] (fun _ ↦ 0) 0
  let g := geo_of hpre
  have hS := pre_step hpre
  have hwf : E.WF := wfR hpre h.body (r := rcRegion) (by simp [readRegions])
  have hi : ((rcIdx 23 4).eval E).toNat = 8 * (23 - stepN m0) := by
    change (BinOp.apply .shl .W32 (BinOp.apply .sub .W32 23#64 (E.load 0 40 4)) 3#64).toNat = _
    rw [stepLoad4 hS h.step, ← show BitVec.ofNat 64 (stepN m0) = reg m0 .rdx by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
    exact (rcIndex _ hS).2
  have hm : Match E (fr 8 [192] [(rcL, 1)] [(rcIdx 23 4, 185)]) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.body.rsp, trivial⟩ ⟨rfl, trivial⟩
      ⟨by change ((rcIdx 23 4).eval E).toNat < 185; rw [hi]; omega, trivial⟩ trivial
  refine Body.blk (o' := 8) g h.body hwf (blk hp b23_in_code (by native_decide)) e23
    (fun _ e ↦ nomatch e) hm (by native_decide) (hex0 (by native_decide)) ?_
  intro st hm' hpc hb _
  have hx := hm'.dmem_eq hwf rfl
  have hL := h.keep hb (hx ▸ h.tape) (by rw [hx]; exact FrSame.refl _ _ _)
    (by rw [hx]; exact FrSame.refl _ _ _) (by rw [hx]; exact FrSame.refl _ _ _)
    (by rw [hx]; exact FrSame.refl _ _ _) (hm'.regs .r13 _ rfl)
    (hm'.regs .rbp _ rfl) (hm'.regs .r14 _ rfl) (segBounds hpre).2
  have hF : ewArg (reg st.data .rbx) (reg st.data .r12) (reg st.data .r15) = segTerm false m0 c := by
    obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp hfirst
    change WordAt _ (off (off (stackBelow m0 frameBytes) 576) 8) _ at h1
    change WordAt _ (off (off (stackBelow m0 frameBytes) 576) 16) _ at h2
    rw [NativeRustcVm.Transcript.off_off] at h1 h2
    rw [show reg st.data .rbx = _ from (hm'.regs .rbx (.load 0 576 8) rfl).trans (fload8 h0),
      show reg st.data .r12 = _ from (hm'.regs .r12 (.load 0 584 8) rfl).trans (fload8 h1),
      show reg st.data .r15 = _ from (hm'.regs .r15 (.load 0 592 8) rfl).trans (fload8 h2), ewArg_ew]
  have hr : reg st.data .rax = (rcW (23 - stepN m0)).toBitVec := by
    have e : reg st.data .rax = E.load 1 (0 + ((rcIdx 23 4).eval E).toNat) 8 := hm'.regs .rax _ rfl
    rw [e, hi, Nat.zero_add]
    exact rcLoadA hpre h.body (by omega)
  have hptr : reg st.data .rdx = off (oldWeights m0) 16 := by
    have e : reg st.data .rdx = E.load 0 48 8 + 16#64 := hm'.regs .rdx _ rfl
    rw [e, show E.load 0 48 8 = oldWeights m0 from fload8 h.args.oldWeights]
  have hz : ewArg (reg st.data .rcx) (reg st.data .rsi) (reg st.data .rdi) = xs (bitSel c.weights (rcW (23 - stepN m0))) 0 := by
    rw [show reg st.data .rcx = 0#64 from hm'.regs .rcx _ rfl, show reg st.data .rsi = 0#64 from hm'.regs .rsi _ rfl,
      show reg st.data .rdi = 0#64 from hm'.regs .rdi _ rfl]
    rfl
  have hCnt : WordAt st.data.dmem (localAddr m0 120) (UInt64.ofBitVec (BitVec.ofNat 64 c.point.size)) := hx ▸ hcount
  have e : st.pc = Host.addrOf (k + b27Offset) := hpc.trans (lbl hp b27_in_code rfl)
  obtain ⟨d', pc⟩ := st
  dsimp only at e
  subst pc
  refine iotaScan true hp hpre hL.body (i := 0) (by omega) (by native_decide) hr (hm'.regs .r8 _ rfl) hptr hz
    fun d'' hb' hm' hk hsum ↦ ?_
  have hL' := hL.keep hb' (hm' ▸ hL.tape) (by rw [hm']; exact FrSame.refl _ _ _)
    (by rw [hm']; exact FrSame.refl _ _ _) (by rw [hm']; exact FrSame.refl _ _ _)
    (by rw [hm']; exact FrSame.refl _ _ _) (hk .r13 (by simp [outerRegs]))
    (hk .rbp (by simp [outerRegs])) (hk .r14 (by simp [outerRegs])) (segBounds hpre).2
  refine iotaScale true hp hmul hpre hL' (hm' ▸ hCnt) hsum fun d₃ hl' hc hsecond hk' ↦ ?_
  refine cont d₃ hl' hc hsecond ?_
  rw [(hk' .rbx (by simp [outerRegs])).trans (hk .rbx (by simp [outerRegs])),
    (hk' .r12 (by simp [outerRegs])).trans (hk .r12 (by simp [outerRegs])),
    (hk' .r15 (by simp [outerRegs])).trans (hk .r15 (by simp [outerRegs]))]
  exact hF

/-- Execute the projection, segment kernel, and both ι sums without consuming a message.
At `b30` the two segment products are live in nonvolatiles and in the result slot. -/
theorem firstCheckPrefix (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hek : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hpre : VerifyLayerPre a s c m0) {d : MachineData} (h : ProductRead m0 a p s1 d)
    (hsize : p.size = LeanVM.Protocol.Verifier.productBits) {R : MachineState → Prop}
    (cont : ∀ d', ALive m0 a c p s1 8 d' →
      WordAt d'.dmem (localAddr m0 120) (UInt64.ofBitVec (BitVec.ofNat 64 c.point.size)) →
      EWAt d'.dmem (localAddr m0 576) (segTerm true m0 c) →
      ewArg (reg d' .rbx) (reg d' .r12) (reg d' .r15) = segTerm false m0 c →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b30Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b3Offset)⟩ :=
  proj hp hmul hpre h hsize fun _ hpEnd ↦ segmentStart hp hek hpre hpEnd fun _ hseg ↦
    firstIota hp hpre hseg fun _ hLive hLen hIota ↦ iotaScale false hp hmul hpre hLive hLen hIota
      fun _ hLive hCount hFirst _ ↦ secondIota hp hmul hpre hLive hCount hFirst cont

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
