module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.ProjOuter
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Challenge

/-! Each of the 47 mask scans is followed by a cubic multiplication and XOR into the projection. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (off TStateAt)
open NativeRustcVm (EWAt ewOf)
open LeanVM.Protocol.Verifier

@[expose] public section

/-- The state at the segment setup block `b14`. -/
structure PEnd (m0 : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW)
    (p : Array EW) (s1 : TState) (d : MachineData) : Prop where
  core : ProjData m0 a c p s1 8 d
  packReg : reg d .rcx = BitVec.ofNat 64 ((reg m0 .rsi).toNat - 4)
  accHi : ∃ w, NativeRustcVm.WordAt d.dmem (localAddr m0 64) w ∧
    ewArg (reg d .rbp) (reg d .r14) w.toBitVec = projectedOf c.mu p

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}
  {k : Nat} {p : Array EW} {s1 : TState} {j : Nat}

omit [Host] in
/-- A projected product read uses the 24-byte element stride. -/
theorem ProjData.prodAt {o : Nat} {d : MachineData} (h : ProjData m0 a c p s1 o d) (hj : j < productBits) :
    EWAt d.dmem (localAddr m0 (2744 + 24 * j)) (p.getD j 0) := by
  have hi : j < p.size := h.psize ▸ hj
  have e := h.prod.getElem (i := j) (by simpa using hi)
  change EWAt _ (off (off (stackBelow m0 frameBytes) 2744) (24 * j)) _ at e
  rw [NativeRustcVm.Transcript.off_off, Array.getElem_toList] at e
  simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] using e

/-- The call touches only its return slot and a caller-supplied result element. -/
theorem localCallX (hpre : VerifyLayerPre a s c m0) {mc d' : MachineData}
    (hb : Body m0 (wFront m0) 0 mc) {Sk o len : Nat} (hSk : frameBytes + Sk ≤ verifyLayerStack)
    (ho : 8 ≤ o) (ho' : o + len ≤ 3872) (hsv : Saved mc d') (hsp : rspOf d' = rspOf mc + 8#64)
    (hs : SameOutside mc.dmem d'.dmem (fun q ↦ InRange (stackBelow mc Sk) Sk q ∨ InRange (localAddr m0 o) len q)) :
    Body m0 (wFront m0) 8 d' ∧
    (∀ i n, 8 ≤ i → i + n ≤ 3928 → (i + n ≤ o ∨ o + len ≤ i) → FrSame m0 mc.dmem d'.dmem i n) ∧
    (∀ t, TStateAt mc.dmem (tA m0) a t → TStateAt d'.dmem (tA m0) a t) := by
  have g := geo_of hpre
  have hW := wFront_outs g
  have hSk' : 3920 - 0 + Sk ≤ 5240 := stack_eq ▸ hSk
  have cx := ctx hpre (F := 3920) (by native_decide)
  have ha := hb.at_ hpre hW (by native_decide)
  refine ⟨Body.call g hW hb (by native_decide) hsv hsp hSk' hs (fun q hq ↦ .inr (localSub g ho ho' hq)), ?_, ?_⟩
  · intro i n hi hin hap
    refine frSame_call g hb hSk' hs hi hin fun q hq hq' ↦ ?_
    have e₁ := g.fa (o := o) (by omega)
    have hfb := g.fbN; have hN := g.hN; have ht := g.top
    have hn : 0 < n := Nat.zero_lt_of_lt hq'
    have e₂ := g.fa (o := i) (by omega)
    rw [Sym.inRange_iff (by rw [e₁]; omega), e₁] at hq
    rw [Sym.inRange_iff (by rw [e₂]; omega), e₂] at hq'
    omega
  · intro t hT
    refine hT.frame hsv.2 (fun _ qh ↦ cx.stack_not_t ?_) hs
    rcases qh with hq | hq
    · exact (cx.inRange_callee ha hSk hq).1
    · have hof : o + len ≤ frameBytes := by change o + len ≤ 3920; omega
      refine (g.frame_chg (W := fun _ ↦ False) (inRange_of_off ?_ hof hq)).elim id False.elim
      show (stackBelow m0 frameBytes).toNat + frameBytes ≤ 2 ^ 64
      rw [g.fbN]
      have := g.top
      simp only [frameBytes]
      omega

omit [Host] in
/-- Framing the independent spills and the product leaves the projection input unchanged. -/
theorem ProjData.keep {o o' : Nat} {d d' : MachineData} (h : ProjData m0 a c p s1 o d)
    (hb : Body m0 (wFront m0) o' d') (ht : TStateAt d'.dmem (tA m0) a s1)
    (h0 : FrSame m0 d.dmem d'.dmem 40 24) (h1 : FrSame m0 d.dmem d'.dmem 96 120)
    (hp : FrSame m0 d.dmem d'.dmem 2744 1128) : ProjData m0 a c p s1 o' d' := by
  refine ⟨hb, ht, hp.ews h.prod (by rw [Array.length_toList, h.psize]; native_decide),
    (h0.sub (n' := 8) (by native_decide) (by native_decide)).word h.step (by native_decide),
    (h0.sub (n' := 8) (by native_decide) (by native_decide)).word h.pack (by native_decide),
    (h0.sub (n' := 8) (by native_decide) (by native_decide)).word h.nMu (by native_decide),
    (h1.sub (n' := 8) (by native_decide) (by native_decide)).word h.mu (by native_decide),
    (h1.sub (n' := 8) (by native_decide) (by native_decide)).word h.muThird (by native_decide),
    (h1.sub (n' := 8) (by native_decide) (by native_decide)).word h.tape (by native_decide),
    (h1.sub (n' := 8) (by native_decide) (by native_decide)).word h.scratch (by native_decide),
    (h1.sub (n' := 8) (by native_decide) (by native_decide)).word h.claim (by native_decide),
    (h1.sub (n' := 8) (by native_decide) (by native_decide)).word h.muHdr (by native_decide), h.psize⟩

/-- `b6` multiplies one product term; `b7` adds it to the cubic prefix sum. -/
theorem projStep (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hpre : VerifyLayerPre a s c m0) {d : MachineData} (h : Masked m0 a c p s1 j d)
    {R : MachineState → Prop}
    (done : ∀ d', PEnd m0 a c p s1 d' → Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b14Offset)⟩)
    (next : ∀ d', PHead m0 a c p s1 (j + 1) d' → Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b8Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b6Offset)⟩ := by
  let E := envB m0 d [] (fun _ ↦ 0) (Host.addrOf (k + b6Offset + b6.length)).toBitVec
  have hwf : E.WF := wf0 (pre_stack hpre) h.outer.core.body
  have hm : Match E bodyS d := match_ofMachine ⟨rfl, trivial⟩ ⟨h.outer.core.body.rsp, trivial⟩ trivial trivial trivial
  let g := geo_of hpre
  have hW := wFront_outs g
  have hj : j < 47 := h.outer.lt
  obtain ⟨w, hw, hacc⟩ := h.outer.accHi
  refine Body.blk (o' := 0) g h.outer.core.body hwf (blk hp b6_in_code (by native_decide)) e6
    (fun _ _ ↦ rfl) hm (by native_decide) (hex0 (by native_decide)) ?_
  intro st hm' hpc hb _
  have hd : reg st.data .rdi = localAddr m0 576 := (hm'.regs .rdi _ rfl).trans (eval_ptr0 576)
  have ha : reg st.data .rsi = localAddr m0 1368 := (hm'.regs .rsi _ rfl).trans (eval_ptr0 1368)
  have ht : reg st.data .rdx = localAddr m0 (2744 + 24 * j) := by
    have he : reg st.data .rdx = 2736#64 + (localAddr m0 8 + reg d .r15) := hm'.regs .rdx _ rfl
    rw [he, h.outer.offProduct]
    unfold localAddr off
    bv_omega
  have hA : EWAt st.data.dmem (localAddr m0 1368) (maskedOf c.mu j) := by
    rw [← h.sum]
    rw [NativeRustcVm.ewAt_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact frameWordWrite hm' (o := 1368) (v := .reg .rax) (by native_decide) (by native_decide)
    · change NativeRustcVm.WordAt _ (off (off (stackBelow m0 frameBytes) 1368) 8) _
      rw [NativeRustcVm.Transcript.off_off]
      exact frameWordWrite hm' (o := 1376) (v := .reg .rcx) (by native_decide) (by native_decide)
    · change NativeRustcVm.WordAt _ (off (off (stackBelow m0 frameBytes) 1368) 16) _
      rw [NativeRustcVm.Transcript.off_off]
      exact frameWordWrite hm' (o := 1384) (v := .reg .rsi) (by native_decide) (by native_decide)
  have hfr₀ := frSame_blk hwf hm' (by native_decide) (o := 40) (n := 176) (by native_decide) (by native_decide)
  have hC := h.outer.core.keep hb (tape_blk hpre hwf hm' (by native_decide) (by native_decide) h.outer.core.ts)
    (hfr₀.sub (by native_decide) (by native_decide)) (hfr₀.sub (by native_decide) (by native_decide))
    (frSame_blk hwf hm' (by native_decide) (by native_decide) (by native_decide))
  have hB := hC.prodAt h.outer.lt
  have hbudget : 3920 + ewMulStack ≤ verifyLayerStack := by native_decide
  have hpre' : EWMulPre st.data := by
    rw [EWMulPre, hd, ha, ht]
    exact ⟨(ctx hpre (F := 3920) (by native_decide)).stackOk (hb.at_ hpre hW (by native_decide)) hbudget,
      localEWArg hpre hW hb hbudget (by native_decide) (by native_decide),
      localEWArg hpre hW hb hbudget (by native_decide) (by native_decide),
      localEWArg hpre hW hb hbudget (by omega) (by omega)⟩
  refine call_then hpc hmul hpre' fun st' hpc' hsp' hpost ↦ ?_
  obtain ⟨hout, hso, hsv⟩ := hpost
  simp only [hd, ha, ht, NativeRustcVm.ewOf_of_ewAt hA, NativeRustcVm.ewOf_of_ewAt hB] at hout hso
  obtain ⟨hb', hfr', ht'⟩ := localCallX hpre hb hbudget (o := 576) (len := 24) (by native_decide) (by native_decide) hsv hsp'
    (NativeRustcVm.SameOutside.mono hso fun _ hq ↦ hq.symm)
  have hC' := hC.keep hb' (ht' _ hC.ts) (hfr' _ _ (by native_decide) (by native_decide) (.inl (by native_decide)))
    (hfr' _ _ (by native_decide) (by native_decide) (.inl (by native_decide))) (hfr' _ _ (by native_decide) (by native_decide) (.inr (by native_decide)))
  have hw' := (hfr₀.sub (o' := 64) (n' := 8) (by native_decide) (by native_decide)).word hw (by native_decide)
  have hw'' := (hfr' 64 8 (by native_decide) (by native_decide) (.inl (by native_decide))).word hw' (by native_decide)
  have hreg (r : Reg64) (hcs : calleeSaved r = true) (hs : reg st.data r = reg d r) :
      reg st'.data r = reg d r := (hsv.1 r hcs).trans hs
  have h15 : reg st'.data .r15 = BitVec.ofNat 64 (24 * (j + 1)) := by
    rw [show reg st'.data .r15 = reg st.data .r15 from hsv.1 .r15 rfl,
      show reg st.data .r15 = 24#64 + reg d .r15 from hm'.regs .r15 _ rfl, h.outer.offProduct]
    bv_omega
  have h12 : reg st'.data .r12 = BitVec.ofNat 64 (j + 1) := by
    rw [show reg st'.data .r12 = reg st.data .r12 from hsv.1 .r12 rfl,
      show reg st.data .r12 = reg d .r12 + 1#64 from hm'.regs .r12 _ rfl, h.outer.bit]
    bv_omega
  have h13 := (hreg .r13 rfl (hm'.regs .r13 _ rfl)).trans h.outer.lenMask
  have hbx := (hreg .rbx rfl (hm'.regs .rbx _ rfl)).trans h.outer.table
  have hbp := hreg .rbp rfl (hm'.regs .rbp _ rfl)
  have h14 := hreg .r14 rfl (hm'.regs .r14 _ rfl)
  have he : st'.pc = Host.addrOf (k + b7Offset) := hpc'.trans (by rw [Nat.add_assoc]; rfl)
  obtain ⟨d', pc⟩ := st'
  dsimp only at he
  subst pc
  let E' := envB m0 d' [] (fun _ ↦ 0) 0
  have hwf' : E'.WF := wf0 (pre_stack hpre) hC'.body
  have hm₂ : Match E' bodyS d' := match_ofMachine ⟨rfl, trivial⟩ ⟨hC'.body.rsp, trivial⟩ trivial trivial trivial
  refine Body.blk (o' := 8) g hC'.body hwf' (blk hp b7_in_code (by native_decide)) e7
    (fun _ e ↦ nomatch e) hm₂ (by native_decide) (hex0 (by native_decide)) ?_
  intro st hm₃ hpc₃ hb₃ _
  change st.pc = (if CmpOp.apply .eq .W64 (reg d' .r15) 1128#64
    then Labels.label ".LVerifyLayer_9" else Host.addrOf (k + b7Offset + b7.length)) at hpc₃
  obtain ⟨hu₀, hu₁, hu₂⟩ := NativeRustcVm.ewAt_iff.mp hout
  have h0 := fload8 (ex := []) (vars := fun _ ↦ 0) (ret := 0) hu₀
  have h1 : E'.load 0 584 8 = (projTerm c.mu p j).c1.toBitVec := by
    change NativeRustcVm.WordAt _ (off (off (stackBelow m0 frameBytes) 576) 8) _ at hu₁
    rw [NativeRustcVm.Transcript.off_off] at hu₁
    exact fload8 hu₁
  have h2 : E'.load 0 592 8 = (projTerm c.mu p j).c2.toBitVec := by
    change NativeRustcVm.WordAt _ (off (off (stackBelow m0 frameBytes) 576) 16) _ at hu₂
    rw [NativeRustcVm.Transcript.off_off] at hu₂
    exact fload8 hu₂
  have h0' : E'.load 0 576 8 = (projTerm c.mu p j).c0.toBitVec := h0
  have h64 : E'.load 0 64 8 = w.toBitVec := fload8 hw''
  have hh₃ := frameWordWrite hm₃ (o := 64) (v := .bin .xor .W64 (.load 0 64 8) (.load 0 592 8))
    (by native_decide) (by native_decide)
  change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (E'.load 0 64 8 ^^^ E'.load 0 592 8)) at hh₃
  rw [h64, h2] at hh₃
  have hsum : ewArg (reg st.data .rbp) (reg st.data .r14) (w.toBitVec ^^^ (projTerm c.mu p j).c2.toBitVec) =
      xs (projTerm c.mu p) (j + 1) := by
    rw [show reg st.data .rbp = reg d' .rbp ^^^ E'.load 0 576 8 from hm₃.regs .rbp _ rfl,
      show reg st.data .r14 = reg d' .r14 ^^^ E'.load 0 584 8 from hm₃.regs .r14 _ rfl,
      h0', h1, hbp, h14, ewArg_xor, ewArg_ew, hacc, xs_succ]
  have hC₃ := hC'.keep hb₃ (tape_blk hpre hwf' hm₃ (by native_decide) (by native_decide) hC'.ts)
    (frSame_blk hwf' hm₃ (by native_decide) (by native_decide) (by native_decide))
    (frSame_blk hwf' hm₃ (by native_decide) (by native_decide) (by native_decide))
    (frSame_blk hwf' hm₃ (by native_decide) (by native_decide) (by native_decide))
  have hcmp : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (24 * (j + 1))) 1128#64 = decide (j + 1 = 47) := by
    change (BitVec.ofNat 64 (24 * (j + 1)) == 1128#64) = _
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro he; have ht := congrArg BitVec.toNat he; simp only [BitVec.toNat_ofNat] at ht; omega
    · intro he; rw [he]
  rw [h15, hcmp] at hpc₃
  by_cases hlast : j + 1 = 47
  · simp only [hlast, decide_true, ↓reduceIte] at hpc₃
    have he : st.pc = Host.addrOf (k + b14Offset) := hpc₃.trans (lbl hp b14_in_code rfl)
    have hr : reg st.data .rcx = BitVec.ofNat 64 ((reg m0 .rsi).toNat - 4) :=
      (hm₃.regs .rcx _ rfl).trans (fload8 hC'.pack)
    obtain ⟨d'', pc⟩ := st
    dsimp only at he
    subst pc
    exact done d'' ⟨hC₃, hr, ⟨_, hh₃, hsum.trans (by rw [projected_eq, hlast])⟩⟩
  · simp only [hlast, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc] at hpc₃
    obtain ⟨d'', pc⟩ := st
    dsimp only at hpc₃
    subst pc
    exact next d'' ⟨hC₃, (hm₃.regs .r15 _ rfl).trans h15, (hm₃.regs .r12 _ rfl).trans h12,
      (hm₃.regs .r13 _ rfl).trans h13, (hm₃.regs .rbx _ rfl).trans hbx, ⟨_, hh₃, hsum⟩, by
        change j + 1 < 47; omega⟩

/-- The projection loop stops after the forty-seventh term. -/
theorem projLoop (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hpre : VerifyLayerPre a s c m0) {j : Nat} {d : MachineData} (h : PHead m0 a c p s1 j d)
    {R : MachineState → Prop}
    (done : ∀ d', PEnd m0 a c p s1 d' → Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b14Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b8Offset)⟩ :=
  masked hp hpre h fun _ hm ↦ projStep hp hmul hpre hm done fun _ hn ↦ projLoop hp hmul hpre hn done
termination_by productBits - j
decreasing_by have := hn.lt; omega

/-- From product read to the first-check segment kernel with the exact projection. -/
theorem proj (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hpre : VerifyLayerPre a s c m0) {d : MachineData} (h : ProductRead m0 a p s1 d)
    (hsize : p.size = productBits) {R : MachineState → Prop}
    (done : ∀ d', PEnd m0 a c p s1 d' → Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b14Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b3Offset)⟩ :=
  projStart hp hpre h hsize fun _ hs ↦ projLoop hp hmul hpre hs done

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
