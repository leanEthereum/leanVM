module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Proj
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Challenge
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SumE.Names

/-! Combine the two ι terms, sum the instance weights, and multiply the two. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (TStateAt off off_off)
open NativeRustcVm (EWAt EWsAt WordAt ewOf)
open LeanVM.Protocol.Verifier

set_option linter.concreteInstances false

@[expose] public section

/-- The state unchanged by the arithmetic and the three comparisons. -/
structure CheckFrame (m : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW)
    (p : Array EW) (t : TState) (o : Nat) (d : MachineData) : Prop where
  body : Body m (wFront m) o d
  tape : TStateAt d.dmem (tA m) a t
  prod : EWsAt d.dmem (localAddr m 2744) p.toList
  psize : p.size = productBits
  args : BackArgs m d.dmem
  pointPtr : reg d .r13 = off (cA m) 424
  pointCount : WordAt d.dmem (localAddr m 120) (UInt64.ofBitVec (BitVec.ofNat 64 c.point.size))

end

public section

variable [Host] {a : NativeRustcVm.Region} {s t : TState} {c : KeccakClaimW} {m d d' : MachineData}
  {p : Array EW} {k : Nat}

omit [Host] in
theorem CheckFrame.keep {o o' : Nat} (h : CheckFrame m a c p t o d)
    (hb : Body m (wFront m) o' d') (ht : TStateAt d'.dmem (tA m) a t)
    (hA : FrSame m d.dmem d'.dmem 8 208) (hP : FrSame m d.dmem d'.dmem 2744 1128)
    (h13 : reg d' .r13 = reg d .r13) : CheckFrame m a c p t o' d' :=
  ⟨hb, ht, hP.ews h.prod (by rw [Array.length_toList, h.psize]; native_decide), h.psize,
    h.args.keep hA (by native_decide) (by native_decide), h13.trans h.pointPtr,
    (hA.sub (n' := 8) (by native_decide) (by native_decide)).word h.pointCount (by native_decide)⟩

omit [Host] in
theorem CheckFrame.noWrites {o o' : Nat} (h : CheckFrame m a c p t o d)
    (hb : Body m (wFront m) o' d') (hd : d'.dmem = d.dmem)
    (h13 : reg d' .r13 = reg d .r13) : CheckFrame m a c p t o' d' :=
  h.keep hb (hd ▸ h.tape) (by rw [hd]; exact FrSame.refl _ _ _) (by rw [hd]; exact FrSame.refl _ _ _) h13

omit [Host] in
/-- Read the three limbs of a local EW through the frame environment. -/
theorem loadLocalEW {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {o : Nat} {x : EW}
    (hx : EWAt d.dmem (localAddr m o) x) :
    let E := envB m d rest (fun _ ↦ 0) ret
    E.load 0 o 8 = x.c0.toBitVec ∧ E.load 0 (o + 8) 8 = x.c1.toBitVec ∧
      E.load 0 (o + 16) 8 = x.c2.toBitVec := by
  rw [NativeRustcVm.Transcript.ewAt_iff, off_off, off_off] at hx
  exact ⟨fload8 hx.1, fload8 hx.2.1, fload8 hx.2.2⟩

omit [Host] in
private theorem keepProjection {o o' : Nat} {w : UInt64}
    (hw : WordAt d.dmem (localAddr m 64) w)
    (hk : FrSame m d.dmem d'.dmem o o') (h₁ : o ≤ 64) (h₂ : 64 + 8 ≤ o + o') :
    WordAt d'.dmem (localAddr m 64) w := (hk.sub (n' := 8) h₁ h₂).word hw (by native_decide)

/-- `b31` multiplies the local ι sum by the local sum of instance weights. -/
private theorem multiplyIota (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hpre : VerifyLayerPre a s c m) (hf : CheckFrame m a c p t 8 d)
    {x : EW} (hi : EWAt d.dmem (localAddr m 312) x) (hmu : EWAt d.dmem (localAddr m 576) (sumE c.mu))
    (hbx : reg d .rbx = localAddr m 576)
    {w : UInt64} (hw : WordAt d.dmem (localAddr m 64) w)
    (hproj : ewArg (reg d .rbp) (reg d .r14) w.toBitVec = projectedOf c.mu p)
    {R : MachineState → Prop}
    (cont : ∀ d', CheckFrame m a c p t 8 d' →
      EWAt d'.dmem (localAddr m 1368) (x * sumE c.mu) → WordAt d'.dmem (localAddr m 64) w →
      ewArg (reg d' .rbp) (reg d' .r14) w.toBitVec = projectedOf c.mu p →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b32Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b31Offset)⟩ := by
  let E := envB m d [] (fun _ ↦ 0) (Host.addrOf (k + b31Offset + b31.length)).toBitVec
  let g := geo_of hpre
  have hW := wFront_outs g
  have hwf : E.WF := wf0 hpre.1 hf.body
  refine Body.blk (o' := 0) g hf.body hwf (blk hp b31_in_code (by native_decide)) e31 (fun _ _ ↦ rfl)
    (pureBodyMatch hf.body) (by native_decide) (hex0 (by native_decide)) fun st hm hpc hb _ ↦ ?_
  have kept : FrSame m d.dmem st.data.dmem 8 3912 :=
    frSame_blk hwf hm (by native_decide) (by native_decide) (by native_decide)
  have hh := hf.keep hb (blockTape hpre hf.tape hwf hm (by native_decide) (by native_decide))
    (kept.sub (by native_decide) (by native_decide)) (kept.sub (by native_decide) (by native_decide)) (hm.regs .r13 (.reg .r13) rfl)
  have ea : reg st.data .rdi = localAddr m 1368 := (hm.regs .rdi _ rfl).trans (eval_ptr0 1368)
  have eb : reg st.data .rsi = localAddr m 312 := (hm.regs .rsi _ rfl).trans (eval_ptr0 312)
  have ec : reg st.data .rdx = localAddr m 576 := (hm.regs .rdx _ rfl).trans hbx
  have hi' := keptWord (kept.sub (by native_decide) (by native_decide)) hi
  have hmu' := keptWord (kept.sub (by native_decide) (by native_decide)) hmu
  have hbudget : 3920 + ewMulStack ≤ verifyLayerStack := by native_decide
  have pre : EWMulPre st.data := by
    rw [EWMulPre, ea, eb, ec]
    exact ⟨(ctx hpre (F := 3920) (by native_decide)).stackOk (hb.at_ hpre hW (by native_decide)) hbudget,
      localEWArg hpre hW hb hbudget (by native_decide) (by native_decide), localEWArg hpre hW hb hbudget (by native_decide) (by native_decide),
      localEWArg hpre hW hb hbudget (by native_decide) (by native_decide)⟩
  refine call_then hpc hmul pre fun st' pc' sp' ⟨hout,hso,hsv⟩ ↦ ?_
  rw [ea,eb,ec, NativeRustcVm.ewOf_of_ewAt hi', NativeRustcVm.ewOf_of_ewAt hmu'] at hout
  rw [ea] at hso
  obtain ⟨hb', ht', hk⟩ := afterLocalCall hpre hW hb hh.tape (by native_decide) (by native_decide) hbudget hsv sp' hso
  have hh' := hh.keep hb' ht' (hk 8 208 (by native_decide) (by native_decide) (by native_decide))
    (hk 2744 1128 (by native_decide) (by native_decide) (by native_decide)) (hsv.1 .r13 rfl)
  have hw' := (hk 64 8 (by native_decide) (by native_decide) (by native_decide)).word (keepProjection hw kept (by native_decide) (by native_decide)) (by native_decide)
  refine startAt (pc'.trans (congrArg Host.addrOf (by rw [Nat.add_assoc,b31_next]))) ?_
  refine cont st'.data hh' hout hw' ?_
  rw [show reg st'.data .rbp = reg d .rbp from
      (hsv.1 .rbp rfl).trans (hm.regs .rbp (.reg .rbp) rfl),
    show reg st'.data .r14 = reg d .r14 from
      (hsv.1 .r14 rfl).trans (hm.regs .r14 (.reg .r14) rfl)]
  exact hproj

/-- `b30` adds the loaded second term to the first, then calls `sum_e` on the claim's
three-limb instance weights. The only write beyond the caller's private stack is the local EW. -/
theorem iotaMu (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsum : Spec (Labels.label NativeRustcVmX64.Vm.SumE.entryLabel) SumEPre SumEPost)
    (hpre : VerifyLayerPre a s c m) (hf : CheckFrame m a c p t 8 d)
    (hptr : WordAt d.dmem (localAddr m 96) (UInt64.ofBitVec (off (cA m) 32)))
    (hlen : WordAt d.dmem (localAddr m 56) (UInt64.ofNat c.mu.size))
    {x y : EW} (h2 : EWAt d.dmem (localAddr m 576) y)
    (h1 : ewArg (reg d .rbx) (reg d .r12) (reg d .r15) = x)
    {w : UInt64} (hw : WordAt d.dmem (localAddr m 64) w)
    (hproj : ewArg (reg d .rbp) (reg d .r14) w.toBitVec = projectedOf c.mu p)
    {R : MachineState → Prop}
    (cont : ∀ d', CheckFrame m a c p t 8 d' →
      EWAt d'.dmem (localAddr m 1368) ((x + y) * sumE c.mu) → WordAt d'.dmem (localAddr m 64) w →
      ewArg (reg d' .rbp) (reg d' .r14) w.toBitVec = projectedOf c.mu p →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b32Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b30Offset)⟩ := by
  let E := envB m d [] (fun _ ↦ 0) (Host.addrOf (k + b30Offset + b30.length)).toBitVec
  let g := geo_of hpre
  have hW := wFront_outs g
  have hwf : E.WF := wf0 hpre.1 hf.body
  refine Body.blk (o' := 0) g hf.body hwf (blk hp b30_in_code (by native_decide)) e30 (fun _ _ ↦ rfl)
    (pureBodyMatch hf.body) (by native_decide) (hex0 (by native_decide)) fun st hm hpc hb _ ↦ ?_
  have hA : FrSame m d.dmem st.data.dmem 8 208 := frSame_blk hwf hm (by native_decide) (by native_decide) (by native_decide)
  have hP : FrSame m d.dmem st.data.dmem 2744 1128 := frSame_blk hwf hm (by native_decide) (by native_decide) (by native_decide)
  have hh := hf.keep hb (blockTape hpre hf.tape hwf hm (by native_decide) (by native_decide)) hA hP
    (hm.regs .r13 (.reg .r13) rfl)
  have es := loadLocalEW (rest := []) (ret := E.ret) h2
  have hi : EWAt st.data.dmem (localAddr m 312) (x + y) := by
    rw [← h1, ← ewArg_ew y, ← ewArg_xor, NativeRustcVm.Transcript.ewAt_iff, off_off, off_off]
    have w0 := frameWordWrite hm (o := 312) (v := .bin .xor .W64 (.reg .rbx) (.load 0 576 8)) (by native_decide) (by native_decide)
    have w1 := frameWordWrite hm (o := 320) (v := .bin .xor .W64 (.reg .r12) (.load 0 584 8)) (by native_decide) (by native_decide)
    have w2 := frameWordWrite hm (o := 328) (v := .bin .xor .W64 (.reg .r15) (.load 0 592 8)) (by native_decide) (by native_decide)
    simp only [Sym.eval, Env.ofMachine_regs, NativeRustcVmX64.Arrays.xor_eval] at w0 w1 w2
    exact ⟨by rw [← es.1]; exact w0, by rw [← es.2.1]; exact w1, by rw [← es.2.2]; exact w2⟩
  have ea : reg st.data .rdi = localAddr m 576 := (hm.regs .rdi _ rfl).trans (eval_ptr0 576)
  have eb : reg st.data .rsi = off (cA m) 32 := (hm.regs .rsi _ rfl).trans (fload8 hptr)
  have en : (reg st.data .rdx).toNat = c.mu.size := by
    rw [show reg st.data .rdx = _ from (hm.regs .rdx _ rfl).trans (fload8 hlen)]
    have hs := (hb.claim_first hpre).2.1.1
    simp only [Array.length_toList] at hs
    change (BitVec.ofNat 64 c.mu.size).toNat = c.mu.size
    change c.mu.size ≤ 16 at hs
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hsize, _, hmu⟩ := (hb.claim_first hpre).2.1
  have hsz : c.mu.size ≤ 16 := hsize
  have hMu : EWsAt st.data.dmem (off (cA m) 32) c.mu.toList := by
    exact (show off (cA m) 32 = off (off (cA m) 24) 8 by rw [off_off]) ▸ hmu
  have hbudget : 3920 + sumEStack ≤ verifyLayerStack := by native_decide
  have pre : SumEPre st.data := by
    unfold SumEPre EWResultOk EWResultApart SliceOk
    rw [ea,eb,en]
    have hm := claimSlice hpre hW hb hbudget (o := 32) (n := 24 * c.mu.size) (by native_decide) (by omega)
    have ho := localEWArg hpre hW hb hbudget (o := 576) (by native_decide) (by native_decide)
    refine ⟨(ctx hpre (F := 3920) (by native_decide)).stackOk (hb.at_ hpre hW (by native_decide)) hbudget,
      hsz, ⟨⟨hm.1,hm.2.1⟩,hm.2.2⟩, ⟨⟨ho.1,ho.2.1⟩,ho.2.2⟩, ?_⟩
    have hap := areas_stack (pre_areas hpre) (w := ⟨cA m, NativeRustcVm.KeccakGkr.claimBytes⟩) (by simp)
    have hsub : Apart (off (cA m) 32) (24 * c.mu.size) (stackBelow m verifyLayerStack) (verifyLayerStack + 8) := by
      unfold Apart at hap ⊢
      rw [g.ca (by native_decide)]
      change (cA m).toNat + 1144 ≤ _ ∨ _ ≤ (cA m).toNat at hap
      omega
    exact Apart.symm' ((ctx hpre (F := 3920) (by native_decide)).apart_of_stack hsub (by native_decide))
  refine call_then hpc hsum pre fun st' pc' sp' ⟨hout,hso,hsv⟩ ↦ ?_
  rw [ea] at hout hso
  have eMu : slice st.data (reg st.data .rsi) (reg st.data .rdx) = c.mu := by
    unfold slice
    rw [eb,en, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hMu, Array.toArray_toList]
  rw [eMu] at hout
  obtain ⟨hb', ht', hk⟩ := afterLocalCall hpre hW hb hh.tape (by native_decide) (by native_decide) hbudget hsv sp' hso
  have hh' := hh.keep hb' ht' (hk 8 208 (by native_decide) (by native_decide) (by native_decide))
    (hk 2744 1128 (by native_decide) (by native_decide) (by native_decide)) (hsv.1 .r13 rfl)
  have hw' := (hk 64 8 (by native_decide) (by native_decide) (by native_decide)).word (keepProjection hw hA (by native_decide) (by native_decide)) (by native_decide)
  refine startAt (pc'.trans (congrArg Host.addrOf (by rw [Nat.add_assoc,b30_next]))) ?_
  refine multiplyIota hp hmul hpre hh' (keptWord (hk 312 24 (by native_decide) (by native_decide) (by native_decide)) hi) hout
    ((hsv.1 .rbx rfl).trans ((hm.regs .rbx _ rfl).trans (eval_ptr0 576))) hw' ?_ cont
  rw [show reg st'.data .rbp = reg d .rbp from
      (hsv.1 .rbp rfl).trans (hm.regs .rbp (.reg .rbp) rfl),
    show reg st'.data .r14 = reg d .r14 from
      (hsv.1 .r14 rfl).trans (hm.regs .r14 (.reg .r14) rfl)]
  exact hproj

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
