module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.CheckAMul
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.B26

/-! Compare the projected cubic value plus ι with the claim, then either return false or
continue to the next squeeze without consuming the transcript. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (off off_off)
open NativeRustcVm (EWAt WordAt)

set_option linter.concreteInstances false

public section

variable [Host] {a : NativeRustcVm.Region} {s t : TState} {c : KeccakClaimW} {m d : MachineData}
  {p : Array EW} {k : Nat}

private def neqLimb (x : Sym) (o i : Nat) : SBool :=
  .not (.cmp .eq .W64 (.bin .xor .W64 x (.load 0 o 8)) (.load 1 (8 * i) 8))

omit [Host] in
private theorem cmp32 : exec b32 (claimS (.load 0 128 8)) = some
    (after b32 (claimS (.load 0 128 8)), .cond (neqLimb (.reg .rbp) 1368 0) label_39) :=
  e32.trans (by rw [after_eq e32]; rfl)

omit [Host] in
private theorem cmp33 : exec b33 (claimS (.reg .rax)) = some
    (after b33 (claimS (.reg .rax)), .cond (neqLimb (.reg .r14) 1376 1) label_40) :=
  e33.trans (by rw [after_eq e33]; rfl)

omit [Host] in
private theorem cmp34 : exec b34 (claimS (.reg .rax)) = some
    (after b34 (claimS (.reg .rax)), .cond (neqLimb (.load 0 64 8) 1384 2) label_40) :=
  e34.trans (by rw [after_eq e34]; rfl)

omit [Host] in
private theorem ew_beq_xyz (x y : EW) : (x == y) = (x.c0 == y.c0 && x.c1 == y.c1 && x.c2 == y.c2) := by
  cases x; cases y; simp [BEq.beq, instBEqEW.beq, Bool.and_assoc]

omit [Host] in
private theorem u64_beq (x : BitVec 64) (y : UInt64) : (UInt64.ofBitVec x == y) = (x == y.toBitVec) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h ↦ congrArg UInt64.toBitVec h, fun h ↦ congrArg UInt64.ofBitVec h⟩

private theorem eval_limb {ev : Env} (x : Sym) (o i : Nat) {v z : BitVec 64} {q : UInt64}
    (hx : x.eval ev = v) (hy : ev.load 0 o 8 = z) (hc : ev.load 1 (8 * i) 8 = q.toBitVec) :
    (neqLimb x o i).eval ev = !((v ^^^ z) == q.toBitVec) := by
  simp [neqLimb, SBool.eval, Sym.eval, hx, hy, hc, NativeRustcVmX64.Arrays.xor_eval, CmpOp.apply, low_W64]

private theorem claimWords (hpre : VerifyLayerPre a s c m) (hf : Body m (wFront m) 8 d) :
    let E := envB m d [(cA m,1144)] (fun _ ↦ 0) 0
    E.load 1 0 8 = c.value.c0.toBitVec ∧ E.load 1 8 8 = c.value.c1.toBitVec ∧
      E.load 1 16 8 = c.value.c2.toBitVec := by
  have hw := (hf.claim_first hpre).1
  rw [NativeRustcVm.ewAt_iff] at hw
  have hzero : WordAt d.dmem (off (cA m) 0) c.value.c0 := by
    rw [NativeRustcVm.Transcript.off_zero]; exact hw.1
  exact ⟨load_ofMachine (r := 1) (o := 0) (n := 1144) rfl hzero,
    load_ofMachine (r := 1) (o := 8) (n := 1144) rfl hw.2.1,
    load_ofMachine (r := 1) (o := 16) (n := 1144) rfl hw.2.2⟩

private theorem rejectAt40 (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hf : Body m (wFront m) 8 d) (hb : reg d .rbx = 0#64) (hr : runL s c m = none) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b80Offset)⟩ :=
  exit40 hp hpre (wFront_outs (geo_of hpre)) hf (by rw [hb, hr]; rfl) (by rw [hr]; intro _ _ he; cases he)

private theorem compareA (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hf : CheckFrame m a c p t 8 d)
    (hv : EWAt d.dmem (localAddr m 1368) (iotaOf (reg m .rsi).toNat (stepN m) c * sumE c.mu))
    {w : UInt64} (hw : WordAt d.dmem (localAddr m 64) w)
    (hproj : ewArg (reg d .rbp) (reg d .r14) w.toBitVec = projectedOf c.mu p)
    (hrun : runL s c m = rest1 (reg m .rsi).toNat (stepN m) c p t)
    (cont : ∀ d', AfterA m a c p t d' → runL s c m = rest2 c p t →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + b35Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b32Offset)⟩ := by
  let v := iotaOf (reg m .rsi).toNat (stepN m) c * sumE c.mu
  let eq0 := (reg d .rbp ^^^ v.c0.toBitVec) == c.value.c0.toBitVec
  let eq1 := (reg d .r14 ^^^ v.c1.toBitVec) == c.value.c1.toBitVec
  let eq2 := (w.toBitVec ^^^ v.c2.toBitVec) == c.value.c2.toBitVec
  have he : checkA (reg m .rsi).toNat (stepN m) c p = (eq0 && eq1 && eq2) := by
    have ev := ewArg_ew v
    unfold checkA
    change (projectedOf c.mu p + v == c.value) = _
    rw [← hproj, ← ev, ← ewArg_xor, ew_beq_xyz]
    simp only [eq0,eq1,eq2,ewArg,u64_beq]
  have fail : (eq0 && eq1 && eq2) = false → runL s c m = none := fun h ↦ by
    rw [hrun,rest1,he,h]; rfl
  have pass : (eq0 && eq1 && eq2) = true → runL s c m = rest2 c p t := fun h ↦ by
    rw [hrun,rest1,he,h]; rfl
  let g := geo_of hpre
  let E := envB m d [(cA m,1144)] (fun _ ↦ 0) 0
  have wf : E.WF := wfSub hpre hf.body (x := cA m) (n := 1144) (by rfl) (by rfl)
  have hcp : E.load 0 128 8 = cA m := fload8 hf.args.claim
  have hm : Match E (claimS (.load 0 128 8)) d :=
    match_ofMachine ⟨rfl,rfl,trivial⟩ ⟨hf.body.rsp,trivial⟩ trivial trivial
      ⟨by change E.load 0 128 8 = cA m + 0#64; rw [BitVec.add_zero,hcp],trivial⟩
  have hc := claimWords hpre hf.body
  have hvL := loadLocalEW (rest := [(cA m,1144)]) (ret := 0) hv
  have ct0 : (neqLimb (.reg .rbp) 1368 0).eval E = !eq0 := eval_limb _ _ _ rfl hvL.1 hc.1
  refine Body.blk (o' := 8) g hf.body wf (blk hp b32_in_code (by decide)) cmp32 nofun hm
    (by decide +kernel) (hex0 (by decide +kernel)) fun st0 hm0 pc0 hb0 _ ↦ ?_
  have hd0 : st0.data.dmem = d.dmem := hm0.dmem_eq wf rfl
  have hf0 := hf.noWrites hb0 hd0 (hm0.regs .r13 (.reg .r13) rfl)
  have hax0 : reg st0.data .rax = cA m := (hm0.regs .rax _ rfl).trans hcp
  have h14 : reg st0.data .r14 = reg d .r14 := hm0.regs .r14 (.reg .r14) rfl
  change st0.pc = (if (neqLimb (.reg .rbp) 1368 0).eval E then Kraken.Labels.label! label_39 else
    Host.addrOf (k + b32Offset + b32.length)) at pc0
  rw [ct0] at pc0
  cases hc0 : eq0 with
  | false =>
    simp only [hc0,Bool.not_false,↓reduceIte] at pc0
    exact startAt (pc0.trans (hp.label label_39_at))
      (exit39 hp hpre (wFront_outs g) hb0 (fail (by simp [hc0])))
  | true =>
    simp only [hc0,Bool.not_true,Bool.false_eq_true,↓reduceIte] at pc0
    refine startAt (pc0.trans (congrArg Host.addrOf (by rw [Nat.add_assoc,b32_next]))) ?_
    let E1 := envB m st0.data [(cA m,1144)] (fun _ ↦ 0) 0
    have wf1 : E1.WF := wfSub hpre hb0 (x := cA m) (n := 1144) (by rfl) (by rfl)
    have hm1 : Match E1 (claimS (.reg .rax)) st0.data :=
      match_ofMachine ⟨rfl,rfl,trivial⟩ ⟨hb0.rsp,trivial⟩ trivial trivial
        ⟨by change reg st0.data .rax = cA m + 0#64; rw [BitVec.add_zero,hax0],trivial⟩
    have hc1 := claimWords hpre hb0
    have hv1 := loadLocalEW (rest := [(cA m,1144)]) (ret := 0) (by rw [hd0]; exact hv)
    have ct1 : (neqLimb (.reg .r14) 1376 1).eval E1 = !eq1 := eval_limb _ _ _ h14 hv1.2.1 hc1.2.1
    refine Body.blk (o' := 8) g hb0 wf1 (blk hp b33_in_code (by decide)) cmp33 nofun hm1
      (by decide +kernel) (hex0 (by decide +kernel)) fun st1 hm1' pc1 hb1 _ ↦ ?_
    have hd1 : st1.data.dmem = st0.data.dmem := hm1'.dmem_eq wf1 rfl
    have hf1 := hf0.noWrites hb1 hd1 (hm1'.regs .r13 (.reg .r13) rfl)
    have hax1 : reg st1.data .rax = cA m := (hm1'.regs .rax (.reg .rax) rfl).trans hax0
    have hbx1 : reg st1.data .rbx = 0#64 := hm1'.regs .rbx (.lit 0) rfl
    change st1.pc = (if (neqLimb (.reg .r14) 1376 1).eval E1 then Kraken.Labels.label! label_40 else
      Host.addrOf (k + b33Offset + b33.length)) at pc1
    rw [ct1] at pc1
    cases hc1' : eq1 with
    | false =>
      simp only [hc1',Bool.not_false,↓reduceIte] at pc1
      exact startAt (pc1.trans (hp.label label_40_at)) (rejectAt40 hp hpre hb1 hbx1 (fail (by simp [hc0,hc1'])))
    | true =>
      simp only [hc1',Bool.not_true,Bool.false_eq_true,↓reduceIte] at pc1
      refine startAt (pc1.trans (congrArg Host.addrOf (by rw [Nat.add_assoc,b33_next]))) ?_
      let E2 := envB m st1.data [(cA m,1144)] (fun _ ↦ 0) 0
      have wf2 : E2.WF := wfSub hpre hb1 (x := cA m) (n := 1144) (by rfl) (by rfl)
      have hm2 : Match E2 (claimS (.reg .rax)) st1.data :=
        match_ofMachine ⟨rfl,rfl,trivial⟩ ⟨hb1.rsp,trivial⟩ trivial trivial
          ⟨by change reg st1.data .rax = cA m + 0#64; rw [BitVec.add_zero,hax1],trivial⟩
      have hc2' := claimWords hpre hb1
      have hv2 := loadLocalEW (rest := [(cA m,1144)]) (ret := 0) (by rw [hd1,hd0]; exact hv)
      have hw2 : E2.load 0 64 8 = w.toBitVec := fload8 (by rw [hd1,hd0]; exact hw)
      have ct2 : (neqLimb (.load 0 64 8) 1384 2).eval E2 = !eq2 := eval_limb _ _ _ hw2 hv2.2.2 hc2'.2.2
      refine Body.blk (o' := 8) g hb1 wf2 (blk hp b34_in_code (by decide)) cmp34 nofun hm2
        (by decide +kernel) (hex0 (by decide +kernel)) fun st2 hm2' pc2 hb2 _ ↦ ?_
      have hd2 : st2.data.dmem = st1.data.dmem := hm2'.dmem_eq wf2 rfl
      have hf2 := hf1.noWrites hb2 hd2 (hm2'.regs .r13 (.reg .r13) rfl)
      have hbx2 : reg st2.data .rbx = 0#64 := (hm2'.regs .rbx (.reg .rbx) rfl).trans hbx1
      have hcount : reg st2.data .r12 = BitVec.ofNat 64 c.point.size :=
        (hm2'.regs .r12 _ rfl).trans (fload8 hf1.pointCount)
      change st2.pc = (if (neqLimb (.load 0 64 8) 1384 2).eval E2 then Kraken.Labels.label! label_40 else
        Host.addrOf (k + b34Offset + b34.length)) at pc2
      rw [ct2] at pc2
      cases hc2 : eq2 with
      | false =>
        simp only [hc2,Bool.not_false,↓reduceIte] at pc2
        exact startAt (pc2.trans (hp.label label_40_at))
          (rejectAt40 hp hpre hb2 hbx2 (fail (by simp [hc0,hc1',hc2])))
      | true =>
        simp only [hc2,Bool.not_true,Bool.false_eq_true,↓reduceIte] at pc2
        exact startAt (pc2.trans (congrArg Host.addrOf (by rw [Nat.add_assoc,b34_next])))
          (cont st2.data ⟨hb2,hf2.tape,hf2.prod,hf2.psize,hf2.args,hf2.pointPtr,hcount,hf2.pointCount⟩
            (pass (by simp [hc0,hc1',hc2])))

/-- The arithmetic and the three short-circuiting limb comparisons of the first layer check. -/
theorem checkAEnd (hp : Placed code k)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsum : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SumE.entryLabel) SumEPre SumEPost)
    (hpre : VerifyLayerPre a s c m) (hLive : ALive m a c p t 8 d)
    (hCount : WordAt d.dmem (localAddr m 120) (UInt64.ofBitVec (BitVec.ofNat 64 c.point.size)))
    (hSecond : EWAt d.dmem (localAddr m 576) (segTerm true m c))
    (hFirst : ewArg (reg d .rbx) (reg d .r12) (reg d .r15) = segTerm false m c)
    (hRun : runL s c m = rest1 (reg m .rsi).toNat (stepN m) c p t)
    (cont : ∀ d', AfterA m a c p t d' → runL s c m = rest2 c p t →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + b35Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b30Offset)⟩ := by
  have hf : CheckFrame m a c p t 8 d :=
    ⟨hLive.body,hLive.tape,hLive.prod,hLive.psize,hLive.args,hLive.pointPtr,hCount⟩
  obtain ⟨w, hw, hproj⟩ := hLive.accHi
  refine iotaMu hp hmul hsum hpre hf hLive.muPtr hLive.muCount hSecond hFirst hw hproj fun d' hf' hv hw' he ↦ ?_
  have hι : segTerm false m c + segTerm true m c = iotaOf (reg m .rsi).toNat (stepN m) c := by
    rw [iota_eq]
    rfl
  rw [hι] at hv
  exact compareA hp hpre hf' hv hw' he hRun cont

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
