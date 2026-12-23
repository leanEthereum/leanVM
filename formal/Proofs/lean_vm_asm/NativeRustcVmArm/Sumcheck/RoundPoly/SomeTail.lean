module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Sumcheck.RoundPoly.SomeRead
public import NativeRustcVm.Ring.Math

/-! Equality mode reads the tail and returns `claim + eq * sumE tail` in the head. -/
namespace NativeRustcVmArm.Sumcheck.RoundPoly

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.TStateSumcheckRoundPoly
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Sumcheck

public section

abbrev MulSpec [Host] := Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c ev : EW} {m0 m : MachineData} {k : Nat}

private theorem finishSome (hp : Placed code k) (h : RoundPolyPre a s c (some ev) m0)
    (hf : RFrame m0 m) {tail : Array EW} {si : TState}
    (hr : (readScalars (cnt m0 - 1)).run s = some (tail, si))
    (h19 : (m.regs.getXReg .X19).toBitVec = msgAt m0)
    (h21 : m.regs.getXReg .X21 = c.c0) (h24 : m.regs.getXReg .X24 = c.c1)
    (h20 : m.regs.getXReg .X20 = c.c2)
    (hprod : NativeRustcVm.EWAt m.dmem (fr m0 + 56#64) (ev * sumE tail))
    (htail : NativeRustcVm.EWsAt m.dmem (msgAt m0 + 24#64) tail.toList)
    (ht : TStateAt m.dmem (tAt m0) a si) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RoundPolyPost a s c (some ev) m0 st.data)
      ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have hrun : runR m0 s c (some ev) = some (#[c + ev * sumE tail] ++ tail, si) := by
    simp [runR, roundPoly_some_run, hr]
  refine success h hf h19 (b5_in_code.trans hp.1 (by simp [b5])) run_b5
    (by native_decide) rfl (by native_decide) hrun ht fun st hm ↦ ?_
  obtain ⟨l0, l1, l2⟩ := loadElem (env := envB m0 m) (r := 0) (o := 56) rfl rfl hprod
  rw [Array.toList_append]
  change NativeRustcVm.EWsAt st.dmem (msgAt m0) ((c + ev * sumE tail) :: tail.toList)
  rw [NativeRustcVm.ewsAt_cons_iff]
  refine ⟨?_, ?_⟩
  · rw [← NativeRustcVm.addr_add_zero (msgAt m0)]
    refine writeElem (r := 1) (o := 0) hm rfl (by native_decide)
      (x := .bin .eor .W64 (.load 0 56 8) (.reg .X21))
      (y := .bin .eor .W64 (.load 0 64 8) (.reg .X24))
      (z := .bin .eor .W64 (.load 0 72 8) (.reg .X20)) ?_ ?_ ?_
      (by native_decide) (by native_decide) (by native_decide)
    · sym_simp
      change (envB m0 m).load 0 56 8 ^^^ (m.regs.getXReg .X21).toBitVec = _
      simp only [l0, h21, NativeRustcVm.Ring.EW.add_def, UInt64.toBitVec_xor, BitVec.xor_comm]
    · sym_simp
      change (envB m0 m).load 0 64 8 ^^^ (m.regs.getXReg .X24).toBitVec = _
      simp only [l1, h24, NativeRustcVm.Ring.EW.add_def, UInt64.toBitVec_xor, BitVec.xor_comm]
    · sym_simp
      change (envB m0 m).load 0 72 8 ^^^ (m.regs.getXReg .X20).toBitVec = _
      simp only [l2, h20, NativeRustcVm.Ring.EW.add_def, UInt64.toBitVec_xor, BitVec.xor_comm]
  · have hs : SameOutside m.dmem st.dmem (InRange (msgAt m0) 24) :=
      NativeRustcVm.SameOutside.mono (hm.sameOutside (wf_envB h hf)) fun _ hq ↦ by
        have hw := Written.toNat (lo := 0) (hi := 24) (r := 1) rfl (by native_decide) hq
        exact (Sym.inRange_iff (NativeRustcVm.NoWrap.mono (msgOk h).2.1 (by native_decide))).2 hw
    refine NativeRustcVm.BytesAt.of_sameOutside htail hs fun i hi hq ↦ ?_
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, readScalars_size hr] at hi
    change InRange (msgAt m0) 24 (msgAt m0 + BitVec.ofNat 64 24 + BitVec.ofNat 64 i) at hq
    rw [NativeRustcVm.addr_add_add] at hq
    have hn : (msgAt m0).toNat + 120 ≤ 2 ^ 64 := (msgOk h).2.1
    have hc : cnt m0 ≤ 5 := h.2.2.2.2.2.1
    rw [Sym.inRange_iff (show NoWrap (msgAt m0) 24 from by unfold NoWrap; omega),
      NativeRustcVm.toNat_add_ofNat (by omega)] at hq
    omega

private theorem mulSome (hp : Placed code k) (hmul : MulSpec)
    (h : RoundPolyPre a s c (some ev) m0) (hf : RFrame m0 m)
    {tail : Array EW} {si : TState} (hr : (readScalars (cnt m0 - 1)).run s = some (tail, si))
    (h19 : (m.regs.getXReg .X19).toBitVec = msgAt m0)
    (h21 : m.regs.getXReg .X21 = c.c0) (h24 : m.regs.getXReg .X24 = c.c1)
    (h20 : m.regs.getXReg .X20 = c.c2) (h22 : (m.regs.getXReg .X22).toBitVec = eqAt m0)
    (hsum : NativeRustcVm.EWAt m.dmem (fr m0) (sumE tail))
    (htail : NativeRustcVm.EWsAt m.dmem (msgAt m0 + 24#64) tail.toList)
    (ht : TStateAt m.dmem (tAt m0) a si) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RoundPolyPost a s c (some ev) m0 st.data)
      ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  have hwf := wf_envB h hf
  have hm := match_bodyS h hf h19
  refine exec_then (b4_in_code.trans hp.1 (by simp [b4])) run_b4 hwf hm fun stA hA pcA ↦ ?_
  have hfA := hf.noWrite hm hA hwf rfl rfl rfl (by native_decide)
  have hd : stA.data.dmem = m.dmem := hA.dmem_eq hwf rfl
  have h0 : stA.data.regs.X0.toBitVec = fr m0 + 56#64 := hA.regs .X0 _ rfl
  have h1 : stA.data.regs.X1.toBitVec = eqAt m0 + 8#64 := by
    rw [show stA.data.regs.X1 = stA.data.regs.getXReg .X1 from rfl, hA.regs .X1 _ rfl]
    sym_simp
    exact congrArg (· + 8#64) h22
  have h2 : stA.data.regs.X2.toBitVec = fr m0 := valPtr hA (r := .X2) rfl
  have ctx := ctx_of h
  have hat := hfA.at_ h
  have hle : 144 + ewMulStack ≤ roundPolyStack := by native_decide
  have eqv := hfA.eqValue h
  have hs0 := ctx.outOk hat hle (o := 56) (n := 24) (by native_decide)
  have hs2 := ctx.outOk hat hle (o := 0) (n := 24) (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at hs2
  have ha := eqOk h
  have hsub {p : BitVec 64} {n : Nat} (hp : Apart (eqAt m0) 32 p n) :
      Apart (eqAt m0 + 8#64) 24 p n := by
    have hn := ha.nowrap
    unfold NoWrap at hn
    have hoff : (eqAt m0 + 8#64).toNat = (eqAt m0).toNat + 8 :=
      NativeRustcVm.toNat_add_ofNat (by omega)
    unfold Apart at *
    rw [hoff]
    omega
  refine call_then pcA hmul ?_ fun stB pcB post ↦ ?_
  · unfold EWMulPre
    rw [h0, h1, h2]
    exact ⟨ctx.stackOk hat hle, ⟨hs0.1, hs0.2.1⟩, hs0.2.2.2.2.1,
      ⟨eqv.mapped, NativeRustcVm.NoWrap.sub ha.nowrap (by native_decide)⟩, ctx.apart hat hle (hsub ha.stack),
      ⟨hs2.1, hs2.2.1⟩, hs2.2.2.2.2.1⟩
  · obtain ⟨hmul, hs, hsv⟩ := post
    rw [h1, h2] at hmul
    have hprod := hmul ev (sumE tail) eqv (hd ▸ hsum)
    rw [h0] at hprod
    change SameOutside _ _ (fun q ↦ InRange stA.data.regs.X0.toBitVec 24 q ∨
      InRange (stackBelow stA.data ewMulStack) ewMulStack q) at hs
    rw [h0] at hs
    have hR : ∀ q, (InRange (fr m0 + 56#64) 24 q ∨ InRange (stackBelow stA.data ewMulStack) ewMulStack q) →
        InRange (stackBelow m0 roundPolyStack) roundPolyStack q := fun _ hq ↦
      hq.elim (fun hq ↦ by
        apply ctx.inRange_frame
        obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists hq
        rw [show 56#64 = BitVec.ofNat 64 56 from rfl, NativeRustcVm.addr_add_add]
        exact NativeRustcVm.inRange_add (by omega) (by native_decide)) (ctx.inRange_stack hat hle)
    have hfB := hfA.localCall h hle (o := 56) (n := 24) (by native_decide) (R := fun _ ↦ False)
      (fun _ hq ↦ hq.elim) (NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.elim .inl (.inr ∘ .inr)) hsv
    have hsize : 24 + ((tail.toList).flatMap NativeRustcVm.ewBytes).length ≤ 120 := by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, readScalars_size hr]
      have hc : cnt m0 ≤ 5 := h.2.2.2.2.2.1
      omega
    have htail' := msgKeep h hs (fun q hq ↦ stack_not_msg h (hR q hq)) (o := 24) hsize (hd ▸ htail)
    have ht' := keep_t h hs hsv.2.2 (fun q hq ↦ .inr (hR q hq)) (hd ▸ ht)
    obtain ⟨mB, pB⟩ := stB
    simp only at pcB
    subst pB
    exact finishSome hp h hfB hr
      ((congrArg UInt64.toBitVec (hsv.1 .X19 rfl)).trans (valPtr hA (r := .X19) rfl))
      ((hsv.1 .X21 rfl).trans (UInt64.toBitVec_inj.mp ((hA.regs .X21 _ rfl).trans
        (congrArg UInt64.toBitVec h21))))
      ((hsv.1 .X24 rfl).trans (UInt64.toBitVec_inj.mp ((hA.regs .X24 _ rfl).trans
        (congrArg UInt64.toBitVec h24))))
      ((hsv.1 .X20 rfl).trans (UInt64.toBitVec_inj.mp ((hA.regs .X20 _ rfl).trans
        (congrArg UInt64.toBitVec h20))))
      hprod htail' ht'

/-- After reading the equality tail: reject, or sum it and derive the constant. -/
theorem afterSomeRead (hp : Placed code k) (hsum : SumSpec) (hmul : MulSpec)
    (h : RoundPolyPre a s c (some ev) m0) (hf : RFrame m0 m)
    (h19 : (m.regs.getXReg .X19).toBitVec = msgAt m0)
    (h20 : (m.regs.getXReg .X20).toBitVec = cpAt m0)
    (h22 : (m.regs.getXReg .X22).toBitVec = eqAt m0)
    (h23 : (m.regs.getXReg .X23).toNat = cnt m0 - 1)
    (hok : m.regs.X0 = okWord ((readScalars (cnt m0 - 1)).run s).isSome)
    (hread : ∀ xs si, (readScalars (cnt m0 - 1)).run s = some (xs, si) →
      NativeRustcVm.EWsAt m.dmem (msgAt m0 + 24#64) xs.toList ∧ TStateAt m.dmem (tAt m0) a si) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RoundPolyPost a s c (some ev) m0 st.data)
      ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have hwf := wf_envB h hf
  have hm := match_bodyS h hf h19
  refine exec_then (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hwf hm fun stB hB pcB ↦ ?_
  have hfB := hf.noWrite hm hB hwf rfl rfl rfl (by native_decide)
  have hdB := hB.dmem_eq hwf rfl
  have hX0 : (envB m0 m).regs .X0 = m.regs.X0.toBitVec := rfl
  simp only [PcOk, SBool.eval, Sym.eval, hX0, getLsbD_low_zero] at pcB
  cases hr : (readScalars (cnt m0 - 1)).run s with
  | none =>
    rw [hr] at hok
    have hpc : stB.pc = Host.addrOf (k + b12Offset) := by
      simpa [hok, okWord, hp.label (j := b12Offset) label_6_at] using pcB
    obtain ⟨mB, pB⟩ := stB
    simp only at hpc
    subst pB
    exact fail hp h hfB (by simp [runR, roundPoly_some_run, hr])
  | some p =>
    obtain ⟨xs, si⟩ := p
    rw [hr] at hok
    have hpc : stB.pc = Host.addrOf (k + b3Offset) := by
      simpa [hok, okWord, Nat.add_assoc, show b2Offset + b2.length = b3Offset from rfl] using pcB
    have h19B : (stB.data.regs.getXReg .X19).toBitVec = msgAt m0 := valPtr hB (r := .X19) rfl
    have h20B : (stB.data.regs.getXReg .X20).toBitVec = cpAt m0 := (hB.regs .X20 _ rfl).trans h20
    have hmC := match_claimS h hfB h19B h20B
    have hwfC := wf_envC h hfB
    obtain ⟨hxs, hts⟩ := hread xs si hr
    refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 hwfC hpc hmC fun stC hC pcC ↦ ?_
    have hfC := hfB.noWrite hmC hC hwfC rfl rfl rfl (by native_decide)
    have hdC := (hC.dmem_eq hwfC rfl).trans hdB
    have hcAt := hfB.claim h
    rw [← NativeRustcVm.addr_add_zero (cpAt m0)] at hcAt
    obtain ⟨l0, l1, l2⟩ := loadElem (env := envC m0 stB.data) (r := 2) (o := 0) rfl rfl hcAt
    have h0 : stC.data.regs.X0.toBitVec = fr m0 := valPtr hC (r := .X0) rfl
    have h1 : stC.data.regs.X1.toBitVec = msgAt m0 + 24#64 := hC.regs .X1 _ rfl
    have h2 : stC.data.regs.X2.toNat = xs.size := by
      rw [readScalars_size hr, ← h23]
      change (stC.data.regs.getXReg .X2).toBitVec.toNat = _
      rw [hC.regs .X2 _ rfl]
      exact congrArg BitVec.toNat (hB.regs .X23 _ rfl)
    have hfsize : 24 + 24 * xs.size ≤ 120 := by
      have hc : cnt m0 ≤ 5 := h.2.2.2.2.2.1
      rw [readScalars_size hr]
      omega
    refine sumTail h hsum pcC hfC hfsize (by native_decide) (hdC ▸ hxs) h0 h1 h2
      fun stD pcD hfD hsumD htk hmk hsv ↦ ?_
    obtain ⟨md, pd⟩ := stD
    simp only at pcD
    subst pd
    exact mulSome hp hmul h hfD hr
      ((congrArg UInt64.toBitVec (hsv.1 .X19 rfl)).trans (valPtr hC (r := .X19) rfl))
      ((hsv.1 .X21 rfl).trans (UInt64.toBitVec_inj.mp ((hC.regs .X21 _ rfl).trans l0)))
      ((hsv.1 .X24 rfl).trans (UInt64.toBitVec_inj.mp ((hC.regs .X24 _ rfl).trans l1)))
      ((hsv.1 .X20 rfl).trans (UInt64.toBitVec_inj.mp ((hC.regs .X20 _ rfl).trans l2)))
      ((congrArg UInt64.toBitVec (hsv.1 .X22 rfl)).trans ((hC.regs .X22 _ rfl).trans
        ((hB.regs .X22 _ rfl).trans h22)))
      hsumD (hmk 24 _ (by simpa only [NativeRustcVm.length_ewsBytes, Array.length_toList] using hfsize)
        (hdC ▸ hxs)) (htk si (hdC ▸ hts))

end
end NativeRustcVmArm.Sumcheck.RoundPoly
