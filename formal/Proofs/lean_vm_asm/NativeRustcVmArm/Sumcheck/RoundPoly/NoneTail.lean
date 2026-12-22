module

public import NativeRustcVmArm.Sumcheck.RoundPoly.SomeRead
public import NativeRustcVm.Ring.Math

/-! Plain mode derives the linear coefficient from the claim and tail. -/
namespace NativeRustcVmArm.Sumcheck.RoundPoly

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.TStateSumcheckRoundPoly
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Sumcheck

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : EW} {m0 m : MachineData} {k : Nat}

private theorem finishNone (hp : Placed code k) (h : RoundPolyPre a s c none m0)
    (hf : RFrame m0 m) {p : EW} {tail : Array EW} {s0 si : TState}
    (hfirst : readScalar.run s = some (p, s0))
    (hr : (readScalars (cnt m0 - 2)).run s0 = some (tail, si))
    (h19 : (m.regs.getXReg .X19).toBitVec = msgAt m0)
    (h21 : m.regs.getXReg .X21 = c.c0) (h23 : m.regs.getXReg .X23 = c.c1)
    (h20 : m.regs.getXReg .X20 = c.c2)
    (hsum : NativeRustcVm.EWAt m.dmem (fr m0) (sumE tail))
    (hp0 : NativeRustcVm.EWAt m.dmem (msgAt m0) p)
    (htail : NativeRustcVm.EWsAt m.dmem (msgAt m0 + 48#64) tail.toList)
    (ht : TStateAt m.dmem (tAt m0) a si) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RoundPolyPost a s c none m0 st.data)
      ⟨m, Host.addrOf (k + b11Offset)⟩ := by
  have hrun : runR m0 s c none = some (#[p, c + sumE tail] ++ tail, si) := by
    simp [runR, roundPoly_none_run, hfirst, hr]
  refine success h hf h19 (b11_in_code.trans hp.1 (by simp [b11])) run_b11
    (by native_decide) rfl (by native_decide) hrun ht fun st hm ↦ ?_
  rw [← NativeRustcVm.addr_add_zero (fr m0)] at hsum
  obtain ⟨l0, l1, l2⟩ := loadElem (env := envB m0 m) (r := 0) (o := 0) rfl rfl hsum
  rw [Array.toList_append]
  change NativeRustcVm.EWsAt st.dmem (msgAt m0) (p :: (c + sumE tail) :: tail.toList)
  rw [NativeRustcVm.ewsAt_cons_iff, NativeRustcVm.ewsAt_cons_iff, NativeRustcVm.addr_add_add]
  have hs := hm.sameOutside (wf_envB h hf)
  have hW {q} (hq : Written (envB m0 m) (after b11 bodyS) q) :
      (msgAt m0).toNat + 24 ≤ q.toNat ∧ q.toNat < (msgAt m0).toNat + 48 :=
    Written.toNat (lo := 24) (hi := 48) (r := 1) rfl (by rw [after_eq run_b11]; native_decide) hq
  have hn := (msgOk h).2.1
  unfold NoWrap at hn
  refine ⟨?_, ?_, ?_⟩
  · refine NativeRustcVm.BytesAt.of_sameOutside hp0 hs fun i hi hq ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hi
    have hb := hW (by rw [after_eq run_b11]; exact hq)
    rw [NativeRustcVm.toNat_add_ofNat (by omega)] at hb
    omega
  · refine writeElem (r := 1) (o := 24) hm rfl (by native_decide)
      (x := .bin .eor .W64 (.load 0 0 8) (.reg .X21))
      (y := .bin .eor .W64 (.load 0 8 8) (.reg .X23))
      (z := .bin .eor .W64 (.load 0 16 8) (.reg .X20)) ?_ ?_ ?_
      (by native_decide) (by native_decide) (by native_decide)
    · sym_simp
      change (envB m0 m).load 0 0 8 ^^^ (m.regs.getXReg .X21).toBitVec = _
      simp only [l0, h21, NativeRustcVm.Ring.EW.add_def, UInt64.toBitVec_xor, BitVec.xor_comm]
    · sym_simp
      change (envB m0 m).load 0 8 8 ^^^ (m.regs.getXReg .X23).toBitVec = _
      simp only [l1, h23, NativeRustcVm.Ring.EW.add_def, UInt64.toBitVec_xor, BitVec.xor_comm]
    · sym_simp
      change (envB m0 m).load 0 16 8 ^^^ (m.regs.getXReg .X20).toBitVec = _
      simp only [l2, h20, NativeRustcVm.Ring.EW.add_def, UInt64.toBitVec_xor, BitVec.xor_comm]
  · refine NativeRustcVm.BytesAt.of_sameOutside htail hs fun i hi hq ↦ ?_
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, readScalars_size hr] at hi
    have hc : cnt m0 ≤ 5 := h.2.2.2.2.2.1
    have hb := hW (by rw [after_eq run_b11]; exact hq)
    rw [show 48#64 = BitVec.ofNat 64 48 from rfl, NativeRustcVm.addr_add_add,
      NativeRustcVm.toNat_add_ofNat (by omega)] at hb
    omega

/-- After reading the plain tail: reject, or sum it and derive the linear coefficient. -/
theorem afterNoneRead (hp : Placed code k) (hsum : SumSpec)
    (h : RoundPolyPre a s c none m0) (hf : RFrame m0 m) {p : EW} {s0 : TState}
    (hfirst : readScalar.run s = some (p, s0))
    (h19 : (m.regs.getXReg .X19).toBitVec = msgAt m0)
    (h20 : (m.regs.getXReg .X20).toBitVec = cpAt m0)
    (h22 : (m.regs.getXReg .X22).toNat = cnt m0 - 2)
    (hp0 : NativeRustcVm.EWAt m.dmem (msgAt m0) p)
    (hok : m.regs.X0 = okWord ((readScalars (cnt m0 - 2)).run s0).isSome)
    (hread : ∀ xs si, (readScalars (cnt m0 - 2)).run s0 = some (xs, si) →
      NativeRustcVm.EWsAt m.dmem (msgAt m0 + 48#64) xs.toList ∧ TStateAt m.dmem (tAt m0) a si) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RoundPolyPost a s c none m0 st.data)
      ⟨m, Host.addrOf (k + b9Offset)⟩ := by
  have hwf := wf_envB h hf
  have hm := match_bodyS h hf h19
  refine exec_then (b9_in_code.trans hp.1 (by simp [b9])) run_b9 hwf hm fun stB hB pcB ↦ ?_
  have hfB := hf.noWrite hm hB hwf rfl rfl rfl (by native_decide)
  have hdB := hB.dmem_eq hwf rfl
  have hX0 : (envB m0 m).regs .X0 = m.regs.X0.toBitVec := rfl
  simp only [PcOk, SBool.eval, Sym.eval, hX0, getLsbD_low_zero] at pcB
  cases hr : (readScalars (cnt m0 - 2)).run s0 with
  | none =>
    rw [hr] at hok
    have hpc : stB.pc = Host.addrOf (k + b12Offset) := by
      simpa [hok, okWord, hp.label (j := b12Offset) label_6_at] using pcB
    obtain ⟨mB, pB⟩ := stB
    simp only at hpc
    subst pB
    exact fail hp h hfB (by simp [runR, roundPoly_none_run, hfirst, hr])
  | some p1 =>
    obtain ⟨xs, si⟩ := p1
    rw [hr] at hok
    have hpc : stB.pc = Host.addrOf (k + b10Offset) := by
      simpa [hok, okWord, Nat.add_assoc, show b9Offset + b9.length = b10Offset from rfl] using pcB
    have h19B : (stB.data.regs.getXReg .X19).toBitVec = msgAt m0 := valPtr hB (r := .X19) rfl
    have h20B : (stB.data.regs.getXReg .X20).toBitVec = cpAt m0 := (hB.regs .X20 _ rfl).trans h20
    have hmC := match_claimS h hfB h19B h20B
    have hwfC := wf_envC h hfB
    obtain ⟨hxs, hts⟩ := hread xs si hr
    refine exec_at (b10_in_code.trans hp.1 (by simp [b10])) run_b10 hwfC hpc hmC fun stC hC pcC ↦ ?_
    have hfC := hfB.noWrite hmC hC hwfC rfl rfl rfl (by native_decide)
    have hdC := (hC.dmem_eq hwfC rfl).trans hdB
    have hcAt := hfB.claim h
    rw [← NativeRustcVm.addr_add_zero (cpAt m0)] at hcAt
    obtain ⟨l0, l1, l2⟩ := loadElem (env := envC m0 stB.data) (r := 2) (o := 0) rfl rfl hcAt
    have h0 : stC.data.regs.X0.toBitVec = fr m0 := valPtr hC (r := .X0) rfl
    have h1 : stC.data.regs.X1.toBitVec = msgAt m0 + 48#64 := hC.regs .X1 _ rfl
    have h2 : stC.data.regs.X2.toNat = xs.size := by
      rw [readScalars_size hr, ← h22]
      change (stC.data.regs.getXReg .X2).toBitVec.toNat = _
      rw [hC.regs .X2 _ rfl]
      exact congrArg BitVec.toNat (hB.regs .X22 _ rfl)
    have hfsize : 48 + 24 * xs.size ≤ 120 := by
      have hc : cnt m0 ≤ 5 := h.2.2.2.2.2.1
      rw [readScalars_size hr]
      omega
    refine sumTail h hsum pcC hfC hfsize (by native_decide) (hdC ▸ hxs) h0 h1 h2
      fun stD pcD hfD hsumD htk hmk hsv ↦ ?_
    have hp0' : NativeRustcVm.EWAt stD.data.dmem (msgAt m0) p := by
      rw [← NativeRustcVm.addr_add_zero (msgAt m0)]
      refine hmk 0 _ (by rw [NativeRustcVm.length_ewBytes]; native_decide) ?_
      rw [NativeRustcVm.addr_add_zero, hdC]
      exact hp0
    obtain ⟨md, pd⟩ := stD
    simp only at pcD
    subst pd
    exact finishNone hp h hfD hfirst hr
      ((congrArg UInt64.toBitVec (hsv.1 .X19 rfl)).trans (valPtr hC (r := .X19) rfl))
      ((hsv.1 .X21 rfl).trans (UInt64.toBitVec_inj.mp ((hC.regs .X21 _ rfl).trans l0)))
      ((hsv.1 .X23 rfl).trans (UInt64.toBitVec_inj.mp ((hC.regs .X23 _ rfl).trans l1)))
      ((hsv.1 .X20 rfl).trans (UInt64.toBitVec_inj.mp ((hC.regs .X20 _ rfl).trans l2)))
      hsumD hp0' (hmk 48 _ (by simpa only [NativeRustcVm.length_ewsBytes, Array.length_toList] using hfsize)
        (hdC ▸ hxs)) (htk si (hdC ▸ hts))

end
end NativeRustcVmArm.Sumcheck.RoundPoly
