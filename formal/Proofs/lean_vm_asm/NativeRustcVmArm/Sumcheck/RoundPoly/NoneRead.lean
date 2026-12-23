module

public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalar.Names
public import NativeRustcVmArm.Sumcheck.RoundPoly.NoneTail

/-! Plain mode reads the constant, copies it to the message, then reads the tail. -/
namespace NativeRustcVmArm.Sumcheck.RoundPoly

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.TStateSumcheckRoundPoly
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Sumcheck

public section

abbrev ReadScalarSpec [Host] := ∀ a s,
  Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s)

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : EW} {m0 m : MachineData} {k : Nat}

private theorem afterFirst (hp : Placed code k) (hrs : ReadTailSpec) (hsum : SumSpec)
    (h : RoundPolyPre a s c none m0) (hf : RFrame m0 m)
    (h19 : (m.regs.getXReg .X19).toBitVec = msgAt m0)
    (h20 : (m.regs.getXReg .X20).toBitVec = cpAt m0)
    (h21 : (m.regs.getXReg .X21).toBitVec = tAt m0)
    (h23 : (m.regs.getXReg .X23).toBitVec = m0.regs.X1.toBitVec)
    (hopt : OptEWAt m.dmem (fr m0) ((readScalar.run s).map (·.1)))
    (hnext : NextAt m.dmem (tAt m0) a (readScalar.run s)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RoundPolyPost a s c none m0 st.data)
      ⟨m, Host.addrOf (k + b7Offset)⟩ := by
  have hwf := wf_envB h hf
  have hm := match_bodyS h hf h19
  refine exec_then (b7_in_code.trans hp.1 (by simp [b7])) run_b7 hwf hm fun stA hA pcA ↦ ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64] at pcA
  cases hr : readScalar.run s with
  | none =>
    rw [hr] at hopt
    have hl : (envB m0 m).load 0 0 8 = 0#64 := load_word (v := 0) (by
      change NativeRustcVm.WordAt m.dmem (fr m0 + 0#64) 0
      rw [BitVec.add_zero]
      exact hopt)
    have hpc : stA.pc = Host.addrOf (k + b12Offset) := by
      simpa [hl, hp.label (j := b12Offset) label_6_at] using pcA
    have hfA := hf.noWrite hm hA hwf rfl rfl rfl (by native_decide)
    obtain ⟨dA, pA⟩ := stA
    simp only at hpc
    subst pA
    exact fail hp h hfA (by simp [runR, roundPoly_none_run, hr])
  | some val =>
    obtain ⟨p, s0⟩ := val
    rw [hr] at hopt
    have hl : (envB m0 m).load 0 0 8 = 1#64 := load_word (v := 1) (by
      change NativeRustcVm.WordAt m.dmem (fr m0 + 0#64) 1
      simpa using hopt.1)
    have hpc : stA.pc = Host.addrOf (k + b8Offset) := by
      simpa [hl, Nat.add_assoc, show b7Offset + b7.length = b8Offset from rfl] using pcA
    refine exec_at (b8_in_code.trans hp.1 (by simp [b8])) run_b8 hwf hpc
      (by rw [after_eq run_b7]; exact hA) fun stB hB pcB ↦ ?_
    have hB' : Match (envB m0 m) (after b8 (after b7 bodyS)) stB.data := by
      rw [after_eq run_b8]; exact hB
    have hw : ∀ w ∈ (after b8 (after b7 bodyS)).mem,
        (w.r = 0 ∧ w.off + w.n ≤ 80) ∨ (w.r = 1 ∧ w.off + w.n ≤ 24) := by
      rw [after_eq run_b8]; native_decide
    have hslots : ∀ q ∈ slots, 80 ≤ q.1 ∧ q.1 + 8 ≤ 144 := by native_decide
    have hfB : RFrame m0 stB.data := hf.ofBlockW hm hB' hwf rfl (by rw [after_eq run_b8]; rfl)
      (by rw [after_eq run_b8]; native_decide) rfl (by native_decide) h.1.2.1
      (fun p hp ↦ (hslots p hp).2) (fun w hmem ↦ by
        rcases hw w hmem with ⟨hw, hsz⟩ | ⟨hw, hsz⟩
        · exact .inl ⟨hw, by omega, fun p hp ↦ .inl (Nat.le_trans hsz (hslots p hp).1)⟩
        · refine .inr ⟨by omega, fun b sz hb ↦ ?_⟩
          rw [hw] at hb
          change some (msgAt m0, 120) = _ at hb
          cases hb
          exact ⟨by omega, fun i hi ↦ .inl (NativeRustcVm.inRange_add hi (by native_decide))⟩)
    have hR : ∀ q, Written (envB m0 m) (after b8 (after b7 bodyS)) q →
        InRange (msgAt m0) 120 q ∨ InRange (stackBelow m0 roundPolyStack) roundPolyStack q := by
      intro q ⟨w, hw', b, sz, hb, hlo, hhi⟩
      rcases hw w hw' with ⟨hr, hsz⟩ | ⟨hr, hsz⟩
      · rw [hr] at hb
        change some (fr m0, 144) = _ at hb
        cases hb
        change (fr m0).toNat + w.off ≤ q.toNat at hlo
        change q.toNat < (fr m0).toNat + w.off + w.n at hhi
        have hn : NoWrap (fr m0) 144 := (ctx_of h).noWrap_fr
        exact .inr ((ctx_of h).inRange_frame ((Sym.inRange_iff hn).2 ⟨by omega, by omega⟩))
      · rw [hr] at hb
        change some (msgAt m0, 120) = _ at hb
        cases hb
        exact .inl ((Sym.inRange_iff (msgOk h).2.1).2 ⟨by omega, by omega⟩)
    have htB := keep_t h (hB'.sameOutside hwf) (hB'.kept hwf) hR (hnext p s0 hr)
    obtain ⟨l0, l1, l2⟩ := loadElem (env := envB m0 m) (r := 0) (o := 8) rfl rfl hopt.2
    have hpB : NativeRustcVm.EWAt stB.data.dmem (msgAt m0) p := by
      rw [← NativeRustcVm.addr_add_zero (msgAt m0)]
      exact writeElem (r := 1) (o := 0) hB rfl (by native_decide) (x := .load 0 8 8)
        (y := .load 0 16 8) (z := .load 0 24 8) l0 l1 l2 (by native_decide) (by native_decide) (by native_decide)
    have h22B : (stB.data.regs.getXReg .X22).toNat = cnt m0 - 2 := by
      change (stB.data.regs.getXReg .X22).toBitVec.toNat = _
      rw [hB.regs .X22 _ rfl]
      sym_simp
      change ((m.regs.getXReg .X23).toBitVec - 2#64).toNat = _
      rw [h23]
      exact NativeRustcVm.toNat_sub_ofNat h.2.2.2.2.1
    have h0 : stB.data.regs.X0.toBitVec = tAt m0 := (hB.regs .X0 _ rfl).trans h21
    have h1 : stB.data.regs.X1.toBitVec = msgAt m0 + 48#64 := hB.regs .X1 _ rfl
    have h2 : stB.data.regs.X2.toNat = cnt m0 - 2 := by
      rw [← h22B]
      change (stB.data.regs.getXReg .X2).toBitVec.toNat = (stB.data.regs.getXReg .X22).toBitVec.toNat
      rw [hB.regs .X2 _ rfl, hB.regs .X22 _ rfl]
    have hsize : 48 + 24 * (cnt m0 - 2) ≤ 120 := by
      have := count_max h
      omega
    refine readTail h hrs pcB hfB htB hsize (by native_decide) h0 h1 h2
      fun stC pcC hfC hok hread hs hsv ↦ ?_
    have hpC : NativeRustcVm.EWAt stC.data.dmem (msgAt m0) p := by
      refine NativeRustcVm.BytesAt.of_sameOutside hpB hs fun i hi hq ↦ ?_
      rw [NativeRustcVm.length_ewBytes] at hi
      have hin : InRange (msgAt m0) 120 (msgAt m0 + BitVec.ofNat 64 i) :=
        NativeRustcVm.inRange_add (by omega) (by native_decide)
      rcases hq with hq | hq | hq
      · have hn := (msgOk h).2.1
        unfold NoWrap at hn
        have hoff : (msgAt m0 + BitVec.ofNat 64 48).toNat = (msgAt m0).toNat + 48 :=
          NativeRustcVm.toNat_add_ofNat (by omega)
        have hno : NoWrap (msgAt m0 + BitVec.ofNat 64 48) (24 * (cnt m0 - 2)) := by
          change (msgAt m0 + BitVec.ofNat 64 48).toNat + 24 * (cnt m0 - 2) ≤ 2 ^ 64
          rw [hoff]
          omega
        rw [Sym.inRange_iff hno, hoff, NativeRustcVm.toNat_add_ofNat (by omega)] at hq
        omega
      · exact t_not_msg h hq hin
      · exact stack_not_msg h ((ctx_of h).inRange_stack (hfB.at_ h) (by native_decide) hq) hin
    obtain ⟨dC, pC⟩ := stC
    simp only at pcC
    subst pC
    exact afterNoneRead hp hsum h hfC hr
      ((congrArg UInt64.toBitVec (hsv.1 .X19 rfl)).trans (valPtr hB (r := .X19) rfl))
      ((congrArg UInt64.toBitVec (hsv.1 .X20 rfl)).trans ((hB.regs .X20 _ rfl).trans h20))
      ((congrArg UInt64.toNat (hsv.1 .X22 rfl)).trans h22B) hpC hok hread

/-- Read the constant coefficient as an option into the first 32 bytes of the frame. -/
theorem readFirst (hp : Placed code k) (h : RoundPolyPre a s c none m0)
    (hrs : ReadScalarSpec) (hrss : ReadTailSpec) (hsum : SumSpec)
    {env : Env} {st : MachineState}
    (pc : PcOk env (.call NativeRustcVmArm.Vm.TStateReadScalar.entryLabel) (Host.addrOf (k + b7Offset)) st)
    (hf : RFrame m0 st.data) (ht : TStateAt st.data.dmem (tAt m0) a s)
    (h0 : st.data.regs.X0.toBitVec = fr m0) (h1 : st.data.regs.X1.toBitVec = tAt m0)
    (h19 : (st.data.regs.getXReg .X19).toBitVec = msgAt m0)
    (h20 : (st.data.regs.getXReg .X20).toBitVec = cpAt m0)
    (h21 : (st.data.regs.getXReg .X21).toBitVec = tAt m0)
    (h23 : (st.data.regs.getXReg .X23).toBitVec = m0.regs.X1.toBitVec) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ RoundPolyPost a s c none m0 st'.data) st := by
  have ctx := ctx_of h
  have hat := hf.at_ h
  have hle : 144 + readScalarStack ≤ roundPolyStack := by native_decide
  refine call_then pc (hrs a s) ?_ fun st' hpc hpost ↦ ?_
  · simp only [ReadScalarPre, h0, h1]
    have hl := ctx.outOk hat hle (o := 0) (n := 32) (by native_decide)
    rw [NativeRustcVm.addr_add_zero] at hl
    exact ⟨ctx.stackOk hat hle, ctx.rcAt hat hle, ht, ctx.tstateOk hat hle, hl⟩
  · simp only [ReadScalarPost, h0, h1] at hpost
    obtain ⟨hopt, hnext, hs, hsv⟩ := hpost
    have hf' := hf.localCall h hle (o := 0) (n := 32) (by native_decide) (R := InRange (tAt m0) tstateBytes)
      (fun _ hq ↦ .inr hq) (by rwa [NativeRustcVm.addr_add_zero]) hsv
    obtain ⟨d', p'⟩ := st'
    simp only at hpc
    subst p'
    exact afterFirst hp hrss hsum h hf'
      ((congrArg UInt64.toBitVec (hsv.1 .X19 rfl)).trans h19)
      ((congrArg UInt64.toBitVec (hsv.1 .X20 rfl)).trans h20)
      ((congrArg UInt64.toBitVec (hsv.1 .X21 rfl)).trans h21)
      ((congrArg UInt64.toBitVec (hsv.1 .X23 rfl)).trans h23) hopt hnext

end
end NativeRustcVmArm.Sumcheck.RoundPoly
