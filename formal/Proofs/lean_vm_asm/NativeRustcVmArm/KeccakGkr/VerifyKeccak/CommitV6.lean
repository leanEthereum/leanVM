module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.CommitV6Areas
public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.CommitV6Read
public import NativeRustcVmArm.Transcript.Glue

/-! Return the first GKR claim and keep its inputs for the combined opening. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region EWsAt EWAt InAny)
open NativeRustcVm.KeccakGkr (claimBytes weightsBytes scratchBytes wordWeightsOff)
open LeanVM.Protocol.Verifier (keccakSegmentBits keccakInputWords keccakOutputWords)
open NativeRustcVmArm.Field (load_word wordAt_write)

public section

variable [Host] {k : Nat} {m0 m : MachineData} {a : Region} {s sj : TState} {inst values ow iw : Array EW}
  {output input committed : EW}

private theorem keep_after_first (h : VerifyKeccakPre a s inst values m0) {z : MachineData}
    (ht : TStateAt m.dmem (tA m0) a sj) (hi : EWsAt m.dmem (iwAddr m0) iw.toList)
    (hn : iw.size = keccakInputWords) (hkept : Kept m.dmem z.dmem) {R : BitVec 64 → Prop}
    (hs : SameOutside m.dmem z.dmem R)
    (hf : ∀ q, R q → InRange (base m0 verifyKeccakStack) verifyKeccakStack q ∨ InRange (scA m0) weightsBytes q) :
    TStateAt z.dmem (tA m0) a sj ∧ EWsAt z.dmem (iwAddr m0) iw.toList := by
  have ha := mainAreas h
  have hsc : (⟨scA m0, scratchBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have htr : (⟨tA m0, tstateBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have hpa : a ∈ inputs a inst values m0 := by simp [inputs]
  have hscn := (Areas.ok ha (.inl hsc)).2
  have htn := (Areas.ok ha (.inl htr)).2
  have hpan := (Areas.ok ha (.inr hpa)).2
  have hst := base_noWrap h.1.2.1
  have hsub : wordWeightsOff + 24 * keccakOutputWords + 24 * keccakInputWords ≤ scratchBytes := by native_decide
  have hlow : NativeRustcVm.NoWrap (scA m0) weightsBytes :=
    NativeRustcVm.NoWrap.mono hscn (show weightsBytes ≤ scratchBytes from by native_decide)
  have hhigh := NativeRustcVm.NoWrap.sub hscn hsub
  refine ⟨ht.frame hkept (fun q hq => ?_) hs, ?_⟩
  · rcases hf q hq with hq | hq
    · exact ⟨fun h => NativeRustcVm.Apart.not_inRange (Areas.apart_stack ha htr) htn hst h hq,
        fun h => NativeRustcVm.Apart.not_inRange (Areas.stack_rs ha hpa).symm hpan hst h hq⟩
    · have hq' := NativeRustcVm.InRange.mono hq hlow hscn le_rfl
        (Nat.add_le_add_left (by decide : weightsBytes ≤ scratchBytes) _)
      have hap : Apart (tA m0) tstateBytes (scA m0) scratchBytes :=
        Areas.apart_ws ha (i := 0) (j := 1) (by simp [outputs]) (by simp [outputs]) (by native_decide)
      exact ⟨fun h => NativeRustcVm.Apart.not_inRange hap htn hscn h hq',
        fun h => NativeRustcVm.Apart.not_inRange (Areas.apart_rs ha hsc hpa).symm hpan hscn h hq'⟩
  · refine NativeRustcVm.BytesAt.of_sameOutside hi hs (fun j hj hq => ?_)
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hn] at hj
    have hj' := NativeRustcVm.inRange_add (a := iwAddr m0) hj (by decide : 24 * keccakInputWords ≤ 2 ^ 64)
    rcases hf _ hq with hq | hq
    · exact NativeRustcVm.Apart.not_inRange (Areas.apart_stack ha hsc) hscn hst
        (NativeRustcVm.InRange.of_sub hj' hscn hsub) hq
    · have hap : Apart (scA m0) weightsBytes (iwAddr m0) (24 * keccakInputWords) := by
        left
        change (scA m0).toNat + weightsBytes ≤ (scA m0 + BitVec.ofNat 64 (wordWeightsOff + 24 * keccakOutputWords)).toNat
        have hn : (scA m0).toNat + scratchBytes ≤ 2 ^ 64 := hscn
        rw [NativeRustcVm.toNat_add_ofNat (by omega)]
        exact Nat.add_le_add_left (by native_decide) _
      exact NativeRustcVm.Apart.not_inRange hap hlow hhigh hq hj'

private theorem committed_copy {m z : MachineData} {S : SState} (hm : Match (bodyEnv m0 m) S z)
    (hrun : exec b10 bodyS = some (S, .call NativeRustcVmArm.Vm.FirstClaim.entryLabel))
    (hx : EWAt m.dmem (loc m0 1256) committed) : EWAt z.dmem (loc m0 3544) committed := by
  have w0 := wordAt_write hm (r := 0) (o := 3544) (v := .load 0 1256 8) rfl (by native_decide)
    (by rw [e10] at hrun; cases hrun; native_decide)
  have w1 := wordAt_write hm (r := 0) (o := 3552) (v := .load 0 1264 8) rfl (by native_decide)
    (by rw [e10] at hrun; cases hrun; native_decide)
  have w2 := wordAt_write hm (r := 0) (o := 3560) (v := .load 0 1272 8) rfl (by native_decide)
    (by rw [e10] at hrun; cases hrun; native_decide)
  have h0 := load_word (env := bodyEnv m0 m) (r := 0) (o := 1256) hx.limb0
  have h1 := load_word (env := bodyEnv m0 m) (r := 0) (o := 1264)
    (by change NativeRustcVm.WordAt m.dmem (base m0 3648 + BitVec.ofNat 64 (1256 + 8)) committed.c1
        rw [← NativeRustcVm.addr_add_add]; exact hx.limb1)
  have h2 := load_word (env := bodyEnv m0 m) (r := 0) (o := 1272)
    (by change NativeRustcVm.WordAt m.dmem (base m0 3648 + BitVec.ofNat 64 (1256 + 16)) committed.c2
        rw [← NativeRustcVm.addr_add_add]; exact hx.limb2)
  simp only [Sym.eval, h0, h1, h2, UInt64.ofBitVec_toBitVec] at w0 w1 w2
  apply NativeRustcVm.ewAt_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  · exact w0
  · change NativeRustcVm.WordAt z.dmem (base m0 3648 + 3544#64 + 8#64) committed.c1
    rw [NativeRustcVm.addr_add_add]
    exact w1
  · change NativeRustcVm.WordAt z.dmem (base m0 3648 + 3544#64 + 16#64) committed.c2
    rw [NativeRustcVm.addr_add_add]
    exact w2

/-- `first_claim` returns `Some` under its exact ABI and length preconditions. -/
theorem runFirstCommit (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0)
    (hfirst : ∀ segment ow, Spec (Labels.label NativeRustcVmArm.Vm.FirstClaim.entryLabel)
      (FirstClaimPre inst segment ow) (FirstClaimPost inst segment ow))
    {segment : Array EW} (hc : AtCommitted a s inst values m0 m sj ow iw segment output input committed)
    (cont : ∀ m' first, BeforeCopies a inst m0 m' sj first iw input committed →
      CommitRun s inst values m0 sj first iw input committed →
      Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m', Host.addrOf (k + b12Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m, Host.addrOf (k + b10Offset)⟩ := by
  have hs := hpre.1
  have ha := mainAreas hpre
  have hwf := body_wf hs hc.body
  have hm := body_match hs hc.body
  have hN : 3648 + firstClaimStack ≤ verifyKeccakStack := by native_decide
  have hpre' := hpre
  obtain ⟨_, _, _, _, _, hwin, _, _, hlen, _, hmin, hmax, hi, _, _, _, _⟩ := hpre'
  refine exec_then (b10_in_code.trans hp.1 (by simp [b10])) e10 hwf hm fun st hm' hpc ↦ ?_
  have hb := body_step hs hc.body hwf hm' rfl (by native_decide) (by native_decide)
  have hsame := block_localSame hs hm' hwf (o := 3544) (n := 24) (by native_decide) (by native_decide)
  have hts := frame_keeps_t hpre hc.ts (hm'.kept hwf) hsame
    (fun _ q => NativeRustcVm.InRange.of_sub q (base_noWrap (frame_le.trans hs.2.1)) (by decide : 3544 + 24 ≤ 3648))
  have rows := hc.rows.keep hpre hsame (fun _ q => .inl (local_in hs (by decide : 3544 + 24 ≤ 3648) q))
  have he {p : BitVec 64} (h : InRange (loc m0 3544) 24 p) :
      InRange (loc m0 3544) 24 p ∨ InRange (stackBelow m firstClaimStack) firstClaimStack p ∨
        InAny (outputs m0) p := Or.inl h
  have hseg := local_bytes_keep hpre hc.body
    (hr := by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hc.segmentSize]; native_decide)
    (r := 80) (o := 3544) (n := 24) (N := firstClaimStack) (by native_decide) hN
    (.inl (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hc.segmentSize]; native_decide)) hc.segmentAt hsame
    (fun _ h => he h)
  have hout := local_ew_keep hpre hc.body (by decide : 32 + 24 ≤ 3648) (by decide : 3544 + 24 ≤ 3648)
    hN (.inl (by native_decide)) hc.outAt hsame (fun _ h => he h)
  have hinp := local_ew_keep hpre hc.body (by decide : 56 + 24 ≤ 3648) (by decide : 3544 + 24 ≤ 3648)
    hN (.inl (by native_decide)) hc.inputAt hsame (fun _ h => he h)
  have hcomm := committed_copy hm' e10 hc.scalar
  have h0 : st.data.regs.X0.toBitVec = loc m0 1248 := framePtr hm' (r := .X0) rfl
  have h1 : st.data.regs.X1.toBitVec = instA m0 := (hm'.regs .X1 _ rfl).trans (congrArg UInt64.toBitVec hc.regs.x22)
  have h2 : st.data.regs.X2.toNat = inst.size :=
    (congrArg BitVec.toNat ((hm'.regs .X2 _ rfl).trans (congrArg UInt64.toBitVec hc.regs.x21))).trans hlen.symm
  have h3 : st.data.regs.X3.toBitVec = loc m0 80 := framePtr hm' (r := .X3) rfl
  have h4 : st.data.regs.X4.toBitVec = owAddr m0 := by
    have he := hm'.regs .X4 _ rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at he
    rw [show m.regs.getXReg .X19 = _ from hc.regs.x19] at he
    have h26 : (m.regs.getXReg .X26).toBitVec = BitVec.ofNat 64 wordWeightsOff := by
      apply BitVec.eq_of_toNat_eq
      rw [UInt64.toNat_toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by native_decide)]
      exact hc.x26
    rwa [h26] at he
  have h5 : st.data.regs.X5.toBitVec = loc m0 32 := framePtr hm' (r := .X5) rfl
  have h6 : st.data.regs.X6.toBitVec = loc m0 3544 := framePtr hm' (r := .X6) rfl
  have h7 : firstWeights st.data = scA m0 := (hm'.regs .X7 _ rfl).trans (congrArg UInt64.toBitVec hc.regs.x19)
  have hret : st.data.regs.X23.toBitVec = loc m0 1248 := framePtr hm' (r := .X23) rfl
  simp only [PcOk, Nat.add_assoc, b10_next] at hpc
  refine hb.leafIn hs.2.1 (N' := firstClaimStack) (lo := 1248) (n := 8 + claimBytes) hN
    (by native_decide) keep_cs (by native_decide) (fun _ q ↦ body_outside hs ha q) (hfirst segment ow) hpc ?_ ?_ ?_
  · unfold FirstClaimPre
    rw [h0, h1, h2, h3, h4, h7, h5, h6]
    refine ⟨body_stack hs hb hN, ?_, rfl, hmin, hmax, ?_, hc.segmentSize, hseg,
      rows.outputSize, rows.outputsAt, commit_first_areas hpre hb⟩
    · intro i hi
      exact (body_read hs ha hb (r := outputWindowsRegion) (by simp [inputs]) i hi).trans (hwin i hi)
    · exact NativeRustcVm.Tables.EWsAt.of_same hi
        (body_read hs ha hb (r := ewsRegion (instA m0) inst.size) (by simp [inputs])) (by simp [ewsRegion])
  · intro z ⟨_, _, _, hw, hsv⟩
    unfold Writes at hw
    rw [h0, h7] at hw
    refine ⟨NativeRustcVm.SameOutside.mono hw (fun p hh ↦ ?_), hsv⟩
    simp only [NativeRustcVm.inAny_cons_iff, NativeRustcVm.inAny_nil, or_false,
      NativeRustcVm.Region.Holds, stackRegion] at hh
    exact hh.elim Or.inl (fun h => h.elim (fun h => .inr (.inl h))
      (fun h => .inr (.inr ⟨⟨scA m0, scratchBytes⟩, by simp [outputs],
        Nat.lt_of_lt_of_le h (show weightsBytes ≤ scratchBytes from by native_decide)⟩)))
  · intro mf hbf ⟨htag, hclaim, hweights, hwr, hsv⟩ hcs
    have hout' : firstOutputValue st.data = output := by
      unfold firstOutputValue
      rw [h5, NativeRustcVm.ewOf_of_ewAt hout]
    have hcomm' : firstCommitted st.data = committed := by
      unfold firstCommitted
      rw [h6, NativeRustcVm.ewOf_of_ewAt hcomm]
    rw [h0] at htag hclaim
    rw [hout', hcomm', h7] at hweights
    rw [hout', hcomm', show off (loc m0 1248) 8 = loc m0 1256 from NativeRustcVm.addr_add_add ..] at hclaim
    have hsame' : SameOutside st.data.dmem mf.dmem (fun p => InRange (stackBelow st.data firstClaimStack) firstClaimStack p ∨
        InRange (loc m0 1248) (8 + claimBytes) p ∨ InRange (scA m0) weightsBytes p) := by
      unfold Writes at hwr
      rw [h0, h7] at hwr
      refine NativeRustcVm.SameOutside.mono hwr fun p hh ↦ ?_
      simpa only [NativeRustcVm.inAny_cons_iff, NativeRustcVm.inAny_nil, or_false,
        NativeRustcVm.Region.Holds, stackRegion, inRange_eq] using hh
    have hk := keep_after_first hpre hts rows.inputsAt rows.inputSize hsv.2.2 hsame'
      (fun _ h => h.elim (fun h => .inl (callee_in hs hb hN h)) (fun h =>
        h.elim (fun h => .inl (local_in hs (by decide : 1248 + (8 + claimBytes) ≤ 3648) h)) Or.inr))
    have he' : ∀ p, InRange (stackBelow st.data firstClaimStack) firstClaimStack p ∨
        InRange (loc m0 1248) (8 + claimBytes) p ∨ InRange (scA m0) weightsBytes p →
        InRange (loc m0 1248) (8 + claimBytes) p ∨
        InRange (stackBelow st.data firstClaimStack) firstClaimStack p ∨ InAny (outputs m0) p := by
      rintro p (q | q | q)
      · exact .inr (.inl q)
      · exact .inl q
      · exact .inr (.inr ⟨⟨scA m0, scratchBytes⟩, by simp [outputs],
          Nat.lt_of_lt_of_le q (show weightsBytes ≤ scratchBytes from by native_decide)⟩)
    have hi' := local_ew_keep hpre hb (by decide : 56 + 24 ≤ 3648) (by decide : 1248 + (8 + claimBytes) ≤ 3648)
      hN (.inl (by native_decide)) hinp hsame' he'
    have hc' := local_ew_keep hpre hb (by decide : 3544 + 24 ≤ 3648) (by decide : 1248 + (8 + claimBytes) ≤ 3648)
      hN (.inr (by native_decide)) hcomm hsame' he'
    have hwff := body_wf hs hbf
    have hmf := body_match hs hbf
    refine exec_then (b11_in_code.trans hp.1 (by simp [b11])) e11 hwff hmf fun br hmb hpb ↦ ?_
    have hbody := body_step hs hbf hwff hmb rfl rfl (by native_decide)
    have hd := hmb.dmem_eq hwff rfl
    have hflag : SBool.eval (bodyEnv m0 mf) (.not (.bit .W32 (.load 0 1248 4) 0)) = false := by
      have hl := NativeRustcVmArm.Transcript.load4_of_tag (env := bodyEnv m0 mf) (r := 0) (o := 1248)
        (Or.inr rfl) htag
      change (!(low .W32 ((bodyEnv m0 mf).load 0 1248 4)).getLsbD 0) = false
      rw [hl]; rfl
    simp only [PcOk, hflag, Bool.false_eq_true, ite_false, Nat.add_assoc, b11_next] at hpb
    have r19 := (Match.reg_eq hmf hmb (r := .X19) rfl rfl).trans ((hcs .X19 rfl).trans
      ((Match.reg_eq hm hm' (r := .X19) rfl rfl).trans hc.regs.x19))
    have r20 := (Match.reg_eq hmf hmb (r := .X20) rfl rfl).trans ((hcs .X20 rfl).trans
      ((Match.reg_eq hm hm' (r := .X20) rfl rfl).trans hc.regs.x20))
    have r21 := (Match.reg_eq hmf hmb (r := .X21) rfl rfl).trans ((hcs .X21 rfl).trans
      ((Match.reg_eq hm hm' (r := .X21) rfl rfl).trans hc.regs.x21))
    have r22 := (Match.reg_eq hmf hmb (r := .X22) rfl rfl).trans ((hcs .X22 rfl).trans
      ((Match.reg_eq hm hm' (r := .X22) rfl rfl).trans hc.regs.x22))
    have r25 := (Match.reg_eq hmf hmb (r := .X25) rfl rfl).trans ((hcs .X25 rfl).trans
      ((Match.reg_eq hm hm' (r := .X25) rfl rfl).trans hc.regs.x25))
    have r23 := (congrArg UInt64.toBitVec ((Match.reg_eq hmf hmb (r := .X23) rfl rfl).trans
      (hcs .X23 rfl))).trans hret
    have hsize : (keccakFirstClaim inst segment (keccakOutputWeights ow, output) committed).point.size =
        inst.size - 4 + 1 := by
      simp [keccakFirstClaim, Array.size_extract, hc.segmentSize]
      rfl
    obtain ⟨d, pc⟩ := br
    have he : pc = Host.addrOf (k + b12Offset) := hpb
    subst pc
    exact cont d _ ⟨hbody, ⟨r19,r20,r21,r22,r25⟩, by rw [hd]; exact hk.1,
      by rw [hd]; exact hclaim, by rw [hd]; exact hweights, by rw [hd]; exact hk.2,
      rows.inputSize, hsize, by rw [hd]; exact hi', by rw [hd]; exact hc', r23⟩ hc.run

/-- From the word dots to either rejection or the unrolled layers' first claim. -/
theorem runCommit (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0)
    (hsamp : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    (hread : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (hfirst : ∀ segment ow, Spec (Labels.label NativeRustcVmArm.Vm.FirstClaim.entryLabel)
      (FirstClaimPre inst segment ow) (FirstClaimPost inst segment ow))
    (dots : AfterDots a s inst values m0 m sj ow iw output input)
    (cont : ∀ m' sk first committed, BeforeCopies a inst m0 m' sk first iw input committed →
      CommitRun s inst values m0 sk first iw input committed →
      Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m', Host.addrOf (k + b12Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m, Host.addrOf (k + b7Offset)⟩ :=
  runSegment hp hpre hsamp dots fun _ _ _ hseg ↦
    runReadCommit hp hpre hread hseg fun _ sk c hc ↦
      runFirstCommit hp hpre hfirst hc fun m' first hfirst hrun ↦ cont m' sk first c hfirst hrun

end
end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
