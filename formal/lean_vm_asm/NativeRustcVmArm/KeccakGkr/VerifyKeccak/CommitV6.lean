module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.CommitV6Sample
public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.CommitV6Areas

/-! Produce the initial GKR claim, leaving its payload ready for the copies. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVmArm.Bus NativeRustcVmArm.Bus.Gkr
open NativeRustcVm.Transcript NativeRustcVm.Layout NativeVm.Model
open LeanVM.Protocol.Verifier (keccakInputWords)
open NativeRustcVm (Region InAny EWsAt)
open NativeRustcVm.KeccakGkr (weightsBytes claimBytes scratchBytes wordEqOff)

public section

variable [Host] {k : Nat} {m0 m : MachineData} {a : Region} {s sj : TState} {inst values ow iw : Array EW}
  {output input committed : EW}

private theorem first_keep (h : VerifyKeccakPre a s inst values m0) {m' : MachineData}
    (hb : Body m0 m) (hkept : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m firstClaimStack) firstClaimStack q ∨
      (InRange (loc m0 936) (8 + claimBytes) q ∨ InRange (scA m0) weightsBytes q)))
    (hts : TStateAt m.dmem (tA m0) a sj) (hi : EWsAt m.dmem (iwAddr m0) iw.toList)
    (hn : iw.size = keccakInputWords) :
    TStateAt m'.dmem (tA m0) a sj ∧ EWsAt m'.dmem (iwAddr m0) iw.toList := by
  have ha := mainAreas h
  have c := commit_ctx h
  have hc : 2576 + firstClaimStack ≤ verifyKeccakStack := by decide
  have hw : (⟨scA m0, scratchBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have hap : a ∈ inputs a inst values m0 := by simp [inputs]
  have hsc : NoWrap (scA m0) scratchBytes := (Areas.ok ha (.inl hw)).2
  have ht := Areas.apart_ws ha (i := 1) (j := 0) (by simp [outputs]) (by simp [outputs]) (by decide)
  have hsa := Areas.apart_rs ha hw hap
  have hfull {q : BitVec 64} (h : InRange (scA m0) weightsBytes q) : InRange (scA m0) scratchBytes q := by
    have hl : weightsBytes ≤ scratchBytes := by decide
    exact Nat.lt_of_lt_of_le h hl
  refine ⟨hts.frame hkept (fun q hq ↦ ?_) hs, ?_⟩
  · rcases hq with hq | hq | hq
    · have hq' := c.inRange_stack (commit_at h hb) hc hq
      exact ⟨NativeRustcVm.Apart.not_inRange c.tok.1.symm (noWrap_stackBelow h.1) c.fp.1.2 hq',
        NativeRustcVm.Apart.not_inRange c.tok.2.1.symm (noWrap_stackBelow h.1) c.fp.2.1.2 hq'⟩
    · exact frame_not_tstate c (NativeRustcVm.InRange.of_sub hq c.noWrap_fr (by decide))
    · exact ⟨NativeRustcVm.Apart.not_inRange ht hsc c.fp.1.2 (hfull hq),
        NativeRustcVm.Apart.not_inRange hsa hsc c.fp.2.1.2 (hfull hq)⟩
  · refine NativeRustcVm.BytesAt.of_sameOutside hi hs fun i hi' hq ↦ ?_
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hn] at hi'
    have hlim : 143104 + 16 * keccakInputWords ≤ scratchBytes := by decide
    change (scA m0).toNat + scratchBytes ≤ 2 ^ 64 at hsc
    have hp : InRange (scA m0) scratchBytes (iwAddr m0 + BitVec.ofNat 64 i) := by
      change InRange _ _ (scA m0 + BitVec.ofNat 64 143104 + BitVec.ofNat 64 i)
      rw [NativeRustcVm.addr_add_add]
      exact NativeRustcVm.inRange_add (by omega) (by decide)
    rcases hq with hq | hq | hq
    · exact NativeRustcVm.Apart.not_inRange (Areas.apart_stack ha hw) hsc (noWrap_stackBelow h.1) hp
        (c.inRange_stack (commit_at h hb) hc hq)
    · exact NativeRustcVm.Apart.not_inRange (Areas.apart_stack ha hw) hsc (noWrap_stackBelow h.1) hp
        (c.inRange_frame (NativeRustcVm.InRange.of_sub hq c.noWrap_fr (by decide)))
    · change InRange _ _ (scA m0 + BitVec.ofNat 64 143104 + BitVec.ofNat 64 i) at hq
      rw [NativeRustcVm.addr_add_add] at hq
      exact KeccakGkr.slot_not_local (Nat.le_trans (by decide : weightsBytes ≤ 143104) (Nat.le_add_right _ _))
        (by omega) hq

private theorem runFirstCommit (hp : Placed code k) (h : VerifyKeccakPre a s inst values m0)
    {segment : Array EW}
    (hfirst : ∀ segment ow, Spec (Labels.label NativeRustcVmArm.Vm.FirstClaim.entryLabel)
      (FirstClaimPre inst segment ow) (FirstClaimPost inst segment ow))
    (hc : AtCommitted a s inst values m0 m sj ow iw segment output input committed)
    (cont : ∀ m' sk first committed, BeforeCopies a inst m0 m' sk first iw input committed →
      CommitRun s inst values m0 sk first iw input committed →
      Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m', Host.addrOf (k + b16Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m, Host.addrOf (k + b14Offset)⟩ := by
  have ha := mainAreas h
  have c := commit_ctx h
  have hwf := body_wf h.1 ha hc.body
  have hm := body_match h.1 hc.body
  have he := KeccakGkr.load_ew (env := bodyEnv m0 m) (r := 0) (o := 944) hc.scalar
  refine exec_then (b14_in_code.trans hp.1 (by simp [b14])) e14 hwf hm fun st hm' hpc ↦ ?_
  have hb := body_step h.1 hc.body hwf hm' rfl (by decide)
  have h0 : st.data.regs.X0.toBitVec = loc m0 936 := commit_ptr hm' (r := .X0) (o := 936) rfl
  have h1 : st.data.regs.X1 = m0.regs.X2 := (reg_of hm' (r := .X1) (r' := .X21) rfl).trans hc.regs.x21
  have h2 : st.data.regs.X2 = m0.regs.X3 := (reg_of hm' (r := .X2) (r' := .X20) rfl).trans hc.regs.x20
  have h3 : st.data.regs.X3.toBitVec = loc m0 152 := commit_ptr hm' (r := .X3) (o := 152) rfl
  have h4 : st.data.regs.X4.toBitVec = owAddr m0 := by
    rw [show st.data.regs.X4 = st.data.regs.getXReg .X4 from rfl, hm'.regs .X4 _ rfl]
    change BinOp.add.apply .W64 m.regs.X19.toBitVec m.regs.X27.toBitVec = _
    have hoff : m.regs.X27.toBitVec = 142336#64 := congrArg UInt64.toBitVec hc.regs.x27
    rw [hc.regs.x19, hoff]
    simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64]
  have h5 : st.data.regs.X5 = output.c0 := (reg_of hm' (r := .X5) (r' := .X29) rfl).trans hc.regs.x29
  have h6 : st.data.regs.X6 = output.c1 := (reg_of hm' (r := .X6) (r' := .X28) rfl).trans hc.regs.x28
  have h7 : st.data.regs.X7 = committed.c0 := UInt64.toBitVec_inj.mp ((hm'.regs .X7 _ rfl).trans he.1)
  have h8 : st.data.regs.X28 = committed.c1 := UInt64.toBitVec_inj.mp ((hm'.regs .X28 _ rfl).trans he.2)
  have h26 : st.data.regs.X26 = committed.c0 := UInt64.toBitVec_inj.mp ((hm'.regs .X26 _ rfl).trans he.1)
  have h27 : st.data.regs.X27.toBitVec = loc m0 936 := commit_ptr hm' (r := .X27) (o := 936) rfl
  have hs0 : NativeRustcVm.WordAt st.data.dmem (loc m0 0) committed.c1 := by
    have hh := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm' (r := 0) (o := 0)
      (v := .load 0 952 8) rfl (by decide) (by decide)
    simpa only [Sym.eval, he.2, UInt64.ofBitVec_toBitVec] using hh
  have hs8 : NativeRustcVm.WordAt st.data.dmem (loc m0 8) m0.regs.X6 := by
    have hh := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm' (r := 0) (o := 8)
      (v := .reg .X19) rfl (by decide) (by decide)
    have hw : NativeRustcVm.WordAt st.data.dmem (base m0 2576 + 8#64) (m.regs.getXReg .X19) := by
      simpa only [Sym.eval, Env.ofMachine_regs, UInt64.ofBitVec_toBitVec] using hh
    change NativeRustcVm.WordAt st.data.dmem (loc m0 8) m.regs.X19 at hw
    exact hc.regs.x19 ▸ hw
  have hout : firstWeights st.data = scA m0 := by
    unfold firstWeights
    rw [hb.sp, NativeRustcVm.wordOf_of_wordAt hs8]
  have hcomm : firstCommitted st.data = committed := by
    unfold firstCommitted
    rw [h7, hb.sp, ← show loc m0 0 = base m0 2576 from NativeRustcVm.addr_add_zero _,
      NativeRustcVm.wordOf_of_wordAt hs0]
  have hsame := block_same hwf hm' (by decide)
  have rows := hc.rows.frame h hsame
  have hts := hc.ts.frame (hm'.kept hwf) (fun _ hh ↦ frame_not_tstate c hh) hsame
  have hseg : EWsAt st.data.dmem (loc m0 152) segment.toList := by
    refine NativeRustcVm.BytesAt.of_sameOutside hc.segmentAt (hm'.sameOutside hwf) fun i hi hh ↦ ?_
    have hp := Written.inRange_le (r := 0) (sz := 2584) (L := 16) rfl (hwf.noWrap 0 _ _ rfl)
      (by decide) (by decide) hh
    change InRange _ _ (base m0 2576 + BitVec.ofNat 64 152 + BitVec.ofNat 64 i) at hp
    rw [NativeRustcVm.addr_add_add] at hp
    have hlen : (segment.toList.flatMap NativeRustcVm.ewBytes).length = 16 := by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hc.segmentSize]; decide
    rw [hlen] at hi
    exact KeccakGkr.slot_not_local (by omega) (by omega) hp
  have hsz : inst.size = m0.regs.X3.toNat ∧ 4 ≤ inst.size ∧ inst.size ≤ 30 := by
    obtain ⟨_, _, _, _, _, _, _, hsize, _, hmin, hmax, _⟩ := h
    exact ⟨hsize, hmin, hmax⟩
  have hle : 2576 + firstClaimStack ≤ verifyKeccakStack := by decide
  simp only [PcOk, Nat.add_assoc, b14_next] at hpc
  refine Fr.callLocal (o := 936) (n := 8 + claimBytes)
    (X := fun q ↦ InRange (loc m0 936) (8 + claimBytes) q ∨ InRange (scA m0) weightsBytes q)
    hb c.spN hle (by simp) (by decide) (by decide) (fun _ q ↦ body_outside h.1 ha q)
    (fun q hq ↦ hq.elim Or.inr fun hs ↦ .inl ⟨⟨scA m0, scratchBytes⟩, by simp [outputs],
      Nat.lt_of_lt_of_le hs (by decide : weightsBytes ≤ scratchBytes)⟩) (hfirst segment ow) hpc ?_ ?_ ?_
  · unfold FirstClaimPre
    rw [h0, h1, h2, h3, h4, hout, hb.sp]
    refine ⟨c.stackOk (commit_at h hb) hle, ?_, hsz.1, hsz.2.1, hsz.2.2, ?_, hc.segmentSize,
      hseg, rows.outputSize, rows.outputsAt, ?_⟩
    · have hwin : OutputWindowsAt m0 := h.2.2.2.2.1
      intro i hi
      exact (body_read h.1 ha hb (r := outputWindowsRegion) (by simp [inputs]) i hi).trans (hwin i hi)
    · have hi : EWsAt m0.dmem (instA m0) inst.toList := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hi, _⟩ := h
        exact hi
      refine fun i hi' ↦ ?_
      have hn := body_read h.1 ha hb (r := ewsRegion (instA m0) inst.size) (by simp [inputs])
      exact (hn i (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList] at hi'; exact hi')).trans (hi i hi')
    · simpa only [firstWriteRegions, firstReadRegions, NativeRustcVm.addr_add_zero] using commit_first_areas h hb
  · intro d q
    obtain ⟨_, _, _, hs, hsv⟩ := q
    rw [h0, hout] at hs
    exact ⟨NativeRustcVm.SameOutside.mono hs fun p hp ↦ by
      simp only [NativeRustcVm.inAny_cons_iff, NativeRustcVm.inAny_nil, or_false,
        NativeRustcVm.Region.Holds, stackRegion] at hp
      exact hp, hsv⟩
  · intro mf hbf hq hcs hs
    obtain ⟨htag, hclaim, hweights, _, hsv⟩ := hq
    rw [h0] at htag hclaim
    rw [h5, h6, hcomm, hout] at hweights
    rw [h5, h6, hcomm] at hclaim
    have hv : (⟨output.c0, output.c1⟩ : EW) = output := by cases output; rfl
    rw [hv] at hclaim hweights
    have hk := first_keep h hb hsv.2.2 hs hts rows.inputsAt rows.inputSize
    have hl : off (loc m0 936) 8 = loc m0 944 := NativeRustcVm.addr_add_add _ _ _
    rw [hl] at hclaim
    have hr : LayerRegs m0 mf inst input committed := by
      exact ⟨(hcs .X19 rfl).trans ((reg_of hm' (r := .X19) (r' := .X19) rfl).trans hc.regs.x19),
        (hcs .X20 rfl).trans ((reg_of hm' (r := .X20) (r' := .X20) rfl).trans hc.regs.x20),
        (hcs .X21 rfl).trans ((reg_of hm' (r := .X21) (r' := .X21) rfl).trans hc.regs.x21),
        (hcs .X22 rfl).trans ((reg_of hm' (r := .X22) (r' := .X22) rfl).trans hc.regs.x22),
        (hcs .X23 rfl).trans ((reg_of hm' (r := .X23) (r' := .X23) rfl).trans hc.regs.x23),
        (hcs .X24 rfl).trans ((reg_of hm' (r := .X24) (r' := .X24) rfl).trans hc.regs.x24),
        (hcs .X25 rfl).trans ((reg_of hm' (r := .X25) (r' := .X25) rfl).trans hc.regs.x25),
        (hcs .X26 rfl).trans h26, (congrArg UInt64.toBitVec (hcs .X27 rfl)).trans h27,
        (hcs .X28 rfl).trans h8⟩
    have hwf' := body_wf h.1 ha hbf
    have hmf := body_match h.1 hbf
    refine exec_then (b15_in_code.trans hp.1 (by simp [b15])) e15 hwf' hmf fun br hmb hpb ↦ ?_
    have hb' := body_step h.1 hbf hwf' hmb rfl (by decide)
    have hd' : br.data.dmem = mf.dmem := hmb.dmem_eq hwf' rfl
    have hf : SBool.eval (bodyEnv m0 mf) (.not (.bit .W32 (.load 0 936 4) 0)) = false := by
      have hl := NativeRustcVmArm.Transcript.load4_of_tag (env := bodyEnv m0 mf) (r := 0) (o := 936)
        (Or.inr rfl) htag
      change (!(low .W32 ((bodyEnv m0 mf).load 0 936 4)).getLsbD 0) = false
      rw [hl]; rfl
    have hp' := (pc_of_cond hpb).2 hf
    rw [Nat.add_assoc, b15_next] at hp'
    refine at_pc hp' (cont br.data sj _ committed ⟨hb', hr.mono (regs_kept hmf hmb (by decide)),
      hd' ▸ hk.1, hd' ▸ hclaim, hd' ▸ hweights, hd' ▸ hk.2, rows.inputSize,
      commit_point_size hc.segmentSize _ _⟩ hc.run)

/-- From the two batched dot products to either rejection or the unrolled layers' first claim. -/
theorem runCommit (hp : Placed code k) (h : VerifyKeccakPre a s inst values m0)
    (hbit : Spec (Labels.label NativeRustcVmArm.Vm.BitLength.entryLabel) BitLengthPre BitLengthPost)
    (hgr : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    (hsamp : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    (hread : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (hfirst : ∀ segment ow, Spec (Labels.label NativeRustcVmArm.Vm.FirstClaim.entryLabel)
      (FirstClaimPre inst segment ow) (FirstClaimPost inst segment ow))
    (dots : AfterDots a s inst values m0 m sj ow iw output input)
    (cont : ∀ m' sk first committed, BeforeCopies a inst m0 m' sk first iw input committed →
      CommitRun s inst values m0 sk first iw input committed →
      Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m', Host.addrOf (k + b16Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m, Host.addrOf (k + b8Offset)⟩ :=
  runCommitPrefix hp h hbit hgr hsamp hread dots fun _ _ _ _ hc ↦ runFirstCommit hp h hfirst hc cont

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
