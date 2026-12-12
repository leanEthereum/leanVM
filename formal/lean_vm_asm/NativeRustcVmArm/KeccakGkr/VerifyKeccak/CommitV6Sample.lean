module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.CommitV6Read

/-! The zero-bit grind and the single segment challenge. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVmArm.Bus NativeRustcVmArm.Bus.Gkr
open NativeRustcVm.Transcript NativeVm.Model
open LeanVM.Protocol.Verifier (keccakSegmentBits)
open NativeRustcVm (Region InAny EWsAt)

public section

variable [Host] {k : Nat} {m0 m : MachineData} {a : Region} {s sj : TState} {inst values ow iw : Array EW}
  {output input : EW}

private theorem runSegment (hp : Placed code k) (h : VerifyKeccakPre a s inst values m0)
    (hsamp : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    (hread : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (hb : Body m0 m) (regs : CommitRegs m0 m output input) (rows : CommitRows m0 m ow iw)
    (hts : TStateAt m.dmem (tA m0) a sj)
    (hrun : (verifyKeccakWords m0.regs.X1.toNat inst values).run s =
      (verifyKeccak inst.size inst (keccakOutputWeights ow, output) (iw, input)).run sj)
    (cont : ∀ m' sk segment committed, AtCommitted a s inst values m0 m' sk ow iw segment output input committed →
      Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m', Host.addrOf (k + b14Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m, Host.addrOf (k + b11Offset)⟩ := by
  have c := commit_ctx h
  have ha := mainAreas h
  have hwf := body_wf h.1 ha hb
  have hm := body_match h.1 hb
  refine exec_then (b11_in_code.trans hp.1 (by simp [b11])) e11 hwf hm fun st hm' hpc ↦ ?_
  have hb' := body_step h.1 hb hwf hm' rfl (by decide)
  have hs := block_same hwf hm' (by decide)
  have hts' : TStateAt st.data.dmem (tA m0) a sj :=
    hts.frame (hm'.kept hwf) (fun _ q ↦ frame_not_tstate c q) hs
  have h0 : st.data.regs.X0 = m0.regs.X0 := (reg_of hm' (r := .X0) (r' := .X22) rfl).trans regs.x22
  have h1 : st.data.regs.X1.toBitVec = loc m0 152 := commit_ptr hm' (r := .X1) (o := 152) rfl
  have h2 : st.data.regs.X2.toNat = 1 := congrArg BitVec.toNat (reg_lit hm' (r := .X2) (n := 1) rfl)
  have hle : 2576 + sampleChallengesStack ≤ verifyKeccakStack := by decide
  have hat := commit_at h hb'
  simp only [PcOk, Nat.add_assoc, b11_next] at hpc
  refine Fr.callLocal (o := 152) (n := 16) (X := fun q ↦ InRange (loc m0 152) 16 q ∨ InRange (tA m0) tstateBytes q)
    hb' c.spN hle (by simp) (by decide) (by decide) (fun _ q ↦ body_outside h.1 ha q)
    (fun q hq ↦ hq.elim Or.inr fun ht ↦ .inl (commit_tout m0 ht)) (hsamp a sj) hpc ?_ ?_ ?_
  · unfold SampleChallengesPre
    rw [h0, h1, h2]
    exact ⟨c.stackOk hat hle, c.rcAt hat hle, hts', c.tstateOk hat hle, c.outOk hat hle (by decide)⟩
  · intro d q
    obtain ⟨_, hs, hsv⟩ := q
    rw [h0, h1, h2] at hs
    exact ⟨NativeRustcVm.SameOutside.mono hs fun _ hh ↦
      hh.elim (fun hq ↦ .inr (.inl hq)) (fun hq ↦ hq.elim (fun ht ↦ .inr (.inr ht)) Or.inl), hsv⟩
  · intro ms hbs hq hcs hsame
    obtain ⟨⟨segment, sk, hrun', hseg, hsk⟩, _, _⟩ := hq
    have hb1 : keccakSegmentBits = 1 := by decide
    rw [h2, ← hb1] at hrun'
    rw [h1] at hseg
    rw [h0] at hsk
    have hrows := (rows.frame h hs).keep h hsame fun _ hh ↦ commit_local_or_ts h hb' hle (by decide) hh
    have hregs := (regs.mono (commit_kept hm hm' (by decide))).mono fun r hr ↦ hcs r (commit_regs_callee r hr)
    exact runReadCommit hp h hread hbs hregs hrows hsk hseg (sampleChallenges_size hrun')
      (hrun.trans (commit_model hrun')) (fun m' ss v hc ↦ cont m' ss segment v hc)

/-- `bit_length(0)` selects a zero-bit grind, so the sole branch before sampling always falls through. -/
theorem runCommitPrefix (hp : Placed code k) (h : VerifyKeccakPre a s inst values m0)
    (hbit : Spec (Labels.label NativeRustcVmArm.Vm.BitLength.entryLabel) BitLengthPre BitLengthPost)
    (hgr : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    (hsamp : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    (hread : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (dots : AfterDots a s inst values m0 m sj ow iw output input)
    (cont : ∀ m' sk segment committed, AtCommitted a s inst values m0 m' sk ow iw segment output input committed →
      Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m', Host.addrOf (k + b14Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m, Host.addrOf (k + b8Offset)⟩ := by
  have c := commit_ctx h
  have ha := mainAreas h
  have hwf := body_wf h.1 ha dots.body
  have hm := body_match h.1 dots.body
  refine exec_then (b8_in_code.trans hp.1 (by simp [b8])) e8 hwf hm fun st hm' hpc ↦ ?_
  have hb := body_step h.1 dots.body hwf hm' rfl (by decide)
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf rfl
  have h0 : st.data.regs.X0.toNat = 0 := congrArg BitVec.toNat (reg_lit hm' (r := .X0) (n := 0) rfl)
  have ha8 := commit_at h hb
  have hregs : CommitRegs m0 st.data output input :=
    ⟨(reg_of hm' (r := .X19) (r' := .X19) rfl).trans dots.x19,
      (reg_of hm' (r := .X20) (r' := .X20) rfl).trans dots.x20,
      (reg_of hm' (r := .X21) (r' := .X21) rfl).trans dots.x21,
      (reg_of hm' (r := .X22) (r' := .X22) rfl).trans dots.x22,
      (reg_of hm' (r := .X23) (r' := .X23) rfl).trans dots.x23,
      (reg_of hm' (r := .X24) (r' := .X0) rfl).trans dots.x0,
      (reg_of hm' (r := .X25) (r' := .X1) rfl).trans dots.x1,
      (reg_of hm' (r := .X27) (r' := .X27) rfl).trans dots.x27,
      (reg_of hm' (r := .X28) (r' := .X28) rfl).trans dots.x28,
      (reg_of hm' (r := .X29) (r' := .X29) rfl).trans dots.x29⟩
  have hle : 2576 + bitLengthStack ≤ verifyKeccakStack := by decide
  simp only [PcOk, Nat.add_assoc, b8_next] at hpc
  refine Fr.callSpec hb c.spN hle (by simp) slots_fit (fun _ q ↦ body_outside h.1 ha q) hbit hpc trivial
    (fun _ q ↦ ⟨NativeRustcVm.SameOutside.mono q.2.1 fun _ hq ↦ .inl hq, q.2.2⟩) ?_
  intro mb hbb hq hcs
  have hz : mb.regs.X0 = 0 := by
    have hnat := hq.1
    rw [h0] at hnat
    exact UInt64.toNat_inj.mp hnat
  have regs := hregs.mono fun r hr ↦ hcs r (commit_regs_callee r hr)
  have rows : CommitRows m0 st.data ow iw :=
    ⟨hd ▸ dots.outputsAt, dots.outputSize, hd ▸ dots.inputsAt, dots.inputSize⟩
  have rows := rows.keep h hq.2.1 (fun _ hq ↦ .inl (c.inRange_stack ha8 hle hq))
  have ht8 : TStateAt st.data.dmem (tA m0) a sj := hd ▸ dots.ts
  have hts : TStateAt mb.dmem (tA m0) a sj := ht8.frame hq.2.2.2.2
    (fun _ hh ↦ ⟨Tables.not_callee (noWrap_stackBelow (c.stackOk ha8 hle)) c.fp.1.2 (c.tstateOk ha8 hle).1 hh,
      Tables.not_callee (noWrap_stackBelow (c.stackOk ha8 hle)) c.fp.2.1.2 (c.tstateOk ha8 hle).2.1 hh⟩) hq.2.1
  have hwf9 := body_wf h.1 ha hbb
  have hm9 := body_match h.1 hbb
  refine exec_then (b9_in_code.trans hp.1 (by simp [b9])) e9 hwf9 hm9 fun stg hmg hpg ↦ ?_
  have hbg := body_step h.1 hbb hwf9 hmg rfl (by decide)
  have hdg : stg.data.dmem = mb.dmem := hmg.dmem_eq hwf9 rfl
  have h0g : stg.data.regs.X0 = m0.regs.X0 := (reg_of hmg (r := .X0) (r' := .X22) rfl).trans regs.x22
  have h1g : grindBits stg.data = 0 := by
    change (stg.data.regs.getXReg .X1).toBitVec.toNat % 2 ^ 32 = _
    rw [hmg.regs .X1 _ rfl]
    change (if CmpOp.ult.apply .W32 mb.regs.X0.toBitVec (BitVec.ofNat 64 3) then BitVec.ofNat 64 0
      else BinOp.sub.apply .W32 mb.regs.X0.toBitVec (BitVec.ofNat 64 3)).toNat % 2 ^ 32 = 0
    rw [hz]; rfl
  have hag := commit_at h hbg
  have hleg : 2576 + grindStack ≤ verifyKeccakStack := by decide
  simp only [PcOk, Nat.add_assoc, b9_next] at hpg
  refine Fr.callSpec hbg c.spN hleg (by simp) slots_fit (fun _ q ↦ body_outside h.1 ha q) (hgr a sj) hpg ?_ ?_ ?_
  · unfold GrindPre
    rw [h0g, h1g, hdg]
    exact ⟨c.stackOk hag hleg, c.rcAt hag hleg, hts, c.tstateOk hag hleg, by decide⟩
  · intro d q
    obtain ⟨_, _, hs, hsv⟩ := q
    rw [h0g] at hs
    exact ⟨NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.elim (fun ht ↦ .inr (commit_tout m0 ht)) Or.inl, hsv⟩
  · intro mg hbg' hq hcs'
    obtain ⟨hflag, hnext, hs, _⟩ := hq
    rw [h1g, grind_zero_run sj] at hflag hnext
    rw [h0g] at hnext hs
    have htg := hnext () sj rfl
    have regs := (regs.mono (commit_kept hm9 hmg (by decide))).mono fun r hr ↦ hcs' r (commit_regs_callee r hr)
    rw [hdg] at hs
    have rows := rows.keep h hs fun _ hq ↦ hq.elim Or.inr fun hq ↦ .inl (c.inRange_stack hag hleg hq)
    have hmr := body_regs_match mg
    refine exec_then (b10_in_code.trans hp.1 (by simp [b10])) e10 (Env.wf_nil _) hmr fun br hmb hpb ↦ ?_
    have hb' := hbg'.ofBlock hmr hmb (Env.wf_nil _) rfl rfl rfl (by simp)
    have hd' : br.data.dmem = mg.dmem := hmb.dmem_eq (Env.wf_nil _) rfl
    have hf : SBool.eval (Env.ofMachine mg []) (.cmp .eq .W32 (.reg .X0) (.lit 0)) = false := by
      change CmpOp.eq.apply .W32 mg.regs.X0.toBitVec (BitVec.ofNat 64 0) = false
      rw [hflag]; rfl
    have hpass := (pc_of_cond hpb).2 hf
    rw [Nat.add_assoc, b10_next] at hpass
    exact at_pc hpass (runSegment hp h hsamp hread hb' (regs.mono (commit_kept hmr hmb (by decide)))
      ⟨hd' ▸ rows.outputsAt, rows.outputSize, hd' ▸ rows.inputsAt, rows.inputSize⟩ (hd' ▸ htg) dots.run cont)

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
