module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontBatch
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontClaimCopy
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontClaimCall
public import NativeRustcVmX64.Code.Vm.BitLength.Names
public import NativeRustcVmX64.Code.Vm.TStateGrind.Names
public import NativeRustcVmX64.Code.Vm.TStateReadScalar.Names

/-! From the two word batches to the first Keccak layer. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.KeccakGkr
open NativeRustcVmX64.Layout.BuildFrame NativeRustcVmX64.Vm.VerifyKeccak NativeVm.Model
open NativeRustcVm (Region WordAt EWsAt)
open NativeRustcVm.Transcript (off off_add TStateAt OptEWAt tstateBytes)
open LeanVM.Protocol.Verifier (keccakSegmentBits keccakOutputWords keccakInputWords keccakOut keccakInw)

public section

variable [Host] {k : Nat} {m d d' : MachineData} {a : Region} {s tr tr' : TState} {inst values ow : Array EW}
  {ov : EW} {inp : Array EW × EW} {lo hi lo' hi' : Reg64} {Q : MachineState → Prop}

private abbrev Same := NativeRustcVm.Layout.Same
private abbrev BKeep (m d d' : MachineData) :=
  Same d.dmem d'.dmem (off (frontBase m) 64) 24 ∧ Same d.dmem d'.dmem (wordEqRegion m).addr 2048
private abbrev savedBatchRegs : List Reg64 := [.rbx, .r13, .r12, .r14, .r15, .rbp]

private theorem keepBatched (h : Batched m a tr ow ov inp d lo hi) (hf : FrontBody m bodyOff d')
    (ht : TStateAt d'.dmem (reg m .rdi) a tr') (hs : BKeep m d d')
    (hr : ∀ r ∈ [.rbx, .r13, .r12, .r14], reg d' r = reg d r)
    (hlo : reg d' lo' = reg d lo) (hhi : reg d' hi' = reg d hi) : Batched m a tr' ow ov inp d' lo' hi' := by
  have hw : ∀ j ∈ [64, 72, 80], Same d.dmem d'.dmem (off (frontBase m) j) 8 := by
    intro j hj i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact hs.1 i (by omega)
    · rw [show off (frontBase m) 72 = off (off (frontBase m) 64) 8 by rw [NativeRustcVm.Transcript.off_off]]
      rw [off_add]; exact hs.1 _ (by omega)
    · rw [show off (frontBase m) 80 = off (off (frontBase m) 64) 16 by rw [NativeRustcVm.Transcript.off_off]]
      rw [off_add]; exact hs.1 _ (by omega)
  have hew : Same d.dmem d'.dmem (off (keccakScratch m) 143104) 336 := by
    intro j hj
    rw [show off (keccakScratch m) 143104 = off (wordEqRegion m).addr 768 by
      change _ = off (off (keccakScratch m) 142336) 768; rw [NativeRustcVm.Transcript.off_off], off_add]
    exact hs.2 _ (by omega)
  exact ⟨hf, ht, spillSame h.spill (fun j hj ↦ hw j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at *; tauto)),
    NativeRustcVm.Tables.EWsAt.of_same h.outputWeightsAt hs.2 (by rw [Array.length_toList, h.outputWeightsLen]; decide),
    h.outputWeightsLen, NativeRustcVm.Tables.EWsAt.of_same h.inputWeightsAt hew (by
      rw [Array.length_toList, h.inputWeightsLen]; decide), h.inputWeightsLen,
    (hr _ (by simp)).trans h.outputLo, wordSame h.outputHi (hw _ (by simp)),
    (hr _ (by simp)).trans h.outputReg, (hr _ (by simp)).trans h.transcriptReg,
    (hr _ (by simp)).trans h.zeroReg, hlo.trans h.inputLo, hhi.trans h.inputHi⟩

private theorem blockBatchSame {u : Region} (hpre : VerifyKeccakPre a s inst values m)
    (hu : Within u (outerStack m)) (h : NativeRustcVm.SameOutside d.dmem d'.dmem u.Holds)
    (hl : Same d.dmem d'.dmem (off (frontBase m) 64) 24) : BKeep m d d' := by
  refine ⟨hl, ?_⟩
  have hx := extBlockSame hpre hu h scratch_mem
  intro j hj
  rw [off_add]
  exact hx _ (by show 142336 + j < 144384; omega)

private theorem blockBatchLow (hpre : VerifyKeccakPre a s inst values m)
    (h : NativeRustcVm.SameOutside d.dmem d'.dmem (fLocal m 48 8).Holds) : BKeep m d d' :=
  blockBatchSame hpre (localWithin hpre.1 (by decide) (by decide)) h
    (localLowSame hpre.1 h (by decide) (by decide) (by decide))

private theorem wordWithin (hpre : VerifyKeccakPre a s inst values m) : Within (wordEqRegion m) (sRegion m) :=
  within_off (Areas.ok (outer_areas hpre) (List.mem_append_left _ scratch_mem)).2 (by decide) (by decide)

private theorem scratchTranscriptApart (hpre : VerifyKeccakPre a s inst values m) :
    NativeRustcVm.Apart (sRegion m).addr (sRegion m).size (tRegion m).addr (tRegion m).size := by
  apply NativeRustcVm.Apart.symm
  exact List.rel_of_pairwise_cons (List.Pairwise.of_cons (outer_areas hpre).2.1) List.mem_cons_self

private theorem callBatchSame {n : Nat} {ws : List Region}
    (g : CallGeometry (s := s) m d a inst values n 48) (hw : Writes d d' n ws)
    (hrs : ∀ r ∈ ws, r = tRegion m ∨ ∃ j k, r = fLocal m j k ∧ 88 ≤ j ∧ j + k ≤ 2544 ∧ 0 < k) :
    BKeep m d d' := by
  have hpre := g.outer
  have hA := outer_areas hpre
  have hl := g.localRegion (j := 64) (k := 24) (by decide) (by decide) (by decide)
  have hE := wordWithin hpre
  have hW := within_ok hE (extOk g (.inl scratch_mem))
  refine ⟨callSame g (r := fLocal m 64 24) hw (localNoWrap hpre.1 (by decide))
    (NativeRustcVm.Apart.symm hl.2) ?_, callSame g (r := wordEqRegion m) hw hW.2
    (within_apart hE (within_self (stackRegion d n)) (NativeRustcVm.Apart.symm (extStack g (.inl scratch_mem)))) ?_⟩
  · intro r hr
    rcases hrs r hr with rfl | ⟨j, k, rfl, hj, hk, hp⟩
    · exact ⟨(extOk g (.inl transcript_mem)).2, within_apart hl.1 (within_self (tRegion m))
        (NativeRustcVm.Apart.symm (Areas.apart_stack hA transcript_mem))⟩
    · have hJ : j + k ≤ frameSize + 8 := by show j + k ≤ 2600; omega
      exact ⟨localNoWrap hpre.1 hJ, batchLocalApart hpre.1 (by decide) hJ (by decide) hp (.inl hj)⟩
  · intro r hr
    rcases hrs r hr with rfl | ⟨j, k, rfl, hj, hk, hp⟩
    · exact ⟨(extOk g (.inl transcript_mem)).2, within_apart hE (within_self (tRegion m)) (scratchTranscriptApart hpre)⟩
    · have hJ : j + k ≤ frameSize + 8 := by show j + k ≤ 2600; omega
      exact ⟨localNoWrap hpre.1 hJ, within_apart hE (localWithin hpre.1 (by omega) hJ) (Areas.apart_stack hA scratch_mem)⟩

private theorem keepBatchSaved (h : Batched m a tr ow ov inp d .r15 .rbp) (hf : FrontBody m bodyOff d')
    (ht : TStateAt d'.dmem (reg m .rdi) a tr') (hs : BKeep m d d')
    (hr : ∀ r ∈ savedBatchRegs, reg d' r = reg d r) : Batched m a tr' ow ov inp d' .r15 .rbp :=
  keepBatched h hf ht hs (fun r hr' ↦ hr _ (List.mem_append_left _ hr')) (hr _ (by simp)) (hr _ (by simp))

omit [Host] in
private theorem keptCallee (hsv : Saved d d') : ∀ r ∈ savedBatchRegs, reg d' r = reg d r := by
  intro r hr
  exact savedReg hsv r ((List.all_eq_true.mp (show savedBatchRegs.all calleeSaved = true by decide)) r hr)

private theorem bitLength_step (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hbl : Spec (Labels.label NativeRustcVmX64.Vm.BitLength.entryLabel) BitLengthPre BitLengthPost)
    (h : Batched m a tr ow ov inp d)
    (cont : ∀ d', Batched m a tr ow ov inp d' .r15 .rbp → reg d' .rax = 0 →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b9Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b8Offset)⟩ := by
  let E := frontEnv m d [] (Host.addrOf (k + b9Offset)).toBitVec
  have hwf : E.WF := fr_wf0 h.frame hpre.1 frame_le
  refine frontBlock hp hpre.1 h.frame b8_in_code (by decide) front_b8 hwf (frontMatchBody h.frame)
    (by intro _ _; rw [b8_next]) (o' := 48) (by decide) (by decide) ?_
  intro st hf hm hpc
  have g : CallGeometry (s := s) m st.data a inst values bitLengthStack 48 := geom hpre hf (by decide) (by decide)
  rw [b8_next] at hpc
  refine call_then hpc hbl g.stack (fun st' hp' hsp hpost ↦ ?_)
  obtain ⟨h0, hso, hsv⟩ := hpost
  have hx0 : reg st.data .rdi = 0 := matchedReg hm (r := .rdi) rfl
  have hx : reg st'.data .rax = 0 := BitVec.eq_of_toNat_eq (by rw [h0, hx0]; decide)
  have hw : Writes st.data st'.data bitLengthStack [] := by
    intro q hq; exact hso q (fun h ↦ hq ⟨_, .head _, h⟩)
  have hf' := frontCallBody g (by decide) (by simp) hw hsv hsp
  have hb := frontBlockSame hwf hm (lo := 48) (hi := 56) (by decide) (by decide) (by decide)
  have ht := tapeKeepBlock hpre (localWithin hpre.1 (by decide) (by decide)) (localNoWrap hpre.1 (by decide))
    h.transcript (hm.kept hwf) hb
  have ht' := tapeKeep g ht hsv hw (by simp)
  have hsame : BKeep m d st'.data :=
    ⟨fun i hi ↦ ((callBatchSame g hw (by simp)).1 i hi).trans ((blockBatchLow hpre hb).1 i hi),
      fun i hi ↦ ((callBatchSame g hw (by simp)).2 i hi).trans ((blockBatchLow hpre hb).2 i hi)⟩
  have hr : ∀ r ∈ [Reg64.rbx, .r13, .r12, .r14], reg st'.data r = reg d r := fun r hr ↦
    (keptCallee hsv _ (List.mem_append_left _ hr)).trans (keeps_reg hm (by decide) hr)
  have hlo : reg st'.data .r15 = reg d .rax := by
    rw [savedReg hsv .r15 (by decide), matchedReg hm (r := .r15) rfl, evalReg]
  have hhi : reg st'.data .rbp = reg d .rdx := by
    rw [savedReg hsv .rbp (by decide), matchedReg hm (r := .rbp) rfl, evalReg]
  show Eventually (step1 Host.exe) Q ⟨st'.data, st'.pc⟩
  rw [hp']
  exact cont _ (keepBatched h hf' ht' hsame hr hlo hhi) hx

private theorem grind_step (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hgr : ∀ s, Spec (Labels.label NativeRustcVmX64.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    (h : Batched m a tr ow ov inp d .r15 .rbp) (h0 : reg d .rax = 0)
    (hfail : ∀ d', FrontBody m bodyOff d' → reg d' .r14 = 0 → (grind 0).run tr = none →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b47Offset)⟩)
    (cont : ∀ d' tr', (grind 0).run tr = some ((), tr') → Batched m a tr' ow ov inp d' .r15 .rbp →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b11Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b9Offset)⟩ := by
  let E := frontEnv m d [] (Host.addrOf (k + b10Offset)).toBitVec
  have hwf : E.WF := fr_wf0 h.frame hpre.1 frame_le
  refine frontBlock hp hpre.1 h.frame b9_in_code (by decide) front_b9 hwf (frontMatchBody h.frame)
    (by intro _ _; rw [b9_next]) (o' := 48) (by decide) (by decide) ?_
  intro st hf hm hpc
  have g : CallGeometry (s := s) m st.data a inst values grindStack 48 := geom hpre hf (by decide) (by decide)
  have hdi : reg st.data .rdi = reg m .rdi := (matchedReg hm (r := .rdi) rfl).trans h.transcriptReg
  have hb0 : grindBits st.data = 0 := by
    unfold grindBits
    rw [matchedReg hm (r := .rsi) rfl]
    simp only [Sym.eval, SBool.eval, Env.ofMachine_regs,
      show d.regs.get64 .rax = 0 from h0, show d.regs.get64 .r14 = 0 from h.zeroReg]
    decide
  have hb := frontBlockSame hwf hm (lo := 48) (hi := 56) (by decide) (by decide) (by decide)
  have ht := tapeKeepBlock hpre (localWithin hpre.1 (by decide) (by decide)) (localNoWrap hpre.1 (by decide))
    h.transcript (hm.kept hwf) hb
  have hP : GrindPre a tr st.data := by
    unfold GrindPre; rw [hdi, hb0]
    exact ⟨g.stack, g.rc, ht, tapeOk g, by decide, tapeGot g⟩
  rw [b9_next] at hpc
  refine call_then hpc (hgr tr) hP (fun st' hp' hsp hpost ↦ ?_)
  obtain ⟨hok, hnext, hso, hsv⟩ := hpost
  rw [hb0] at hok hnext
  rw [hdi] at hnext hso
  have hw : Writes st.data st'.data grindStack [tRegion m] := by
    intro q hq; exact hso q (fun hx ↦ hx.elim (fun h' ↦ hq ⟨tRegion m, .tail _ (.head _), h'⟩)
      (fun h' ↦ hq ⟨_, .head _, h'⟩))
  have hf' := frontCallBody g (by decide) (by
    intro r hr
    rw [List.mem_singleton] at hr
    subst r
    exact Or.inr ⟨_, transcript_mem, within_self _⟩) hw hsv hsp
  have hs' := callBatchSame g hw (by simp)
  have hb' := blockBatchLow hpre hb
  have hmem : BKeep m d st'.data := ⟨fun i hi ↦ (hs'.1 i hi).trans (hb'.1 i hi), fun i hi ↦ (hs'.2 i hi).trans (hb'.2 i hi)⟩
  have hr : ∀ r ∈ savedBatchRegs, reg st'.data r = reg d r := fun r hr ↦
    (keptCallee hsv r hr).trans (keeps_reg hm (by decide) hr)
  show Eventually (step1 Host.exe) Q ⟨st'.data, st'.pc⟩
  rw [hp']
  have hwf' := fr_wf0 (vars := fun _ ↦ 0) (ret := 0) hf' hpre.1 frame_le
  refine frontBlock hp hpre.1 hf' b10_in_code (by decide) front_b10 hwf' (frontMatchBody hf')
    (by intro l hh; cases hh) (o' := bodyOff) (by decide) (by decide) ?_
  intro st'' hf'' hm' hpc'
  have hdm : st''.data.dmem = st'.data.dmem := hm'.dmem_eq hwf' (by decide)
  have hreg : ∀ r ∈ savedBatchRegs, reg st''.data r = reg d r := fun r hx ↦
    (keeps_reg hm' (by decide) hx).trans (hr r hx)
  have hmem' : BKeep m d st''.data := by simpa only [BKeep, hdm] using hmem
  have hcond : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (frontEnv m st'.data [] 0) = decide (boolRet st'.data = 0) := by
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, CmpOp.apply, BinOp.apply, BitVec.and_self, low_ext]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low]
    rfl
  cases e : (grind 0).run tr with
  | none =>
    rw [e] at hok
    have hz : boolRet st'.data = 0 := hok
    have hlabel := hp.label (j := b47Offset) label_3_at
    simp only [PcOk, hcond, hz, decide_true, ite_true, hlabel] at hpc'
    show Eventually (step1 Host.exe) Q ⟨st''.data, st''.pc⟩
    rw [hpc']
    exact hfail _ hf'' ((hreg _ (by simp)).trans h.zeroReg) e
  | some p =>
    rcases p with ⟨⟨⟩, t⟩
    rw [e] at hok hnext
    have hz : boolRet st'.data = 1 := hok
    simp only [PcOk, hcond, hz, Nat.one_ne_zero, decide_false, Bool.false_eq_true, ite_false, b10_next] at hpc'
    show Eventually (step1 Host.exe) Q ⟨st''.data, st''.pc⟩
    rw [hpc']
    exact cont _ t e (keepBatchSaved h hf'' (hdm ▸ hnext () t rfl) hmem' hreg)

omit [Host] in
private theorem tapeWrites {c c' : MachineData} {n j p : Nat}
    (hs : NativeRustcVm.SameOutside c.dmem c'.dmem (fun q ↦
      (fLocal m j p).Holds q ∨ (tRegion m).Holds q ∨ NativeRustcVm.InRange (stackBelow c n) n q)) :
    Writes c c' n [fLocal m j p, tRegion m] := by
  intro q hq
  apply hs
  rintro (ho | ht | hs)
  · exact hq ⟨fLocal m j p, .tail _ (.head _), ho⟩
  · exact hq ⟨tRegion m, .tail _ (.tail _ (.head _)), ht⟩
  · exact hq ⟨_, .head _, hs⟩

private theorem tapeCallBody {c c' : MachineData} {n j p : Nat}
    (g : CallGeometry (s := s) m c a inst values n 48) (hj : j + p ≤ 2544)
    (hw : Writes c c' n [fLocal m j p, tRegion m]) (hsv : Saved c c')
    (hsp : rspOf c' = rspOf c + 8#64) : FrontBody m bodyOff c' :=
  frontCallBody g (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl (localBelowSlots g.outer.1 hj)
    · exact .inr ⟨_, transcript_mem, within_self _⟩) hw hsv hsp

private theorem tapeCallKeep {c c' : MachineData} {n j p : Nat}
    (g : CallGeometry (s := s) m c a inst values n 48) (hj : 88 ≤ j) (hf : j + p ≤ 2544) (hp : 0 < p)
    (hw : Writes c c' n [fLocal m j p, tRegion m]) : BKeep m c c' :=
  callBatchSame g hw (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inr ⟨j, p, rfl, hj, hf, hp⟩
    · exact .inl rfl)

private theorem segment_step (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hsc : SampleSpec) (h : Batched m a tr ow ov inp d .r15 .rbp)
    (cont : ∀ d' next seg, (sampleChallenges keccakSegmentBits).run tr = some (seg, next) →
      seg.size = keccakSegmentBits → EWsAt d'.dmem (off (frontBase m) 104) seg.toList →
      Batched m a next ow ov inp d' .r15 .rbp → Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b12Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b11Offset)⟩ := by
  let E := frontEnv m d [] (Host.addrOf (k + b12Offset)).toBitVec
  have hwf : E.WF := fr_wf0 h.frame hpre.1 frame_le
  refine frontBlock hp hpre.1 h.frame b11_in_code (by decide) front_b11 hwf (frontMatchBody h.frame)
    (by intro _ _; rw [b11_next]) (o' := 48) (by decide) (by decide) ?_
  intro st hf hm hpc
  have g : CallGeometry (s := s) m st.data a inst values sampleChallengesStack 48 := geom hpre hf (by decide) (by decide)
  have hdi : reg st.data .rdi = reg m .rdi := (matchedReg hm (r := .rdi) rfl).trans h.transcriptReg
  have hsi : reg st.data .rsi = off (frontBase m) 104 := (matchedReg hm (r := .rsi) rfl).trans (eval_ptr0 104)
  have hdx : (reg st.data .rdx).toNat = keccakSegmentBits := by rw [matchedReg hm (r := .rdx) rfl]; rfl
  have hB := frontBlockSame hwf hm (lo := 48) (hi := 120) (by decide) (by decide) (by decide)
  have hU := localWithin hpre.1 (j := 48) (n := 72) (by decide) (by decide)
  have hT := tapeKeepBlock hpre hU (localNoWrap hpre.1 (by decide)) h.transcript (hm.kept hwf) hB
  have hP : SampleChallengesPre a tr st.data := by
    unfold SampleChallengesPre
    rw [hdi, hsi, hdx]
    exact ⟨g.stack, g.rc, hT, tapeOk g, tapeOut g (by decide) (by decide) (by decide),
      tapeOutGot g (by decide) (by decide) (by decide)⟩
  rw [b11_next] at hpc
  refine call_then hpc (hsc a tr) hP (fun st' hp' hsp hpost ↦ ?_)
  obtain ⟨⟨seg, t, hrun, hseg, ht⟩, hso, hsv⟩ := hpost
  rw [hdx] at hrun
  rw [hsi] at hseg
  rw [hdi] at ht
  rw [hdi, hsi, hdx] at hso
  have hw : Writes st.data st'.data sampleChallengesStack [fLocal m 104 16, tRegion m] := tapeWrites hso
  have hf' := tapeCallBody g (by decide) hw hsv hsp
  have hSL : Same d.dmem st.data.dmem (off (frontBase m) 64) 24 := by
    intro i hi
    rw [off_add]
    have hMiss : ∀ j ∈ List.range 24, ∀ w ∈ (after b11 bodyS).mem,
        w.r = 0 → w.off + w.n ≤ 64 + j ∨ 64 + j < w.off := by
      rw [Transcript.after_eq front_b11]; decide
    rw [Transcript.after_eq front_b11] at hMiss
    exact hm.get?_mem0 hwf (not_written0 hwf hm (by decide) (j := 64 + i)
      (by show 64 + i < 2600; omega) (hMiss i (List.mem_range.mpr hi)))
  have hm0 := blockBatchSame hpre hU hB hSL
  have hm1 := tapeCallKeep g (by decide) (by decide) (by decide) hw
  have hmem : BKeep m d st'.data :=
    ⟨fun i hi ↦ (hm1.1 i hi).trans (hm0.1 i hi), fun i hi ↦ (hm1.2 i hi).trans (hm0.2 i hi)⟩
  have hreg : ∀ r ∈ savedBatchRegs, reg st'.data r = reg d r := fun r hr ↦
    (keptCallee hsv r hr).trans (keeps_reg hm (by decide) hr)
  show Eventually (step1 Host.exe) Q ⟨st'.data, st'.pc⟩
  rw [hp']
  exact cont _ _ _ hrun (Bus.Gkr.sampleChallenges_size hrun) hseg (keepBatchSaved h hf' ht hmem hreg)

private theorem commit_step (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hrs : ∀ s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s)) (h : Batched m a tr ow ov inp d .r15 .rbp)
    {seg : Array EW} (hl : seg.size = keccakSegmentBits) (hseg : EWsAt d.dmem (off (frontBase m) 104) seg.toList)
    (hfail : ∀ d', FrontBody m bodyOff d' → readScalar.run tr = none →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b46Offset)⟩)
    (cont : ∀ d' next c, readScalar.run tr = some (c, next) → FirstEntry m a next seg ow ov c inp d' →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b14Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b12Offset)⟩ := by
  let E := frontEnv m d [] (Host.addrOf (k + b13Offset)).toBitVec
  have hwf : E.WF := fr_wf0 h.frame hpre.1 frame_le
  refine frontBlock hp hpre.1 h.frame b12_in_code (by decide) front_b12 hwf (frontMatchBody h.frame)
    (by intro _ _; rw [b12_next]) (o' := 48) (by decide) (by decide) ?_
  intro st hf hm hpc
  have g : CallGeometry (s := s) m st.data a inst values readScalarStack 48 := geom hpre hf (by decide) (by decide)
  have hdi : reg st.data .rdi = off (frontBase m) 232 := (matchedReg hm (r := .rdi) rfl).trans (eval_ptr0 232)
  have hsi : reg st.data .rsi = reg m .rdi := (matchedReg hm (r := .rsi) rfl).trans h.transcriptReg
  have hB := frontBlockSame hwf hm (lo := 48) (hi := 56) (by decide) (by decide) (by decide)
  have hT := tapeKeepBlock hpre (localWithin hpre.1 (by decide) (by decide))
    (localNoWrap hpre.1 (by decide)) h.transcript (hm.kept hwf) hB
  have hP : ReadScalarPre a tr st.data := by
    unfold ReadScalarPre
    rw [hdi, hsi]
    exact ⟨g.stack, g.rc, hT, tapeOk g, tapeOut g (by decide) (by decide) (by decide),
      tapeOutGot g (by decide) (by decide) (by decide)⟩
  rw [b12_next] at hpc
  refine call_then hpc (hrs tr) hP (fun st' hp' hsp hpost ↦ ?_)
  obtain ⟨hc, ht, hso, hsv⟩ := hpost
  rw [hdi] at hc
  rw [hsi] at ht
  rw [hdi, hsi] at hso
  have hw : Writes st.data st'.data readScalarStack [fLocal m 232 24, tRegion m] := tapeWrites hso
  have hf' := tapeCallBody g (by decide) hw hsv hsp
  have hm0 := blockBatchLow hpre hB
  have hm1 := tapeCallKeep g (by decide) (by decide) (by decide) hw
  have hmem : BKeep m d st'.data :=
    ⟨fun i hi ↦ (hm1.1 i hi).trans (hm0.1 i hi), fun i hi ↦ (hm1.2 i hi).trans (hm0.2 i hi)⟩
  have hseg' : EWsAt st'.data.dmem (off (frontBase m) 104) seg.toList := by
    have hs0 := localLowSame hpre.1 hB (j := 104) (n := 16) (by decide) (by decide) (by decide)
    have hL := g.localRegion (j := 104) (k := 16) (by decide) (by decide) (by decide)
    have hs1 := callSame g (r := fLocal m 104 16) hw (localNoWrap hpre.1 (by decide))
      (NativeRustcVm.Apart.symm hL.2) (by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨localNoWrap hpre.1 (by decide), batchLocalApart hpre.1 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))⟩
        · exact ⟨(extOk g (.inl transcript_mem)).2, within_apart hL.1 (within_self (tRegion m))
            (NativeRustcVm.Apart.symm (Areas.apart_stack (outer_areas hpre) transcript_mem))⟩)
    exact NativeRustcVm.Tables.EWsAt.of_same hseg (fun i hi ↦ (hs1 i hi).trans (hs0 i hi))
      (by rw [Array.length_toList, hl]; change 16 * keccakSegmentBits ≤ 16; decide)
  have hr : ∀ r ∈ savedBatchRegs, reg st'.data r = reg d r := fun r hr ↦
    (keptCallee hsv r hr).trans (keeps_reg hm (by decide) hr)
  show Eventually (step1 Host.exe) Q ⟨st'.data, st'.pc⟩
  rw [hp']
  have hwf' := fr_wf0 (vars := fun _ ↦ 0) (ret := 0) hf' hpre.1 frame_le
  refine frontBlock hp hpre.1 hf' b13_in_code (by decide) front_b13 hwf' (frontMatchBody hf')
    (by intro l hh; cases hh) (o' := bodyOff) (by decide) (by decide) ?_
  intro st'' hf'' hm' hpc'
  have hdm : st''.data.dmem = st'.data.dmem := hm'.dmem_eq hwf' (by decide)
  have hreg : ∀ r ∈ savedBatchRegs, reg st''.data r = reg d r := fun r hx ↦
    (keeps_reg hm' (by decide) hx).trans (hr r hx)
  cases e : readScalar.run tr with
  | none =>
    rw [e] at hc
    have hload : (frontEnv m st'.data [] 0).load 0 232 4 = 0#64 := load4_of_tag (Or.inl rfl) hc
    have hlabel := hp.label (j := b46Offset) label_2_at
    simp only [PcOk, SBool.eval, Sym.eval, hload] at hpc'
    have hp'' : st''.pc = Host.addrOf (k + b46Offset) := by simpa [CmpOp.apply, hlabel] using hpc'
    show Eventually (step1 Host.exe) Q ⟨st''.data, st''.pc⟩
    rw [hp'']
    exact hfail _ hf'' e
  | some p =>
    rcases p with ⟨c, t⟩
    rw [e] at hc ht
    have htag : WordAt st'.data.dmem (off (frontBase m) 232) 1 := hc.1
    have hload : (frontEnv m st'.data [] 0).load 0 232 4 = 1#64 := load4_of_tag (Or.inr rfl) htag
    simp only [PcOk, SBool.eval, Sym.eval, hload, b13_next] at hpc'
    have hp'' : st''.pc = Host.addrOf (k + b14Offset) := by simpa [CmpOp.apply] using hpc'
    have hmem' : BKeep m d st''.data := by simpa only [BKeep, hdm] using hmem
    have hb := keepBatchSaved h hf'' (hdm ▸ ht c t rfl) hmem' hreg
    show Eventually (step1 Host.exe) Q ⟨st''.data, st''.pc⟩
    rw [hp'']
    exact cont _ _ _ e ⟨hf'', hb.transcript, hl, hdm ▸ hseg', hb.outputWeightsLen, hb.outputWeightsAt,
      hdm ▸ hc, hb.inputWeightsAt, hb.inputWeightsLen, hb.spill.log, hb.spill.instAddr, hb.outputHi,
      hb.outputLo, hb.outputReg, hb.transcriptReg, hb.inputLo, hb.inputHi⟩

/-- The complete word batching and first-claim prefix, including the two rejection paths. -/
theorem frontToLayer (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hs : SampleSpec) (hk : KernelSpec) (hd : DotSpec)
    (hbl : Spec (Labels.label NativeRustcVmX64.Vm.BitLength.entryLabel) BitLengthPre BitLengthPost)
    (hgr : ∀ s, Spec (Labels.label NativeRustcVmX64.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    (hrs : ∀ s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s))
    (hfc : ∀ inst segment ws, Spec (Labels.label NativeRustcVmX64.Vm.FirstClaim.entryLabel)
      (FirstClaimPre inst segment ws) (FirstClaimPost inst segment ws))
    (hmemcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (cont : ∀ d tr first committed inputs, LayerEntry m a tr first committed inputs d →
      first.point.size = inst.size - 4 + 1 →
      run s inst values m = (afterFirst (reg m .rsi).toNat inst first committed inputs).run tr →
      Eventually (step1 Host.exe) (Goal a s inst values m) ⟨d, Host.addrOf (k + b20Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s inst values m) ⟨m, Labels.label entryLabel⟩ := by
  refine batch_front hp hpre hs hk hd (fun d t out inp he hb ↦ bitLength_step hp hpre hbl hb ?_)
  intro d' hb' h0
  have hbase :
      run s inst values m = (verifyKeccak (reg m .rsi).toNat inst (keccakOutputWeights out.1, out.2) inp).run t := by
    change (verifyKeccakValues (reg m .rsi).toNat inst values).run s = _
    simp only [verifyKeccakValues, StateT.run_bind]
    rw [show (keccakClaims ((Array.range keccakOutputWords).map fun w ↦ values.getD (keccakOut + w) 0)
      ((Array.range keccakInputWords).map fun v ↦ values.getD (keccakInw + v) 0)).run s =
      some (((keccakOutputWeights out.1, out.2), inp), t) from he]
    rfl
  have hg : grindingBits keccakSegmentBits = 0 := by decide
  refine grind_step hp hpre hgr hb' h0 ?_ ?_
  · intro dm hf hz hn
    apply failDirect hp hpre.1 hf hz
    rw [hbase]
    simp only [verifyKeccak, StateT.run_bind, hg, hn]
    rfl
  · intro dm tm hgr' hB
    refine segment_step hp hpre hs hB (fun ds ts seg hsample hl hseg hh ↦ ?_)
    refine commit_step hp hpre hrs hh hl hseg ?_ ?_
    · intro dn hf hn
      apply fail hp hpre.1 hf
      rw [hbase]
      simp only [verifyKeccak, StateT.run_bind, Option.bind_eq_bind, hg, hgr', Option.bind_some, hsample, hn,
        Option.bind_none]
    · intro dn tn c hc hf
      refine runFirstClaim hp hpre hfc hf (fun dc hc' ↦ runClaimCopies hp hpre hmemcpy hc' (fun dl hL ↦ ?_))
      refine cont _ tn _ c inp hL ?_ ?_
      · simp [keccakFirstClaim, Array.size_extract, hl]
        decide
      · rw [hbase]
        simp only [verifyKeccak, StateT.run_bind, Option.bind_eq_bind, hg, hgr', Option.bind_some, hsample, hc,
          afterFirst]

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6
