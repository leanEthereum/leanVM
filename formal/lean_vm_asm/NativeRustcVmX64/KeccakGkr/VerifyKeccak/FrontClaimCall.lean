module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontClaimState
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontClaimMemory
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontRun
public import NativeRustcVmX64.Code.Vm.FirstClaim.Names

/-! The first-claim call establishes the nonzero option tag and the source of the copies. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Layout.BuildFrame NativeRustcVmX64.Vm.VerifyKeccak
open NativeRustcVm (Region WordAt)
open NativeRustcVm.Layout (Same WordAt.of_same BytesAt.of_same)
open NativeRustcVm.Transcript (off off_add off_zero TStateAt Keeps tstateBytes)
open NativeVm.Model
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt weightsBytes scratchBytes claimBytes)
open LeanVM.Protocol.Verifier (keccakInputWords)

@[expose] public section

/-- The non-contiguous memory fields carried through the copies. -/
structure CopyCore (m : MachineData) (a : Region) (tr : TState) (inputs : Array EW × EW)
    (d : MachineData) : Prop where
  transcript : TStateAt d.dmem (reg m .rdi) a tr
  inputWeights : NativeRustcVm.EWsAt d.dmem (off (keccakScratch m) 143104) inputs.1.toList
  inputWeightsLen : inputs.1.size = keccakInputWords
  log : WordAt d.dmem (off (frontBase m) 64) (UInt64.ofBitVec (reg m .rsi))
  instAddr : WordAt d.dmem (off (frontBase m) 80) (UInt64.ofBitVec (reg m .rdx))
  inputValueLo : WordAt d.dmem (off (frontBase m) 96) inputs.2.c0

/-- At the first copy, after the `Some` tag check. -/
structure CopyEntry [Labels] (m : MachineData) (a : Region) (tr : TState) (first : KeccakClaimW)
    (committed : EW) (inputs : Array EW × EW) (d : MachineData) : Prop where
  frame : FrontBody m bodyOff d
  core : CopyCore m a tr inputs d
  claim : ClaimAt d.dmem (off (frontBase m) 240) first
  weights : WeightsAt d.dmem (keccakScratch m) first
  committedLo : reg d .r14 = committed.c0.toBitVec
  committedHi : reg d .r15 = committed.c1.toBitVec
  inputHi : reg d .rbp = inputs.2.c1.toBitVec
  transcriptReg : reg d .r12 = reg m .rdi

end

public section

variable [Host] {m d d' : MachineData} {k : Nat} {a : Region} {s tr : TState}
  {inst values : Array EW} {inputs : Array EW × EW}

omit [Host] in
/-- Transfer a transcript using equality on its two represented regions. -/
theorem transcript_same (h : TStateAt d.dmem (reg m .rdi) a tr) (hk : Keeps d.dmem d'.dmem)
    (ht : Same d.dmem d'.dmem (reg m .rdi) tstateBytes) (ha : Same d.dmem d'.dmem a.addr a.size) :
    TStateAt d'.dmem (reg m .rdi) a tr := by
  have atAddr (r : Region) (hn : NativeRustcVm.NoWrap r.addr r.size) (hs : Same d.dmem d'.dmem r.addr r.size)
      (q : BitVec 64) (hq : r.Holds q) : d'.dmem.get? q = d.dmem.get? q := by
    obtain ⟨hl, hh⟩ := (NativeRustcVm.inRange_iff hn).mp hq
    have he : off r.addr (q.toNat - r.addr.toNat) = q := by
      apply BitVec.eq_of_toNat_eq
      rw [NativeRustcVm.Transcript.toNat_off (by have := q.isLt; omega)]
      omega
    rw [← he]
    exact hs _ (by omega)
  exact h.frame hk (R := fun q ↦ ¬(tstateRegion m).Holds q ∧ ¬a.Holds q) (fun _ ↦ id) (by
    intro q hq
    by_cases hq' : (tstateRegion m).Holds q
    · exact atAddr _ h.footprint.1.2 ht _ hq'
    · exact atAddr a h.footprint.2.1.2 ha _ (Classical.byContradiction (fun hh ↦ hq ⟨hq', hh⟩)))

omit [Host] in
theorem ews_same {p : BitVec 64} {xs : Array EW} {n : Nat}
    (h : NativeRustcVm.EWsAt d.dmem p xs.toList) (hs : Same d.dmem d'.dmem p n)
    (hn : 16 * xs.size ≤ n) : NativeRustcVm.EWsAt d'.dmem p xs.toList :=
  BytesAt.of_same h hs (by simpa only [NativeRustcVm.length_ewsBytes, Array.length_toList] using hn)

omit [Host] in
theorem CopyCore.keep (h : CopyCore m a tr inputs d) (hk : Keeps d.dmem d'.dmem)
    (hl : ∀ i ∈ [64, 80, 96], Same d.dmem d'.dmem (off (frontBase m) i) 8)
    (hw : Same d.dmem d'.dmem (off (keccakScratch m) 143104) 336)
    (ht : Same d.dmem d'.dmem (reg m .rdi) tstateBytes) (ha : Same d.dmem d'.dmem a.addr a.size) :
    CopyCore m a tr inputs d' :=
  ⟨transcript_same h.transcript hk ht ha, ews_same h.inputWeights hw (by rw [h.inputWeightsLen]; decide),
    h.inputWeightsLen, WordAt.of_same h.log (hl 64 (by simp)) (by decide),
    WordAt.of_same h.instAddr (hl 80 (by simp)) (by decide),
    WordAt.of_same h.inputValueLo (hl 96 (by simp)) (by decide)⟩

omit [Host] in
private theorem stackArg_at {o i : Nat} {w : UInt64} (h : FrontBody m o d)
    (hw : WordAt d.dmem (off (frontBase m) (o + (8 + 8 * i))) w) : stackArg d i = w.toBitVec := by
  unfold stackArg
  rw [h.fr.sp, off_add, NativeRustcVm.wordOf_of_wordAt hw]

omit [Host] in
private theorem firstArgsRegion (h : FrontBody m 16 d) : argsRegion d 4 = localSlice m 24 32 := by
  unfold argsRegion
  rw [h.fr.sp]
  exact congrArg (fun q ↦ (⟨q, 32⟩ : Region)) (off_add (frontBase m) 16 8)

private theorem args_first (g : CallGeometry (s := s) m d a inst values firstClaimStack 16) : ArgsOk d 4 := by
  have h := g.parentOk (r := outerStack m) (by simp)
  have he := firstArgsRegion g.frame
  have h' := within_ok ((g.localRegion (j := 24) (k := 32) (by decide) (by decide) (by decide)).1) h
  change (localSlice m 24 32).Ok d.dmem at h'
  rw [← he] at h'
  refine ⟨h'.1, ?_⟩
  have hs := localNat g.outer.1 (i := 16) (by decide)
  have hn := localNw g.outer.1
  change (frontBase m).toNat + 2600 ≤ 2 ^ 64 at hn
  rw [g.frame.fr.sp, hs]
  omega

private theorem firstPre (g : CallGeometry (s := s) m d a inst values firstClaimStack 16)
    {segment outputWeights : Array EW}
    (hdi : reg d .rdi = off (frontBase m) 232) (hsi : reg d .rsi = reg m .rdx)
    (hdx : reg d .rdx = reg m .rsi) (hcx : reg d .rcx = off (frontBase m) 104)
    (h8 : reg d .r8 = off (keccakScratch m) 142336) (hsc : firstWeights d = keccakScratch m)
    (hsegLen : segment.size = 1) (hseg : NativeRustcVm.EWsAt d.dmem (off (frontBase m) 104) segment.toList)
    (houtLen : outputWeights.size = 35)
    (hout : NativeRustcVm.EWsAt d.dmem (off (keccakScratch m) 142336) outputWeights.toList) :
    FirstClaimPre inst segment outputWeights d := by
  obtain ⟨-, -, -, -, -, hwin, -, -, -, hsz, hlow, hhigh, hi, -⟩ := g.outer
  have hwin' : OutputWindowsAt d := BytesAt.of_same hwin
    (front_read g.outer g.frame (r := outputWindowsRegion) (by simp [outerReads, keccakTables]))
    (by change _ ≤ 2240; decide +kernel)
  have hi' := ews_same hi (front_read g.outer g.frame (r := claimInst m inst) (by simp [outerReads])) le_rfl
  unfold FirstClaimPre
  dsimp only
  rw [hdi, hsi, hdx, hcx, h8, hsc]
  rw [firstArgsRegion g.frame]
  refine ⟨g.stack, args_first g, hwin', hsz, hlow, hhigh, hi', hsegLen, hseg, houtLen, hout, ?_, ?_⟩
  · have hg := claimAreas g
    simp only [claimWrites, scratchSlice, off_zero] at hg
    exact hg
  · have hg := g.got (claimWrites m ++ claimReads m inst) (claimParents g.outer)
    simp only [claimWrites, scratchSlice, off_zero] at hg
    exact hg

private theorem checkFirst (hp : Placed code k) (hst : StackOk m verifyKeccakStack)
    (hf : FrontBody m 24 d) (htag : WordAt d.dmem (off (frontBase m) 232) 1) {Q : MachineState → Prop}
    (cont : ∀ d', FrontBody m bodyOff d' → d'.dmem = d.dmem →
      (∀ r ∈ [Reg64.r14, .r15, .rbp, .r12], reg d' r = reg d r) →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b16Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b15Offset)⟩ := by
  have hwf := fr_wf0 (vars := fun _ ↦ 0) (ret := (0 : BitVec 64)) hf hst frame_le
  have hm : Match (frontEnv m d [] 0) firstRetS d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hf.fr.rsp_eval, trivial⟩ trivial trivial trivial
  have hload : (frontEnv m d [] 0).load 0 232 1 = 1#64 := load1_of_tag (Or.inr rfl) htag
  refine frontBlock hp hst hf b15_in_code (by simp [b15]) front_b15 hwf hm nofun
    (o' := bodyOff) (by decide +kernel) (by simp) fun st hf' hm' hc ↦ ?_
  simp only [PcOk, SBool.eval, Sym.eval, hload, b15_next] at hc
  have hpc : st.pc = Host.addrOf (k + b16Offset) := by simpa [CmpOp.apply] using hc
  obtain ⟨d', pc⟩ := st
  change pc = _ at hpc
  subst pc
  exact cont d' hf' (hm'.dmem_eq hwf rfl) fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hm'.regs .r14 _ rfl
    · exact hm'.regs .r15 _ rfl
    · exact hm'.regs .rbp _ rfl
    · exact hm'.regs .r12 _ rfl

set_option maxHeartbeats 600000 in
/-- The physical first-claim call, then its always-successful tag check. -/
theorem runFirstClaim (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hfc : ∀ inst segment outputWeights, Spec (Labels.label NativeRustcVmX64.Vm.FirstClaim.entryLabel)
      (FirstClaimPre inst segment outputWeights) (FirstClaimPost inst segment outputWeights))
    {segment outputWeights : Array EW} {outputValue committed : EW}
    (he : FirstEntry m a tr segment outputWeights outputValue committed inputs d)
    {Q : MachineState → Prop}
    (cont : ∀ d', CopyEntry m a tr (keccakFirstClaim inst segment
        (keccakOutputWeights outputWeights, outputValue) committed) committed inputs d' →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b16Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b14Offset)⟩ := by
  let E := frontEnv m d (argRest m) (Host.addrOf (k + b15Offset)).toBitVec
  have hwf : E.WF := frontWfArgs hpre he.frame
  have hm : Match E argsS d := frontMatchArgs he.frame
  have hlog : E.load 0 64 8 = reg m .rsi := load_of_wordAt he.log
  have hip : E.load 0 80 8 = reg m .rdx := load_of_wordAt he.instAddr
  have hoh : E.load 0 72 8 = outputValue.c1.toBitVec := load_of_wordAt he.outputHi
  have hcm := he.committedAt.2
  rw [NativeRustcVm.ewAt_iff] at hcm
  have hcl : E.load 0 240 8 = committed.c0.toBitVec := load_of_wordAt (by
    change WordAt d.dmem (off (frontBase m) 240) committed.c0
    simpa only [off_add] using hcm.1)
  have hch : E.load 0 248 8 = committed.c1.toBitVec := load_of_wordAt (by
    change WordAt d.dmem (off (frontBase m) 248) committed.c1
    simpa only [off_add] using hcm.2)
  have hscratch : E.load 1 0 8 = keccakScratch m := frontLoadArg hpre he.frame (i := 0) (by decide)
  refine frontBlock hp hpre.1 he.frame b14_in_code (by simp [b14]) front_b14 hwf hm
    (fun _ _ ↦ by rw [b14_next]) (o' := 16) (by decide +kernel) ?_ fun call hf hc hpc ↦ ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have g : CallGeometry (s := s) m call.data a inst values firstClaimStack 16 :=
    geom hpre hf (by decide) (by decide)
  have hso := frontBlockSame hwf hc (lo := 16) (hi := 104) (by decide) (by decide) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hcdi : reg call.data .rdi = off (frontBase m) 232 := (hc.regs .rdi _ rfl).trans (eval_ptr0 232)
  have hcsi : reg call.data .rsi = reg m .rdx := (hc.regs .rsi _ rfl).trans hip
  have hcdx : reg call.data .rdx = reg m .rsi := (hc.regs .rdx _ rfl).trans hlog
  have hccx : reg call.data .rcx = off (frontBase m) 104 := (hc.regs .rcx _ rfl).trans (eval_ptr0 104)
  have hc8 : reg call.data .r8 = off (keccakScratch m) 142336 := (hc.regs .r8 _ rfl).trans he.outputReg
  have hc9 : reg call.data .r9 = outputValue.c0.toBitVec := (hc.regs .r9 _ rfl).trans he.outputLo
  have hcm0 : WordAt call.data.dmem (off (frontBase m) 32) committed.c0 := by
    have hh := wordAt_write hc (r := 0) (o := 32) (b := frontBase m) (sz := 2600) rfl (by decide)
      (v := .load 0 240 8) (by decide +kernel)
    change WordAt _ _ (UInt64.ofBitVec (E.load 0 240 8)) at hh
    rwa [hcl, UInt64.ofBitVec_toBitVec] at hh
  have hcm1 : WordAt call.data.dmem (off (frontBase m) 40) committed.c1 := by
    have hh := wordAt_write hc (r := 0) (o := 40) (b := frontBase m) (sz := 2600) rfl (by decide)
      (v := .load 0 248 8) (by decide +kernel)
    change WordAt _ _ (UInt64.ofBitVec (E.load 0 248 8)) at hh
    rwa [hch, UInt64.ofBitVec_toBitVec] at hh
  have hov : WordAt call.data.dmem (off (frontBase m) 24) outputValue.c1 := by
    have hh := wordAt_write hc (r := 0) (o := 24) (b := frontBase m) (sz := 2600) rfl (by decide)
      (v := .load 0 72 8) (by decide +kernel)
    change WordAt _ _ (UInt64.ofBitVec (E.load 0 72 8)) at hh
    rwa [hoh, UInt64.ofBitVec_toBitVec] at hh
  have hsc : firstWeights call.data = keccakScratch m := by
    have hh := wordAt_write hc (r := 0) (o := 48) (b := frontBase m) (sz := 2600) rfl (by decide)
      (v := .load 1 0 8) (by decide +kernel)
    rw [firstWeights, stackArg_at (i := 3) hf hh]
    exact hscratch
  have hco : firstOutputValue call.data = outputValue := by
    rw [firstOutputValue, hc9, stackArg_at (i := 0) hf hov]
    rfl
  have hcm' : firstCommitted call.data = committed := by
    rw [firstCommitted, stackArg_at (i := 1) hf hcm0, stackArg_at (i := 2) hf hcm1]
    rfl
  have hwp := (localNw hpre.1).sub (o := 16) (m := 88) (by decide)
  have locBlock : ∀ i n, i < frameSize + 8 → i + n ≤ frameSize + 8 → 104 ≤ i →
      Same d.dmem call.data.dmem (off (frontBase m) i) n := by
    intro i n hi hn hj
    exact same_of_apart (r := localSlice m i n) (p := localSlice m 16 88) hso
      ((localNw hpre.1).sub hn) hwp (localApart hpre.1 hi (by decide) (.inr hj))
  have outerBlock : ∀ r ∈ frontWrites m ++ outerReads m a inst values,
      Same d.dmem call.data.dmem r.addr r.size := by
    intro r hr
    exact same_of_apart (p := localSlice m 16 88) hso (Areas.ok (outer_areas hpre) hr).2 hwp
      (NativeRustcVm.Apart.symm (localOuterApart hpre (i := 16) (k := 88) (by decide) (by decide) hr))
  have hsseg := ews_same he.segmentAt (locBlock 104 16 (by decide) (by decide) (by decide))
    (by rw [he.segmentLen]; decide)
  have hsscr : Same d.dmem call.data.dmem (keccakScratch m) scratchBytes :=
    outerBlock (scratchRegion m) (by simp [frontWrites, keccakWrites])
  have hsout := ews_same he.outputWeightsAt (hsscr.sub (o := 142336) (k := 560) (by decide))
    (by rw [he.outputWeightsLen]; decide)
  have hcall := firstPre g hcdi hcsi hcdx hccx hc8 hsc he.segmentLen hsseg he.outputWeightsLen hsout
  refine call_then hpc (hfc inst segment outputWeights) hcall fun st hpc' hsp hpost ↦ ?_
  unfold FirstClaimPost at hpost
  dsimp only at hpost
  rw [hcdi, hsc, hco, hcm'] at hpost
  obtain ⟨htag, hclaim, hweights, hwr, hsv⟩ := hpost
  have hfr : FrontBody m 24 st.data := frontCallBody g (by decide) (ws := claimWrites m) (by
    intro r hr
    simp only [claimWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl (localUnder hpre.1 (cap := 2544) (by decide) (by decide) (by decide))
    · exact .inr ⟨scratchRegion m, by simp [frontWrites, keccakWrites], scratchWithin hpre (by decide) (by decide)⟩)
    (by simpa only [claimWrites, scratchSlice, off_zero, claimBytes] using hwr) hsv hsp
  have wr : Writes call.data st.data firstClaimStack (claimWrites m) := by
    simpa only [claimWrites, scratchSlice, off_zero, claimBytes] using hwr
  have outerKeep : ∀ r ∈ [tstateRegion m, a], Same call.data.dmem st.data.dmem r.addr r.size := by
    intro r hr
    have hr' : r ∈ frontWrites m ++ outerReads m a inst values := by
      rcases List.mem_cons.mp hr with rfl | hr
      · simp [frontWrites, keccakWrites]
      · rcases List.mem_singleton.mp hr with rfl
        simp [outerReads]
    refine writesMiss g wr (g.parentOk (List.mem_cons_of_mem _ hr')) (stackOuterApart g hr') ?_
    intro w hw
    obtain ⟨p, hp, hpart⟩ := claimParents hpre w (List.mem_append_left _ hw)
    refine ⟨within_ok hpart (g.parentOk hp), ?_⟩
    simp only [claimWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact localOuterApart hpre (by decide) (by decide) hr'
    · rcases List.mem_cons.mp hr with rfl | hr
      · have hA := outer_areas hpre
        have hs : NativeRustcVm.Apart (tstateRegion m).addr (tstateRegion m).size (scratchRegion m).addr scratchBytes :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp hA.2.1).2).1 _ (by simp)
        exact within_apart (scratchWithin hpre (by decide) (by decide)) (within_self _)
          (NativeRustcVm.Apart.symm hs)
      · rw [List.mem_singleton] at hr
        subst r
        exact scratchReadApart hpre (by decide) (by decide) (by simp [outerReads])
  have locKeep (i : Nat) (hi : 64 ≤ i) (hi' : i ≤ 96) : Same call.data.dmem st.data.dmem (off (frontBase m) i) 8 := by
    have hl := g.localRegion (j := i) (k := 8) (by omega) (by simp only [frameSize]; omega) (by decide)
    refine writesMiss g wr (within_ok hl.1 (g.parentOk (by simp))) hl.2 fun w hw ↦ ?_
    have hp := claimParents hpre w (List.mem_append_left _ hw)
    obtain ⟨p, hm, hh⟩ := hp
    refine ⟨within_ok hh (g.parentOk hm), ?_⟩
    simp only [claimWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact localApart hpre.1 (by decide) (by simp only [frameSize]; omega) (.inr (by omega))
    · apply NativeRustcVm.Apart.symm
      exact within_apart (within_self (localSlice m i 8)) (scratchWithin hpre (i := 0) (k := weightsBytes) (by decide) (by decide))
        (localOuterApart hpre (by simp only [frameSize]; omega) (by simp only [frameSize]; omega) (r := scratchRegion m)
          (by simp [frontWrites, keccakWrites]))
  have hinw := scratchWithin hpre (i := 143104) (k := 336) (by decide) (by decide)
  have hinKeep : Same call.data.dmem st.data.dmem (off (keccakScratch m) 143104) 336 := by
    have hr : scratchRegion m ∈ frontWrites m ++ outerReads m a inst values := by simp [frontWrites, keccakWrites]
    refine writesMiss g wr (r := scratchSlice m 143104 336)
      (within_ok hinw (g.parentOk (List.mem_cons_of_mem _ hr)))
      (within_apart (within_self (stackRegion call.data firstClaimStack)) hinw (stackOuterApart g hr)) ?_
    intro w hw
    obtain ⟨p, hp, hpart⟩ := claimParents hpre w (List.mem_append_left _ hw)
    refine ⟨within_ok hpart (g.parentOk hp), ?_⟩
    simp only [claimWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact within_apart (within_self (localSlice m 232 776)) hinw (localOuterApart hpre (by decide) (by decide) hr)
    · exact scratchApart hpre (by decide) (by decide) (by decide)
  have locBefore (i : Nat) (hi : 64 ≤ i) (hi' : i ≤ 80) :
      Same d.dmem call.data.dmem (off (frontBase m) i) 8 := by
    intro j hj
    apply hc.get?_mem0 hwf
    intro hwr
    obtain ⟨w, hw, b, sz, hb, l, hlo, hhi, e⟩ := written_off hwf hwr
    have hw' : w.r = 0 ∧ (w.off + w.n ≤ 56 ∨ 96 ≤ w.off) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hb' : b = frontBase m := by
      rw [hw'.1] at hb
      change some (frontBase m, 2600) = some (b, sz) at hb
      exact (congrArg Prod.fst (Option.some.inj hb)).symm
    subst b
    change off (frontBase m) i + BitVec.ofNat 64 j = off (frontBase m) l at e
    rw [off_add] at e
    have hlen : l < frameSize + 8 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [frameSize] at * <;> omega
    have hh := congrArg BitVec.toNat e
    rw [localNat hpre.1 (i := i + j) (by simp only [frameSize]; omega), localNat hpre.1 hlen] at hh
    omega
  have core : CopyCore m a tr inputs st.data := by
    refine ⟨?_, ?_, he.inputWeightsLen, ?_, ?_, ?_⟩
    · exact transcript_same he.transcript (kept_trans (hc.kept hwf) hsv.2)
        ((outerBlock (tstateRegion m) (by simp [frontWrites, keccakWrites])).trans (outerKeep _ (by simp)))
        ((outerBlock a (by simp [outerReads])).trans (outerKeep _ (by simp)))
    · exact ews_same he.inputWeights ((hsscr.sub (o := 143104) (k := 336) (by decide)).trans hinKeep)
        (by rw [he.inputWeightsLen]; decide)
    · exact WordAt.of_same he.log ((locBefore 64 (by decide) (by decide)).trans (locKeep 64 (by decide) (by decide))) (by decide)
    · exact WordAt.of_same he.instAddr ((locBefore 80 (by decide) (by decide)).trans (locKeep 80 (by decide) (by decide))) (by decide)
    · have hword := wordAt_write hc (r := 0) (o := 96) (b := frontBase m) (sz := 2600) rfl (by decide)
        (v := .reg .r15) (by decide +kernel)
      rw [show (Sym.reg .r15).eval E = inputs.2.c0.toBitVec from he.inputLo, UInt64.ofBitVec_toBitVec] at hword
      exact WordAt.of_same hword (locKeep 96 (by decide) (by decide)) (by decide)
  have heq : st.pc = Host.addrOf (k + b15Offset) := by simpa only [b14_next] using hpc'
  obtain ⟨ds, pc⟩ := st
  change pc = _ at heq
  subst pc
  refine checkFirst hp hpre.1 hfr htag fun d' hf' hd hreg ↦ cont d' ?_
  refine ⟨hf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hd ▸ core.transcript, hd ▸ core.inputWeights, core.inputWeightsLen,
      hd ▸ core.log, hd ▸ core.instAddr, hd ▸ core.inputValueLo⟩
  · rw [hd]; simpa only [off_add] using hclaim
  · rw [hd]; exact hweights
  · exact (hreg .r14 (by simp)).trans ((hsv.1 .r14 rfl).trans ((hc.regs .r14 _ rfl).trans hcl))
  · exact (hreg .r15 (by simp)).trans ((hsv.1 .r15 rfl).trans ((hc.regs .r15 _ rfl).trans hch))
  · exact (hreg .rbp (by simp)).trans ((hsv.1 .rbp rfl).trans ((hc.regs .rbp _ rfl).trans he.inputHi))
  · exact (hreg .r12 (by simp)).trans ((hsv.1 .r12 rfl).trans ((hc.regs .r12 _ rfl).trans he.transcriptReg))

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6
