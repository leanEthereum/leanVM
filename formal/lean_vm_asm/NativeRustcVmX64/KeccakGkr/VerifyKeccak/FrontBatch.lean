module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontTape
public import NativeRustcVmX64.Code.Vm.TStateSampleChallenges.Names
public import NativeRustcVmX64.Code.Vm.EqKernel.Names
public import NativeRustcVmX64.Code.Vm.Dot.Names
public import NativeRustcVmX64.Bus.GkrModel
public import NativeVm.Math.Keccak.Facts
public import NativeRustcVm.Tables.Same

/-! Read the word-index challenge and batch the two evaluation slices. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.KeccakGkr
open NativeRustcVmX64.Layout.BuildFrame NativeRustcVmX64.Vm.VerifyKeccak NativeVm.Model
open LeanVM.Protocol.Verifier (keccakOutputWords keccakInputWords keccakWordBits keccakInputBase keccakOut keccakInw)
open NativeRustcVm (Region WordAt EWsAt)
open NativeRustcVm.Transcript (off off_add TStateAt tstateBytes bytesAt_congr)
@[expose] public section

abbrev SampleSpec [Host] := ∀ a s,
  Spec (Labels.label NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel) (SampleChallengesPre a s) (SampleChallengesPost a s)
abbrev KernelSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost
abbrev DotSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost

/-- The spill words used from batching through the first claim. -/
structure FrontSpill (m d : MachineData) : Prop where
  log : WordAt d.dmem (off (frontBase m) 64) (UInt64.ofBitVec (reg m .rsi))
  instAddr : WordAt d.dmem (off (frontBase m) 80) (UInt64.ofBitVec (reg m .rdx))

/-- Both dot products, the original point arguments and the unchanged transcript. -/
structure Batched [Labels] (m : MachineData) (a : Region) (tr : TState) (outputWeights : Array EW)
    (outputValue : EW) (inputs : Array EW × EW) (d : MachineData) (lo : Reg64 := .rax)
    (hi : Reg64 := .rdx) : Prop where
  frame : FrontBody m bodyOff d
  transcript : TStateAt d.dmem (reg m .rdi) a tr
  spill : FrontSpill m d
  outputWeightsAt : EWsAt d.dmem (off (keccakScratch m) 142336) outputWeights.toList
  outputWeightsLen : outputWeights.size = keccakOutputWords
  inputWeightsAt : EWsAt d.dmem (off (keccakScratch m) 143104) inputs.1.toList
  inputWeightsLen : inputs.1.size = keccakInputWords
  outputLo : reg d .rbx = outputValue.c0.toBitVec
  outputHi : WordAt d.dmem (off (frontBase m) 72) outputValue.c1
  outputReg : reg d .r13 = off (keccakScratch m) 142336
  transcriptReg : reg d .r12 = reg m .rdi
  zeroReg : reg d .r14 = 0
  inputLo : reg d lo = inputs.2.c0.toBitVec
  inputHi : reg d hi = inputs.2.c1.toBitVec

end

public section

variable [Host] {k : Nat} {m : MachineData} {a : Region} {s : TState} {inst values : Array EW}
  {Q : MachineState → Prop}

private theorem wordLen (h : VerifyKeccakPre a s inst values m) : 97 ≤ (reg m .r9).toNat := by
  have hsize := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlen := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hsize]
  exact hlen

/-- Stack-only writes before the spill words preserve the transcript and proof data. -/
theorem tapeKeepBlock (h : VerifyKeccakPre a s inst values m) {d d' : MachineData} {tr : TState}
    {r : Region} (hw : Within r (outerStack m)) (hn : NativeRustcVm.NoWrap r.addr r.size)
    (htr : TStateAt d.dmem (reg m .rdi) a tr) (hk : Kept d.dmem d'.dmem)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem r.Holds) : TStateAt d'.dmem (reg m .rdi) a tr := by
  have hA := outer_areas h
  have ht := (Areas.ok hA (List.mem_append_left _ transcript_mem)).2
  have ha := (Areas.ok hA (List.mem_append_right _ proof_mem)).2
  refine htr.frame hk (fun q hq ↦ ?_) hs
  exact ⟨NativeRustcVm.Apart.not_inRange
    (within_apart hw (within_self (tRegion m)) (NativeRustcVm.Apart.symm (Areas.apart_stack hA transcript_mem))) hn ht hq,
    NativeRustcVm.Apart.not_inRange (within_apart hw (within_self a) (Areas.stack_read hA proof_mem)) hn ha hq⟩

/-- The prologue's length rejection is unreachable under the exact table-evaluation contract. -/
theorem entry_step (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (cont : ∀ d, FrontBody m bodyOff d → TStateAt d.dmem (reg m .rdi) a s →
      (∀ r ∈ [Reg64.rdi, .rdx, .rcx, .r8, .r9], reg d r = reg m r) →
      Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b1Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨m, Labels.label entryLabel⟩ := by
  let E := frontEnv m m []
  have hwf : E.WF := frame_wf ⟨frame_mapped hpre.1 frame_le, frontNoWrap hpre.1⟩ (by simp) (by simp)
  have hm : Match E entryS m := match_ofMachine ⟨rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial trivial
  have hc : reg m .rcx = reg m .rsi :=
    BitVec.eq_of_toNat_eq (hpre.2.2.2.2.2.2.2.2.1.symm.trans hpre.2.2.2.2.2.2.2.2.2.1)
  have h4 : 4 ≤ (reg m .rsi).toNat := by
    rw [← hpre.2.2.2.2.2.2.2.2.2.1]
    exact hpre.2.2.2.2.2.2.2.2.2.2.1
  rw [hp.label (j := b0Offset) entry_at]
  refine exec_then (b0_in_code.trans hp.1 (by decide)) front_b0 hwf (by intro l hh; cases hh) hm ?_
  intro st hm' hpc
  have hf : FrontBody m bodyOff st.data :=
    Bd.entry_frame hpre.1 frame_le hwf hm' (by decide) front_slots_le front_slots_saved (by decide)
  have hr : ∀ r ∈ [Reg64.rdi, .rdx, .rcx, .r8, .r9], reg st.data r = reg m r := fun r hr ↦
    keeps_reg hm' (by decide) hr
  have ht : TStateAt st.data.dmem (reg m .rdi) a s := by
    have hs := sameOutside_low hwf hm' (r := 0) (b := frontBase m) (N := frameSize + 8)
      rfl (show frameSize ≤ frameSize + 8 by omega) (by decide)
    have hb : Within ⟨frontBase m, frameSize⟩ (outerStack m) :=
      ⟨(frameWithin hpre.1).1, le_trans (Nat.add_le_add_left (Nat.le_add_right frameSize 8) _) (frameWithin hpre.1).2⟩
    exact tapeKeepBlock hpre hb (NativeRustcVm.NoWrap.mono (frontNoWrap hpre.1) (Nat.le_add_right _ _))
      hpre.2.2.2.2.2.2.2.1 hf.fr.kept hs
  have hlt : (reg m .rsi).ult (4#64) = false := by
    rw [BitVec.ult, decide_eq_false]; simpa using Nat.not_lt_of_ge h4
  simp only [PcOk] at hpc
  sym_simp_at hpc
  simp only [E, Env.ofMachine_regs, hc, hlt, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ite_false] at hpc
  simp only [low_ext, Arrays.low8_replaceLow, Nat.add_assoc, b0_next] at hpc
  show Eventually (step1 Host.exe) Q ⟨st.data, st.pc⟩
  rw [hpc]
  exact cont st.data hf ht hr

/-- The word-index samples and the arguments saved before the pure batching calls. -/
structure Sampled (m : MachineData) (a : Region) (tr : TState) (pt : Array EW) (d : MachineData) : Prop where
  frame : FrontBody m bodyOff d
  transcript : TStateAt d.dmem (reg m .rdi) a tr
  spill : FrontSpill m d
  point : EWsAt d.dmem (off (frontBase m) 120) pt.toList
  ptLen : pt.size = keccakWordBits
  transcriptReg : reg d .r12 = reg m .rdi
  valuesReg : reg d .rbp = reg m .r8
  valuesLen : reg d .r15 = reg m .r9
  scratchReg : reg d .r14 = keccakScratch m
  pointReg : reg d .rbx = off (frontBase m) 120

/-- The prologue's first call samples the seven shared word-index coordinates. -/
theorem sample_words (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m) (hsample : SampleSpec)
    {d : MachineData} (hf : FrontBody m bodyOff d) (ht : TStateAt d.dmem (reg m .rdi) a s)
    (hr : ∀ r ∈ [Reg64.rdi, .rdx, .rcx, .r8, .r9], reg d r = reg m r)
    (cont : ∀ d' tr pt, (sampleChallenges keccakWordBits).run s = some (pt, tr) → Sampled m a tr pt d' →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b1Offset)⟩ := by
  let ret := (Host.addrOf (k + b2Offset)).toBitVec
  let E := frontEnv m d (argRest m) ret
  have hwf : E.WF := frontWfArgs hpre hf
  refine frontBlock hp hpre.1 hf b1_in_code (by decide) front_b1 hwf (frontMatchArgs hf)
    (by intro _ _; rw [b1_next]) (o' := 48) (by decide) (by decide) ?_
  intro st hc hm hpc
  have g : CallGeometry (s := s) m st.data a inst values sampleChallengesStack 48 := geom hpre hc (by decide) (by decide)
  have hx0 : reg st.data .rdi = reg m .rdi := by
    rw [matchedReg hm (r := .rdi) rfl, evalReg]
    exact hr .rdi (by simp)
  have hx1 : reg st.data .rsi = off (frontBase m) 120 :=
    (matchedReg hm (r := .rsi) rfl).trans (eval_ptr0 120)
  have hx2 : (reg st.data .rdx).toNat = keccakWordBits := by
    rw [matchedReg hm (r := .rdx) rfl]
    rfl
  have hspan : Within (fLocal m 48 184) (outerStack m) := localWithin hpre.1 (by decide) (by decide)
  have hbc := frontBlockSame hwf hm (lo := 48) (hi := 232) (by decide) (by decide) (by decide)
  have hno : NativeRustcVm.NoWrap (fLocal m 48 184).addr 184 :=
    (within_ok hspan (g.parentOk List.mem_cons_self)).2
  have htr := tapeKeepBlock hpre hspan hno ht (hm.kept hwf) hbc
  have hP : SampleChallengesPre a s st.data := by
    unfold SampleChallengesPre
    rw [hx0, hx1, hx2]
    exact ⟨g.stack, g.rc, htr, tapeOk g, tapeOut g (by decide) (by decide) (by decide),
      tapeOutGot g (by decide) (by decide) (by decide)⟩
  rw [b1_next] at hpc
  refine call_then hpc (hsample a s) hP ?_
  intro st' hpc' hsp hpost
  obtain ⟨⟨pt, tr, hrun, hpt, htr'⟩, hso, hsv⟩ := hpost
  rw [hx2] at hrun
  rw [hx1] at hpt
  rw [hx0] at htr'
  rw [hx0, hx1, hx2] at hso
  let ws := [fLocal m 120 112, tRegion m]
  have hw : Writes st.data st'.data sampleChallengesStack ws := by
    intro q hq
    apply hso
    rintro (ho | ht | hs)
    · exact hq ⟨fLocal m 120 112, .tail _ (.head _), ho⟩
    · exact hq ⟨tRegion m, .tail _ (.tail _ (.head _)), ht⟩
    · exact hq ⟨⟨stackBelow st.data sampleChallengesStack, sampleChallengesStack⟩, .head _, hs⟩
  have hb := frontCallBody g (by decide) (ws := ws) (by
    intro r hr; simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl (localBelowSlots hpre.1 (by decide))
    · exact .inr ⟨_, transcript_mem, within_self _⟩) hw hsv hsp
  have hlog : WordAt st.data.dmem (off (frontBase m) 64) (UInt64.ofBitVec (reg m .rsi)) := by
    have h := wordAt_write hm (r := 0) (o := 64) (b := frontBase m) (sz := 2600)
      rfl (by decide) (v := .reg .rcx) (by decide)
    rwa [evalReg, hr .rcx (by simp), show reg m .rcx = reg m .rsi from
      BitVec.eq_of_toNat_eq (hpre.2.2.2.2.2.2.2.2.1.symm.trans hpre.2.2.2.2.2.2.2.2.2.1)] at h
  have haddr : WordAt st.data.dmem (off (frontBase m) 80) (UInt64.ofBitVec (reg m .rdx)) := by
    have h := wordAt_write hm (r := 0) (o := 80) (b := frontBase m) (sz := 2600)
      rfl (by decide) (v := .reg .rdx) (by decide)
    rwa [evalReg, hr .rdx (by simp)] at h
  have keepWord : ∀ j, 56 ≤ j → j + 8 ≤ 120 → ∀ {w}, WordAt st.data.dmem (off (frontBase m) j) w →
      WordAt st'.data.dmem (off (frontBase m) j) w := by
    intro j hj hj' w hh
    have hjb : j + 8 ≤ frameSize + 8 := by show j + 8 ≤ 2600; omega
    have hl := g.localRegion (j := j) (k := 8) hj hjb (by decide)
    have hn := (localOk g hj hjb (by decide : 0 < 8)).2
    apply bytesAt_congr hh
    intro i hi
    rw [NativeRustcVm.length_wordBytes] at hi
    apply callSame g (r := fLocal m j 8) hw hn (NativeRustcVm.Apart.symm hl.2) (fun u hu ↦ ?_) i hi
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · have hJ := off_fb_toNat hpre.1 frame_le (j := j) (by show j < 2600; omega)
      have h120 := off_fb_toNat hpre.1 frame_le (j := 120) (by decide)
      refine ⟨(localOk g (j := 120) (k := 112) (by decide) (by decide) (by decide)).2, .inl ?_⟩
      change (off (frontBase m) j).toNat + 8 ≤ (off (frontBase m) 120).toNat
      rw [hJ, h120]; omega
    · exact ⟨(extOk g (.inl transcript_mem)).2,
        within_apart hl.1 (within_self (tRegion m)) (NativeRustcVm.Apart.symm (Areas.apart_stack (outer_areas hpre) transcript_mem))⟩
  have r14 : reg st.data .r14 = keccakScratch m := by
    rw [matchedReg hm (r := .r14) rfl]
    exact frontLoadArg hpre hf (i := 0) (by decide)
  show Eventually (step1 Host.exe) Q ⟨st'.data, st'.pc⟩
  rw [hpc']
  refine cont st'.data tr pt hrun ⟨hb, htr', ⟨keepWord 64 (by decide) (by decide) hlog,
    keepWord 80 (by decide) (by decide) haddr⟩, hpt, Bus.Gkr.sampleChallenges_size hrun, ?_, ?_, ?_, ?_, ?_⟩
  · rw [savedReg hsv .r12 (by decide), matchedReg hm (r := .r12) rfl, evalReg]; exact hr .rdi (by simp)
  · rw [savedReg hsv .rbp (by decide), matchedReg hm (r := .rbp) rfl, evalReg]; exact hr .r8 (by simp)
  · rw [savedReg hsv .r15 (by decide), matchedReg hm (r := .r15) rfl, evalReg]; exact hr .r9 (by simp)
  · exact (savedReg hsv .r14 (by decide)).trans r14
  · rw [savedReg hsv .rbx (by decide)]
    exact (matchedReg hm (r := .rbx) rfl).trans (eval_ptr0 120)

omit [Host] in
theorem localNoWrap (hS : StackOk m verifyKeccakStack) {j n : Nat} (h : j + n ≤ frameSize + 8) :
    NativeRustcVm.NoWrap (fLocal m j n).addr n := NativeRustcVm.NoWrap.sub (frontNoWrap hS) h

omit [Host] in
theorem batchLocalApart (hS : StackOk m verifyKeccakStack) {i j k l : Nat}
    (hi : i + k ≤ frameSize + 8) (hj : j + l ≤ frameSize + 8)
    (hki : 0 < k) (hlj : 0 < l) (hij : i + k ≤ j ∨ j + l ≤ i) :
    NativeRustcVm.Apart (fLocal m i k).addr k (fLocal m j l).addr l := by
  have ha := off_fb_toNat hS frame_le (j := i) (by omega)
  have hb := off_fb_toNat hS frame_le (j := j) (by omega)
  unfold NativeRustcVm.Apart
  change (off (frontBase m) i).toNat + k ≤ (off (frontBase m) j).toNat ∨
    (off (frontBase m) j).toNat + l ≤ (off (frontBase m) i).toNat
  rw [ha, hb]
  omega

omit [Host] in
theorem blockSameOfApart {u v : Region} {d d' : MachineData}
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem u.Holds)
    (hn : NativeRustcVm.NoWrap v.addr v.size) (hu : NativeRustcVm.NoWrap u.addr u.size)
    (ha : NativeRustcVm.Apart v.addr v.size u.addr u.size) :
    NativeRustcVm.Layout.Same d.dmem d'.dmem v.addr v.size :=
  fun _ hj ↦ hs _ (NativeRustcVm.Apart.not_inRange_add ha hn hu hj)

omit [Host] in
theorem wordSame {d d' : MachineData} {p : BitVec 64} {w : UInt64}
    (h : WordAt d.dmem p w) (hs : NativeRustcVm.Layout.Same d.dmem d'.dmem p 8) :
    WordAt d'.dmem p w := bytesAt_congr h (fun j hj ↦ hs j (by simpa only [NativeRustcVm.length_wordBytes] using hj))

omit [Host] in
theorem spillSame {d d' : MachineData} (h : FrontSpill m d)
    (hs : ∀ j ∈ [64, 80], NativeRustcVm.Layout.Same d.dmem d'.dmem (off (frontBase m) j) 8) :
    FrontSpill m d' := ⟨wordSame h.log (hs _ (by simp)), wordSame h.instAddr (hs _ (by simp))⟩

omit [Host] in
theorem localLowSame {d d' : MachineData}
    (hS : StackOk m verifyKeccakStack) (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (fLocal m 48 8).Holds)
    {j n : Nat} (hj : 56 ≤ j) (hn : j + n ≤ frameSize + 8) (hp : 0 < n) :
    NativeRustcVm.Layout.Same d.dmem d'.dmem (off (frontBase m) j) n :=
  blockSameOfApart hs (localNoWrap hS hn) (localNoWrap hS (by decide))
    (batchLocalApart hS hn (by decide) hp (by decide) (.inr hj))

abbrev wordEqRegion (m : MachineData) : Region := ⟨off (keccakScratch m) 142336, 2048⟩
abbrev wordPointRegion (m : MachineData) : Region := fLocal m 120 112

private theorem wordEqWithin (hpre : VerifyKeccakPre a s inst values m) :
    Within (wordEqRegion m) (sRegion m) :=
  within_off (Areas.ok (outer_areas hpre) (List.mem_append_left _ scratch_mem)).2 (by decide) (by decide)

private theorem wordEqStack {d : MachineData} {n o : Nat}
    (g : CallGeometry (s := s) m d a inst values n o) :
    NativeRustcVm.Apart (wordEqRegion m).addr 2048 (stackBelow d n) (n + 8) :=
  within_apart (wordEqWithin g.outer) (within_self (stackRegion d n))
    (NativeRustcVm.Apart.symm (extStack g (.inl scratch_mem)))

private theorem wordEqOk {d : MachineData} {n o : Nat}
    (g : CallGeometry (s := s) m d a inst values n o) : (wordEqRegion m).Ok d.dmem :=
  within_ok (wordEqWithin g.outer) (extOk g (.inl scratch_mem))

/-- The kernel's complete 128 entries, before cutting out the two batches. -/
structure WordKernel (m : MachineData) (a : Region) (tr : TState) (w : Array EW) (d : MachineData) : Prop where
  frame : FrontBody m bodyOff d
  transcript : TStateAt d.dmem (reg m .rdi) a tr
  spill : FrontSpill m d
  kernel : EWsAt d.dmem (wordEqRegion m).addr w.toList
  len : w.size = 128
  transcriptReg : reg d .r12 = reg m .rdi
  valuesReg : reg d .rbp = reg m .r8
  valuesLen : reg d .r15 = reg m .r9
  kernelReg : reg d .r13 = (wordEqRegion m).addr

private theorem wordKernel_step (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hkernel : KernelSpec) {d : MachineData} {tr : TState} {pt : Array EW} (h : Sampled m a tr pt d)
    (cont : ∀ d', WordKernel m a tr (eqKernel pt) d' → reg d' .rax = 1#64 →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b3Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b2Offset)⟩ := by
  let E := frontEnv m d [] (Host.addrOf (k + b3Offset)).toBitVec
  have hwf : E.WF := fr_wf0 h.frame hpre.1 frame_le
  refine frontBlock hp hpre.1 h.frame b2_in_code (by decide) front_b2 hwf (frontMatchBody h.frame)
    (by intro _ _; rw [b2_next]) (o' := 48) (by decide) (by decide) ?_
  intro st hf hm hpc
  have g : CallGeometry (s := s) m st.data a inst values eqKernelStack 48 := geom hpre hf (by decide) (by decide)
  have hrdi : reg st.data .rdi = (wordPointRegion m).addr := by
    rw [matchedReg hm (r := .rdi) rfl, evalReg]
    exact h.pointReg
  have hr13 : reg st.data .r13 = (wordEqRegion m).addr := by
    rw [matchedReg hm (r := .r13) rfl]
    sym_simp
    rw [show E.regs .r14 = keccakScratch m from
      (evalReg (m := m) (d := d) .r14 [] (Host.addrOf (k + b3Offset)).toBitVec).trans h.scratchReg]
  have hrdx : reg st.data .rdx = (wordEqRegion m).addr := (matchedReg hm (r := .rdx) rfl).trans
    (matchedReg hm (r := .r13) rfl).symm |>.trans hr13
  have hrsi : (reg st.data .rsi).toNat = 7 := by rw [matchedReg hm (r := .rsi) rfl]; rfl
  have hrcx : (reg st.data .rcx).toNat = 128 := by rw [matchedReg hm (r := .rcx) rfl]; rfl
  have hl := g.localRegion (j := 120) (k := 112) (by decide) (by decide) (by decide)
  have hP : EqKernelPre st.data := by
    unfold EqKernelPre SliceOk
    rw [hrsi, hrcx, hrdi, hrdx]
    exact ⟨g.stack, by decide, ⟨localOk g (by decide) (by decide) (by decide), NativeRustcVm.Apart.symm hl.2⟩,
      ⟨wordEqOk g, wordEqStack g⟩,
      within_apart hl.1 (wordEqWithin hpre) (NativeRustcVm.Apart.symm (Areas.apart_stack (outer_areas hpre) scratch_mem))⟩
  have hs := frontBlockSame hwf hm (lo := 48) (hi := 56) (by decide) (by decide) (by decide)
  have hpt : EWsAt st.data.dmem (wordPointRegion m).addr pt.toList :=
    NativeRustcVm.Tables.EWsAt.of_same h.point
      (localLowSame hpre.1 hs (j := 120) (n := 112) (by decide) (by decide) (by decide))
      (by rw [Array.length_toList, h.ptLen]; decide)
  have hsl : slice st.data (reg st.data .rdi) (reg st.data .rsi) = pt := by
    rw [hrdi]
    exact readSlice (hrsi.trans h.ptLen.symm) hpt
  rw [b2_next] at hpc
  refine call_then hpc hkernel hP ?_
  intro st' hp' hsp hpost
  obtain ⟨hout, hso, hsv⟩ := hpost
  rw [hrsi, hrcx, ite_eq_left (by decide : 2 ^ 7 ≤ 128), hrdx, hsl] at hout
  rw [hrdx, hrcx] at hso
  have hw : Writes st.data st'.data eqKernelStack [wordEqRegion m] := by
    intro q hq; apply hso
    rintro (ho | hs')
    · exact hq ⟨wordEqRegion m, .tail _ (.head _), ho⟩
    · exact hq ⟨_, .head _, hs'⟩
  have hwC : ∀ r ∈ [wordEqRegion m], Within r (fLocal m 0 2544) ∨ ∃ p ∈ frontWrites m, Within r p := by
    intro r hr
    rw [List.mem_singleton] at hr; subst r
    exact .inr ⟨_, scratch_mem, wordEqWithin hpre⟩
  have hf' := frontCallBody g (by decide) hwC hw hsv hsp
  have htr := tapeKeepBlock hpre (localWithin hpre.1 (j := 48) (n := 8) (by decide) (by decide))
    (localNoWrap hpre.1 (j := 48) (n := 8) (by decide)) h.transcript (hm.kept hwf) hs
  have htr' := tapeKeep g htr hsv hw (by
    intro r hr; rw [List.mem_singleton] at hr; subst r
    have hA := outer_areas hpre
    have hd := List.rel_of_pairwise_cons (List.Pairwise.of_cons hA.2.1) (show sRegion m ∈
      [sRegion m, ⟨keccakScaled m, NativeRustcVm.Field.scaledBytes⟩, ⟨keccakOutArg m, NativeRustcVm.KeccakGkr.outBytes⟩] from .head _)
    exact ⟨(wordEqOk g).2, within_apart (wordEqWithin hpre) (within_self (tRegion m)) (NativeRustcVm.Apart.symm hd),
      within_apart (wordEqWithin hpre) (within_self a) (Areas.apart_read hA scratch_mem proof_mem)⟩)
  have hspill := spillSame h.spill (fun j hj ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> exact localLowSame hpre.1 hs (by decide) (by decide) (by decide))
  have hspill' := spillSame hspill (fun j hj ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    have hb : j + 8 ≤ frameSize + 8 := by show j + 8 ≤ 2600; omega
    have hc := g.localRegion (j := j) (k := 8) (by omega) hb (by decide)
    refine callSame g (r := fLocal m j 8) hw (localNoWrap hpre.1 hb) (NativeRustcVm.Apart.symm hc.2) ?_
    intro r hr; rw [List.mem_singleton] at hr; subst r
    exact ⟨(wordEqOk g).2, within_apart hc.1 (wordEqWithin hpre)
      (NativeRustcVm.Apart.symm (Areas.apart_stack (outer_areas hpre) scratch_mem))⟩)
  show Eventually (step1 Host.exe) Q ⟨st'.data, st'.pc⟩
  rw [hp']
  refine cont _ ⟨hf', htr', hspill', hout.2.2, ?_, ?_, ?_, ?_, (savedReg hsv .r13 (by decide)).trans hr13⟩ hout.1
  · rw [NativeVm.Math.Keccak.eqKernel_size, h.ptLen]; decide
  · rw [savedReg hsv .r12 (by decide), matchedReg hm (r := .r12) rfl, evalReg]; exact h.transcriptReg
  · rw [savedReg hsv .rbp (by decide), matchedReg hm (r := .rbp) rfl, evalReg]; exact h.valuesReg
  · rw [savedReg hsv .r15 (by decide), matchedReg hm (r := .r15) rfl, evalReg]; exact h.valuesLen

omit [Host] in
private theorem WordKernel.of_eq {w : Array EW} {tr : TState} {d d' : MachineData}
    (h : WordKernel m a tr w d) (hf : FrontBody m bodyOff d') (hd : d'.dmem = d.dmem)
    (hr : ∀ r ∈ [Reg64.r12, .rbp, .r15, .r13], reg d' r = reg d r) : WordKernel m a tr w d' :=
  ⟨hf, hd ▸ h.transcript, ⟨hd ▸ h.spill.log, hd ▸ h.spill.instAddr⟩, hd ▸ h.kernel, h.len,
    (hr _ (by simp)).trans h.transcriptReg, (hr _ (by simp)).trans h.valuesReg,
    (hr _ (by simp)).trans h.valuesLen, (hr _ (by simp)).trans h.kernelReg⟩

/-- In both assembly guards the exact evaluation length proves the fall-through. -/
private theorem lenGuard {d : MachineData} {rs : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hv : reg d .r15 = reg m .r9) (hn : 97 ≤ (reg m .r9).toNat) {c : Nat} (hc : c ≤ 97) :
    (SBool.cmp .ult .W64 (.reg .r15) (.lit c)).eval (frontEnv m d rs ret) = false := by
  have hr := congrArg BitVec.toNat hv
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
  change decide ((reg d .r15).toNat < c % 2 ^ 64) = false
  rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), decide_eq_false]
  omega

private theorem kernel_guard (hp : Placed code k) (hst : StackOk m verifyKeccakStack)
    {d : MachineData} {tr : TState} {w : Array EW} (h : WordKernel m a tr w d)
    (h1 : reg d .rax = 1#64) (h97 : 97 ≤ (reg m .r9).toNat)
    (cont : ∀ d', WordKernel m a tr w d' → Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b5Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b3Offset)⟩ := by
  have hwf := fr_wf0 (vars := fun _ ↦ 0) (ret := 0) h.frame hst frame_le
  refine frontBlock hp hst h.frame b3_in_code (by decide) front_b3 hwf (frontMatchBody h.frame)
    (by intro l hh; cases hh) (o' := bodyOff) (by decide) (by decide) ?_
  intro st hf hm hpc
  have hd := hm.dmem_eq hwf (by decide)
  have hr : ∀ r ∈ [Reg64.r12, .rbp, .r15, .r13], reg st.data r = reg d r :=
    fun r hr ↦ keeps_reg hm (by decide) hr
  have h' := h.of_eq hf hd hr
  have hx : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)).eval
      (frontEnv m d [] 0) = false := by
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, show d.regs.get64 .rax = 1#64 from h1]
    decide
  simp only [PcOk, hx, Bool.false_eq_true, ite_false, b3_next] at hpc
  show Eventually (step1 Host.exe) Q ⟨st.data, st.pc⟩
  rw [hpc]
  have hwf' := fr_wf0 (vars := fun _ ↦ 0) (ret := 0) hf hst frame_le
  refine frontBlock hp hst hf b4_in_code (by decide) front_b4 hwf' (frontMatchBody hf)
    (by intro l hh; cases hh) (o' := bodyOff) (by decide) (by decide) ?_
  intro st' hf' hm' hpc'
  simp only [PcOk, lenGuard h'.valuesLen h97 (by decide : 76 ≤ 97), Bool.false_eq_true, ite_false, b4_next] at hpc'
  show Eventually (step1 Host.exe) Q ⟨st'.data, st'.pc⟩
  rw [hpc']
  exact cont _ (h'.of_eq hf' (hm'.dmem_eq hwf' (by decide)) (fun r hr ↦ keeps_reg hm' (by decide) hr))

@[expose] def batchSlice (xs : Array EW) (start n : Nat) : Array EW :=
  (Array.range n).map fun i ↦ xs.getD (start + i) 0

omit [Host] in
theorem batchSlice_size (xs : Array EW) (start n : Nat) : (batchSlice xs start n).size = n := by
  simp [batchSlice]

omit [Host] in
private theorem sliceData {d : DataMem} {p : BitVec 64} {xs : Array EW} {j n : Nat}
    (h : EWsAt d p xs.toList) (hn : j + n ≤ xs.size) :
    EWsAt d (off p (16 * j)) (batchSlice xs j n).toList := by
  rw [NativeRustcVm.ewsAt_iff]
  intro i hi
  have hin : i < n := by simpa only [Array.length_toList, batchSlice_size] using hi
  rw [Array.getElem_toList]
  have he : (batchSlice xs j n)[i] = xs.getD (j + i) 0 := by
    simp [batchSlice]
  rw [he, off_add, show 16 * j + 16 * i = 16 * (j + i) by omega]
  exact ewsAt_getD h (by omega)

omit [Host] in
theorem batchSlice_extract {xs : Array EW} {j n : Nat} (hn : j + n ≤ xs.size) :
    batchSlice xs j n = xs.extract j (j + n) := by
  apply Array.ext
  · simp [batchSlice, Array.size_extract, Nat.min_eq_left hn]
  · intro i hi hix
    have h : i < n := by simpa only [batchSlice_size] using hi
    have hj : j + i < xs.size := by omega
    simp [batchSlice, hj, Array.getD_eq_getD_getElem?]

omit [Host] in
private theorem stackOnly {d d' : MachineData} (h : Changes d d' dotStack 0 0) : Writes d d' dotStack [] := by
  intro q hq
  exact h q (fun h' ↦ h'.elim (by simp [InRange]) (fun h' ↦ hq ⟨_, .head _, h'⟩))

private theorem dotCall {st : MachineState} {env : Env} {next : Int64} {xs ys : Array EW}
    (g : CallGeometry (s := s) m st.data a inst values dotStack 48)
    (hpc : PcOk env (.call NativeRustcVmX64.Vm.Dot.entryLabel) next st) (hdot : DotSpec)
    (hX : SliceOk st.data (reg st.data .rdi) (reg st.data .rsi) dotStack)
    (hY : SliceOk st.data (reg st.data .rdx) (reg st.data .rcx) dotStack)
    (hx : slice st.data (reg st.data .rdi) (reg st.data .rsi) = xs)
    (hy : slice st.data (reg st.data .rdx) (reg st.data .rcx) = ys)
    (cont : ∀ st', st'.pc = next → FrontBody m bodyOff st'.data →
      ewRet st'.data = dot xs ys → Writes st.data st'.data dotStack [] → Saved st.data st'.data →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  refine call_then hpc hdot ⟨g.stack, hX, hY⟩ (fun st' hp hsp hq ↦ ?_)
  obtain ⟨hval, hso, hsv⟩ := hq
  rw [hx, hy] at hval
  have hw := stackOnly hso
  exact cont st' hp (frontCallBody g (by decide) (by simp) hw hsv hsp) hval hw hsv

theorem extBlockSame {d d' : MachineData} {u r : Region}
    (hpre : VerifyKeccakPre a s inst values m)
    (hu : Within u (outerStack m)) (hw : NativeRustcVm.SameOutside d.dmem d'.dmem u.Holds)
    (hr : r ∈ frontWrites m) : NativeRustcVm.Layout.Same d.dmem d'.dmem r.addr r.size := by
  have hA := outer_areas hpre
  have hs : (outerStack m).Ok m.dmem := ⟨hpre.1.2.2, noWrap_stackBelow hpre.1⟩
  exact blockSameOfApart hw (Areas.ok hA (List.mem_append_left _ hr)).2 (within_ok hu hs).2
    (within_apart (within_self r) hu (Areas.apart_stack hA hr))

private theorem batchArgs {c : MachineData} {w : Array EW} {j p n : Nat}
    (hpre : VerifyKeccakPre a s inst values m) (g : CallGeometry (s := s) m c a inst values dotStack 48)
    (hw : EWsAt c.dmem (wordEqRegion m).addr w.toList) (hwN : w.size = 128)
    (hjn : j + n ≤ 128) (hpn : p + n ≤ values.size) (hn : 0 < n)
    (hd : reg c .rdi = off (wordEqRegion m).addr (16 * j)) (hs : (reg c .rsi).toNat = n)
    (hx : reg c .rdx = off (reg m .r8) (16 * p)) (hc : (reg c .rcx).toNat = n) :
    SliceOk c (reg c .rdi) (reg c .rsi) dotStack ∧ SliceOk c (reg c .rdx) (reg c .rcx) dotStack ∧
      slice c (reg c .rdi) (reg c .rsi) = batchSlice w j n ∧
      slice c (reg c .rdx) (reg c .rcx) = batchSlice values p n := by
  let vr := ewsRegion (reg m .r8) values.size
  have hvr : vr ∈ outerReads m a inst values := by simp [vr, outerReads]
  have hv := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv' : EWsAt c.dmem vr.addr values.toList :=
    NativeRustcVm.Tables.EWsAt.of_same hv (front_read hpre g.frame hvr) (by simp [vr, ewsRegion])
  have ha := wordEqOk g
  have hb := extOk g (.inr hvr)
  have hQa : Within (ewsRegion (off (wordEqRegion m).addr (16 * j)) n) (wordEqRegion m) := by
    have hpos : 16 * j < 2048 := by omega
    exact within_off ha.2 hpos (by omega)
  have hQb : Within (ewsRegion (off (reg m .r8) (16 * p)) n) vr := by
    have hpos : 16 * p < vr.size := by simp only [vr, ewsRegion]; omega
    exact within_off hb.2 hpos (by show 16 * p + 16 * n ≤ 16 * values.size; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold SliceOk
    rw [hd, hs]
    exact ⟨within_ok hQa ha, within_apart hQa (within_self (stackRegion c dotStack)) (wordEqStack g)⟩
  · unfold SliceOk
    rw [hx, hc]
    exact ⟨within_ok hQb hb, within_apart hQb (within_self (stackRegion c dotStack))
      (NativeRustcVm.Apart.symm (extStack g (.inr hvr)))⟩
  · rw [hd]
    exact readSlice (hs.trans (batchSlice_size ..).symm) (sliceData hw (by omega))
  · rw [hx]
    exact readSlice (hc.trans (batchSlice_size ..).symm) (sliceData hv' hpn)

omit [Host] in
private theorem wordKernelBytes {d d' : MachineData} {w : Array EW}
    (h : EWsAt d.dmem (wordEqRegion m).addr w.toList) (hN : w.size = 128)
    (hs : NativeRustcVm.Layout.Same d.dmem d'.dmem (wordEqRegion m).addr 2048) :
    EWsAt d'.dmem (wordEqRegion m).addr w.toList :=
  NativeRustcVm.Tables.EWsAt.of_same h hs (by rw [Array.length_toList, hN])

private theorem kernelKeepBlock {d d' : MachineData} {u : Region} {w : Array EW}
    (hpre : VerifyKeccakPre a s inst values m) (hu : Within u (outerStack m))
    (hw : NativeRustcVm.SameOutside d.dmem d'.dmem u.Holds)
    (h : EWsAt d.dmem (wordEqRegion m).addr w.toList) (hn : w.size = 128) :
    EWsAt d'.dmem (wordEqRegion m).addr w.toList := by
  have hs := extBlockSame hpre hu hw scratch_mem
  apply wordKernelBytes h hn
  intro j hj
  rw [off_add]
  exact hs _ (by show 142336 + j < 144384; omega)

private theorem spillKeepCall {d d' : MachineData} (h : FrontSpill m d)
    (g : CallGeometry (s := s) m d a inst values dotStack 48) (hw : Writes d d' dotStack []) :
    FrontSpill m d' := by
  refine spillSame h (fun j hj ↦ ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  have hjb : j + 8 ≤ frameSize + 8 := by show j + 8 ≤ 2600; omega
  have hl := g.localRegion (j := j) (k := 8) (by omega) hjb (by decide)
  exact callSame g (r := fLocal m j 8) hw (localNoWrap g.outer.1 hjb) (NativeRustcVm.Apart.symm hl.2) (by simp)

private theorem kernelKeepCall {d d' : MachineData} {w : Array EW}
    (h : EWsAt d.dmem (wordEqRegion m).addr w.toList) (hn : w.size = 128)
    (g : CallGeometry (s := s) m d a inst values dotStack 48) (hw : Writes d d' dotStack []) :
    EWsAt d'.dmem (wordEqRegion m).addr w.toList :=
  wordKernelBytes h hn (callSame g hw (wordEqOk g).2 (wordEqStack g) (by simp))

private theorem outputDot_step (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hdot : DotSpec) {d : MachineData} {tr : TState} {w : Array EW} (h : WordKernel m a tr w d)
    (cont : ∀ d', WordKernel m a tr w d' →
      ewRet d' = dot (batchSlice w 0 keccakOutputWords) (batchSlice values keccakOut keccakOutputWords) →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b6Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b5Offset)⟩ := by
  let E := frontEnv m d [] (Host.addrOf (k + b6Offset)).toBitVec
  have hwf : E.WF := fr_wf0 h.frame hpre.1 frame_le
  refine frontBlock hp hpre.1 h.frame b5_in_code (by decide) front_b5 hwf (frontMatchBody h.frame)
    (by intro _ _; rw [b5_next]) (o' := 48) (by decide) (by decide) ?_
  intro st hf hm hpc
  have g : CallGeometry (s := s) m st.data a inst values dotStack 48 := geom hpre hf (by decide) (by decide)
  have hs := frontBlockSame hwf hm (lo := 48) (hi := 56) (by decide) (by decide) (by decide)
  have hu := localWithin hpre.1 (j := 48) (n := 8) (by decide) (by decide)
  have htr := tapeKeepBlock hpre hu (localNoWrap hpre.1 (by decide)) h.transcript (hm.kept hwf) hs
  have hK := kernelKeepBlock hpre hu hs h.kernel h.len
  have hrdi : reg st.data .rdi = off (wordEqRegion m).addr (16 * 0) := by
    rw [matchedReg hm (r := .rdi) rfl, evalReg, h.kernelReg, NativeRustcVm.Transcript.off_zero]
  have hrdx : reg st.data .rdx = off (reg m .r8) (16 * keccakOut) := by
    rw [matchedReg hm (r := .rdx) rfl]
    sym_simp
    rw [show E.regs .rbp = reg m .r8 from
      (evalReg (m := m) (d := d) .rbp [] (Host.addrOf (k + b6Offset)).toBitVec).trans h.valuesReg]
    rfl
  have hsize : keccakOut + keccakOutputWords ≤ values.size := by
    have hv := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (by decide : keccakOut + keccakOutputWords ≤ keccakInw + keccakInputWords).trans hv
  obtain ⟨hX, hY, hx, hy⟩ := batchArgs hpre g hK h.len (by decide) hsize (by decide) hrdi
    (by rw [matchedReg hm (r := .rsi) rfl]; rfl) hrdx (by rw [matchedReg hm (r := .rcx) rfl]; rfl)
  rw [b5_next] at hpc
  refine dotCall g hpc hdot hX hY hx hy (fun st' hp' hf' hv hw hsv ↦ ?_)
  have hsp := spillSame h.spill (fun j hj ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> exact localLowSame hpre.1 hs (by decide) (by decide) (by decide))
  show Eventually (step1 Host.exe) Q ⟨st'.data, st'.pc⟩
  rw [hp']
  refine cont _ ⟨hf', tapeKeep g htr hsv hw (by simp), spillKeepCall hsp g hw,
    kernelKeepCall hK h.len g hw, h.len, ?_, ?_, ?_, ?_⟩ hv
  · rw [savedReg hsv .r12 (by decide), matchedReg hm (r := .r12) rfl, evalReg]; exact h.transcriptReg
  · rw [savedReg hsv .rbp (by decide), matchedReg hm (r := .rbp) rfl, evalReg]; exact h.valuesReg
  · rw [savedReg hsv .r15 (by decide), matchedReg hm (r := .r15) rfl, evalReg]; exact h.valuesLen
  · rw [savedReg hsv .r13 (by decide), matchedReg hm (r := .r13) rfl, evalReg]; exact h.kernelReg

private theorem input_guard (hp : Placed code k) (hst : StackOk m verifyKeccakStack)
    {d : MachineData} {tr : TState} {w : Array EW} (h : WordKernel m a tr w d)
    (h97 : 97 ≤ (reg m .r9).toNat)
    (cont : ∀ d', WordKernel m a tr w d' → reg d' .r14 = 0 →
      ewRet d' = ewRet d → Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b7Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b6Offset)⟩ := by
  have hwf := fr_wf0 (vars := fun _ ↦ 0) (ret := 0) h.frame hst frame_le
  refine frontBlock hp hst h.frame b6_in_code (by decide) front_b6 hwf (frontMatchBody h.frame)
    (by intro l hh; cases hh) (o' := bodyOff) (by decide) (by decide) ?_
  intro st hf hm hpc
  simp only [PcOk, lenGuard h.valuesLen h97 (by decide : 97 ≤ 97), Bool.false_eq_true, ite_false, b6_next] at hpc
  show Eventually (step1 Host.exe) Q ⟨st.data, st.pc⟩
  rw [hpc]
  refine cont _ (h.of_eq hf (hm.dmem_eq hwf (by decide)) (fun r hr ↦ keeps_reg hm (by decide) hr)) ?_ ?_
  · rw [matchedReg hm (r := .r14) rfl]; rfl
  · unfold ewRet ewArg
    rw [matchedReg hm (r := .rax) rfl, matchedReg hm (r := .rdx) rfl, evalReg, evalReg]

omit [Host] in
private theorem retLo {d : MachineData} {v : EW} (h : ewRet d = v) : reg d .rax = v.c0.toBitVec := by
  rw [← h]
  rfl

omit [Host] in
private theorem retHi {d : MachineData} {v : EW} (h : ewRet d = v) : reg d .rdx = v.c1.toBitVec := by
  rw [← h]
  rfl

private theorem inputDot_step (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hdot : DotSpec) {d : MachineData} {tr : TState} {w : Array EW} (h : WordKernel m a tr w d)
    (hz : reg d .r14 = 0)
    (cont : ∀ d', Batched m a tr (batchSlice w 0 keccakOutputWords) (ewRet d)
      (batchSlice w keccakInputBase keccakInputWords,
        dot (batchSlice w keccakInputBase keccakInputWords) (batchSlice values keccakInw keccakInputWords)) d' →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b8Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b7Offset)⟩ := by
  let E := frontEnv m d (argRest m) (Host.addrOf (k + b8Offset)).toBitVec
  have hwf : E.WF := frontWfArgs hpre h.frame
  refine frontBlock hp hpre.1 h.frame b7_in_code (by decide) front_b7 hwf (frontMatchArgs h.frame)
    (by intro _ _; rw [b7_next]) (o' := 48) (by decide) (by decide) ?_
  intro st hf hm hpc
  have g : CallGeometry (s := s) m st.data a inst values dotStack 48 := geom hpre hf (by decide) (by decide)
  have hs := frontBlockSame hwf hm (lo := 48) (hi := 80) (by decide) (by decide) (by decide)
  have hu := localWithin hpre.1 (j := 48) (n := 32) (by decide) (by decide)
  have htr := tapeKeepBlock hpre hu (localNoWrap hpre.1 (by decide)) h.transcript (hm.kept hwf) hs
  have hK := kernelKeepBlock hpre hu hs h.kernel h.len
  have hrdi : reg st.data .rdi = off (wordEqRegion m).addr (16 * keccakInputBase) := by
    rw [matchedReg hm (r := .rdi) rfl]
    sym_simp
    rw [show E.load 1 0 8 = stackArg m 0 from frontLoadArg hpre h.frame (i := 0) (by decide)]
    show off (keccakScratch m) 143104 = _
    rw [NativeRustcVm.Transcript.off_off]
    rw [show 142336 + 16 * keccakInputBase = 143104 by decide +kernel]
  have hrdx : reg st.data .rdx = off (reg m .r8) (16 * keccakInw) := by
    rw [matchedReg hm (r := .rdx) rfl]
    sym_simp
    rw [show E.regs .rbp = reg m .r8 from
      (evalReg (m := m) (d := d) .rbp (argRest m) (Host.addrOf (k + b8Offset)).toBitVec).trans h.valuesReg]
    rw [show keccakInw = 76 by decide +kernel]
    exact BitVec.add_comm _ _
  have hsize : keccakInw + keccakInputWords ≤ values.size := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hX, hY, hx, hy⟩ := batchArgs hpre g hK h.len (by decide) hsize (by decide) hrdi
    (by rw [matchedReg hm (r := .rsi) rfl]; rfl) hrdx (by rw [matchedReg hm (r := .rcx) rfl]; rfl)
  rw [b7_next] at hpc
  refine dotCall g hpc hdot hX hY hx hy (fun st' hp' hf' hv hw hsv ↦ ?_)
  have hsp : FrontSpill m st.data := spillSame h.spill (fun j hj' i hi ↦ by
    have hji : j = 64 ∨ j = 80 := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hj'
    rw [off_add]
    have hMiss : ∀ j ∈ [64,80], ∀ i < 8, ∀ w ∈ (after b7 argsS).mem,
        w.r = 0 → w.off + w.n ≤ j + i ∨ j + i < w.off := by
      rw [Transcript.after_eq front_b7]
      decide
    rw [Transcript.after_eq front_b7] at hMiss
    exact hm.get?_mem0 hwf (not_written0 hwf hm (by decide) (j := j + i)
      (by show j + i < 2600; omega) (hMiss _ hj' i hi)))
  have hHi : WordAt st.data.dmem (off (frontBase m) 72) (ewRet d).c1 := by
    exact wordAt_write hm (r := 0) (o := 72) (b := frontBase m) (sz := 2600) rfl
      (by decide) (v := .reg .rdx) (by decide)
  have hHi' := wordSame hHi (callSame g (r := fLocal m 72 8) hw (localNoWrap hpre.1 (by decide))
    (NativeRustcVm.Apart.symm (g.localRegion (j := 72) (k := 8) (by decide) (by decide) (by decide)).2) (by simp))
  have hK' := kernelKeepCall hK h.len g hw
  have hko : EWsAt st'.data.dmem (off (keccakScratch m) 142336) (batchSlice w 0 keccakOutputWords).toList := by
    have hh := sliceData hK' (j := 0) (n := keccakOutputWords) (by rw [h.len]; decide)
    rwa [NativeRustcVm.Transcript.off_zero] at hh
  have hki : EWsAt st'.data.dmem (off (keccakScratch m) 143104)
      (batchSlice w keccakInputBase keccakInputWords).toList := by
    have hh := sliceData hK' (j := keccakInputBase) (n := keccakInputWords) (by rw [h.len]; decide)
    change EWsAt st'.data.dmem (off (off (keccakScratch m) 142336) (16 * keccakInputBase)) _ at hh
    rw [NativeRustcVm.Transcript.off_off] at hh
    exact hh
  show Eventually (step1 Host.exe) Q ⟨st'.data, st'.pc⟩
  rw [hp']
  refine cont _ ⟨hf', tapeKeep g htr hsv hw (by simp), spillKeepCall hsp g hw,
    hko, batchSlice_size .., hki, batchSlice_size .., ?_, hHi', ?_, ?_, ?_, retLo hv, retHi hv⟩
  · rw [savedReg hsv .rbx (by decide), matchedReg hm (r := .rbx) rfl, evalReg]
    rfl
  · rw [savedReg hsv .r13 (by decide), matchedReg hm (r := .r13) rfl, evalReg]; exact h.kernelReg
  · rw [savedReg hsv .r12 (by decide), matchedReg hm (r := .r12) rfl, evalReg]; exact h.transcriptReg
  · rw [savedReg hsv .r14 (by decide), matchedReg hm (r := .r14) rfl, evalReg]; exact hz

/-- All batches computed, with their exact model values and sampled state. -/
theorem batch_front (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hs : SampleSpec) (hk : KernelSpec) (hd : DotSpec)
    (cont : ∀ d tr (out inp : Array EW × EW), (keccakClaims (batchSlice values keccakOut keccakOutputWords)
      (batchSlice values keccakInw keccakInputWords)).run s = some (((keccakOutputWeights out.1, out.2), inp), tr) →
      Batched m a tr out.1 out.2 inp d → Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b8Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨m, Labels.label entryLabel⟩ := by
  refine entry_step hp hpre (fun _ hf ht hr ↦ sample_words hp hpre hs hf ht hr ?_)
  intro d tr pt hrun h
  refine wordKernel_step hp hpre hk h (fun _ hw hr ↦ kernel_guard hp hpre.1 hw hr (wordLen hpre) ?_)
  intro d' hw
  refine outputDot_step hp hpre hd hw (fun _ h' hv ↦ input_guard hp hpre.1 h' (wordLen hpre) ?_)
  intro d'' h'' hz he
  refine inputDot_step hp hpre hd h'' hz (fun dOut hOut ↦ ?_)
  have hlen : (eqKernel pt).size = 128 := hw.len
  have hOutEq := batchSlice_extract (xs := eqKernel pt) (j := 0) (n := keccakOutputWords) (by rw [hlen]; decide)
  have hInEq := batchSlice_extract (xs := eqKernel pt) (j := keccakInputBase) (n := keccakInputWords) (by rw [hlen]; decide)
  rw [he, hv] at hOut
  refine cont dOut tr
    (batchSlice (eqKernel pt) 0 keccakOutputWords,
      dot (batchSlice (eqKernel pt) 0 keccakOutputWords) (batchSlice values keccakOut keccakOutputWords))
    (batchSlice (eqKernel pt) keccakInputBase keccakInputWords,
      dot (batchSlice (eqKernel pt) keccakInputBase keccakInputWords) (batchSlice values keccakInw keccakInputWords))
    ?_ hOut
  simp only [keccakClaims, StateT.run_bind, hrun, StateT.run_pure, Option.pure_def]
  simp only [Nat.zero_add] at hOutEq
  rw [hOutEq, hInEq]
  rfl

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6
