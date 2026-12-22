module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontTape
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.Back.Combined
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqKernel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names
public import NativeRustcVmX64.Bus.GkrModel
public import NativeVm.Math.Keccak.Facts

/-! Caller-owned buffers and placed calls for the word-evaluation batch. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.KeccakGkr
open NativeRustcVmX64.Layout.BuildFrame NativeRustcVmX64.Vm.VerifyKeccak NativeVm.Model
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region WordAt EWsAt)
open NativeRustcVm.KeccakGkr (wordEqOff scratchBytes)
open NativeRustcVm.Transcript (off off_add off_zero TStateAt tstateBytes)
open NativeRustcVm.Layout (Same)

@[expose] public section

abbrev SetSpec [Host] := Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost
abbrev SampleSpec [Host] := ∀ a s,
  Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel) (SampleChallengesPre a s) (SampleChallengesPost a s)
abbrev KernelSpec [Host] := Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost
abbrev DotSpec [Host] := Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost

/-- The spill words used from batching through the opening. -/
structure FrontSpill (m d : MachineData) : Prop where
  log : WordAt d.dmem (off (frontBase m) logOff) (UInt64.ofBitVec (reg m .rsi))
  instAddr : WordAt d.dmem (off (frontBase m) instOff) (UInt64.ofBitVec (reg m .rdx))

structure BeforeBatch (m : MachineData) (a : Region) (tr : TState) (d : MachineData) : Prop where
  frame : FrontBody m bodyOff d
  transcript : TStateAt d.dmem (reg m .rdi) a tr
  spill : FrontSpill m d
  transcriptReg : reg d .rbx = reg m .rdi
  valuesReg : reg d .r13 = reg m .r8
  valuesLen : reg d .r14 = reg m .r9
  scratchReg : reg d .rbp = keccakScratch m
  pointReg : reg d .r15 = off (frontBase m) wordPointOff
  zeroReg : reg d .r12 = 0

abbrev wordEqRegion (m : MachineData) : Region := ⟨off (keccakScratch m) wordEqOff, 3072⟩

end

public section

variable [Host] {k : Nat} {m : MachineData} {a : Region} {s : TState} {inst values : Array EW}
  {Q : MachineState → Prop}

omit [Host] in
theorem batchLocalApart (hS : StackOk m verifyKeccakStack) {i j n l : Nat}
    (hi : i + n ≤ frameSize + 8) (hj : j + l ≤ frameSize + 8)
    (hki : 0 < n) (hlj : 0 < l) (hij : i + n ≤ j ∨ j + l ≤ i) :
    NativeRustcVm.Apart (fLocal m i n).addr n (fLocal m j l).addr l := by
  have ha := off_fb_toNat hS frame_le (j := i) (by omega)
  have hb := off_fb_toNat hS frame_le (j := j) (by omega)
  unfold NativeRustcVm.Apart
  change (off (frontBase m) i).toNat + n ≤ (off (frontBase m) j).toNat ∨
    (off (frontBase m) j).toNat + l ≤ (off (frontBase m) i).toNat
  rw [ha, hb]
  omega

omit [Host] in
theorem spillSame {d d' : MachineData} (h : FrontSpill m d)
    (hs : ∀ j ∈ [logOff, instOff], Same d.dmem d'.dmem (off (frontBase m) j) 8) :
    FrontSpill m d' := ⟨NativeRustcVm.Layout.WordAt.of_same h.log (hs _ (by simp)) le_rfl,
      NativeRustcVm.Layout.WordAt.of_same h.instAddr (hs _ (by simp)) le_rfl⟩

omit [Host] in
theorem local_call_same [Kraken.Labels] {d d' : MachineData} {S o j l n z : Nat}
    (g : CallGeometry (s := s) m d a inst values S o) (hw : Writes d d' S [fLocal m l z])
    (hj : o + 8 ≤ j) (hl : o + 8 ≤ l) (hjn : j + n ≤ frameSize + 8) (hlz : l + z ≤ frameSize + 8)
    (hn : 0 < n) (hz : 0 < z) (hap : j + n ≤ l ∨ l + z ≤ j) :
    Same d.dmem d'.dmem (off (frontBase m) j) n := by
  refine callSame g (r := fLocal m j n) hw (localOk g hj hjn hn).2
    (Apart.symm' (g.localRegion hj hjn hn).2) ?_
  intro w hw'
  obtain rfl := List.mem_singleton.mp hw'
  exact ⟨(localOk g hl hlz hz).2, batchLocalApart g.outer.1 hjn hlz hn hz hap⟩

omit [Host] in
theorem changes_one {d d' : MachineData} {n : Nat} {r : Region}
    (h : Changes d d' n r.addr r.size) : Writes d d' n [r] := by
  intro q hq
  apply h
  intro h'
  rcases h' with ho | hs
  · exact hq ⟨r, List.mem_cons_of_mem _ List.mem_cons_self, ho⟩
  · exact hq ⟨_, List.mem_cons_self, hs⟩

omit [Host] in
theorem call_cover_local [Kraken.Labels] (hpre : VerifyKeccakPre a s inst values m) {j n : Nat}
    (hj : j + n ≤ 3760) : ∀ r ∈ [fLocal m j n], Within r (fLocal m 0 3760) ∨ ∃ p ∈ frontWrites m, Within r p := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact .inl (localBelowSlots hpre.1 hj)

omit [Host] in
theorem call_local_tape [Kraken.Labels] {d d' : MachineData} {S o j n : Nat}
    (g : CallGeometry (s := s) m d a inst values S o) {tr : TState}
    (hj : o + 8 ≤ j) (hn : j + n ≤ frameSize + 8) (hp : 0 < n)
    (ht : TStateAt d.dmem (reg m .rdi) a tr) (hsv : Saved d d') (hw : Writes d d' S [fLocal m j n]) :
    TStateAt d'.dmem (reg m .rdi) a tr := by
  have hw' := g.localRegion hj hn hp
  have hA := outer_areas g.outer
  refine tapeKeep g ht hsv hw ?_
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨(localOk g hj hn hp).2,
    within_apart hw'.1 (within_self (tRegion m)) (Apart.symm' (Areas.apart_stack hA transcript_mem)),
    within_apart hw'.1 (within_self a) (Areas.stack_read hA proof_mem)⟩

/-- The entry length check is unreachable for a full table-point argument. -/
theorem entry_step (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (cont : ∀ d, FrontBody m bodyOff d → TStateAt d.dmem (reg m .rdi) a s →
      (∀ r ∈ [Reg64.rdi, .rdx, .rcx, .r8, .r9], reg d r = reg m r) →
      Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b1Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨m, Kraken.Labels.label! entryLabel⟩ := by
  let E := frontEnv m m []
  have hwf : E.WF := frame_wf ⟨frame_mapped hpre.1 frame_le, frontNoWrap hpre.1⟩ (by simp) (by simp)
  have hm : Match E entryS m := match_ofMachine ⟨rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial trivial
  have hdata := hpre
  obtain ⟨_, _, _, _, _, _, _, _, _, ht, hi, hl, h4, _⟩ := hdata
  have hc : reg m .rcx = reg m .rsi := BitVec.eq_of_toNat_eq (hi.symm.trans hl)
  have hlt : (reg m .rsi).ult (4#64) = false := by
    rw [BitVec.ult, decide_eq_false]
    simpa [← hl] using Nat.not_lt_of_ge h4
  rw [hp.label (j := b0Offset) entry_at]
  refine exec_then (b0_in_code.trans hp.1 (by decide)) front_b0 hwf (by intro l hh; cases hh) hm ?_
  intro st hm' hpc
  obtain ⟨hmid, hmem⟩ := front_entry
  have hf : FrontBody m bodyOff st.data := Bd.entry_frame hpre.1 frame_le hwf hm'
    (after_eq front_b0 ▸ hmid) front_slots_le front_slots_saved (after_eq front_b0 ▸ hmem)
  have hr : ∀ r ∈ [Reg64.rdi, .rdx, .rcx, .r8, .r9], reg st.data r = reg m r := fun r hr ↦
    keeps_reg hm' (by decide +kernel) hr
  have hs : SetupSame m m st.data frameSize := sameOutside_low hwf hm' (r := 0) rfl
    (Nat.le_add_right _ _) (after_eq front_b0 ▸ hmem)
  have ht' := setup_transcript hpre ht (hm'.kept hwf) (Nat.le_add_right _ _) hs
  simp only [PcOk] at hpc
  sym_simp_at hpc
  simp only [E, Env.ofMachine_regs, hc, hlt, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ite_false] at hpc
  simp only [low_ext, Arrays.low8_replaceLow, Nat.add_assoc, b0_next] at hpc
  show Eventually (step1 Host.exe) Q ⟨st.data, st.pc⟩
  rw [hpc]
  exact cont st.data hf ht' hr

/-- Zero the word-point buffer before sampling, retaining the original arguments. -/
theorem prepare_batch (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m) (hmset : SetSpec)
    {d : MachineData} (hb : FrontBody m bodyOff d) (ht : TStateAt d.dmem (reg m .rdi) a s)
    (hr : ∀ r ∈ [Reg64.rdi, .rdx, .rcx, .r8, .r9], reg d r = reg m r)
    (cont : ∀ d', BeforeBatch m a s d' → Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b1Offset)⟩ := by
  let rs := argRest m ++ [(gotAddr "memset", 8)]
  let E := frontEnv m d rs (Host.addrOf (k + b2Offset)).toBitVec
  have gA := outer_areas hpre
  have gG := outer_got hpre
  have hg := gG.1 "memset" (by simp)
  have hrA : argsRegion m 2 ∈ outerReads m a inst values := by simp [outerReads]
  have ha := Areas.ok gA (List.mem_append_right _ hrA)
  have hApart := apart_frame (Apart.symm' (Areas.stack_read gA hrA)) hpre.1.1 frame_le
  have hG := apart_frame hg.2.2.1 hpre.1.1 frame_le
  have hAG := hg.2.2.2 _ (List.mem_map_of_mem (List.mem_append_right _ hrA))
  have hwf : E.WF := by
    refine fr_wf hb hpre.1 frame_le ?_ ?_
    · intro p hp
      simp only [rs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ha
      · exact ⟨gG.mapped (by simp), hg.2.1⟩
    · exact .cons (by
        intro p hp
        simp only [rs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact Apart.symm' hApart
        · exact Apart.symm' hG) (List.pairwise_pair.mpr (Apart.symm' hAG))
  have hm : Match E memsetS d := by
    apply Match.withKnownBytes
    · refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial ?_
      refine ⟨?_, ?_, by simp [rs, Sym.eval, Env.base, gotAddr, gotLabel], trivial⟩
      · change off (frontBase m) 3816 = rspOf m + 8#64 + 0#64
        rw [BitVec.add_zero]
        exact frame_add (m0 := m) 3808 8
      · change off (frontBase m) 3824 = rspOf m + 8#64 + 8#64
        rw [BitVec.add_assoc]
        exact frame_add (m0 := m) 3808 16
    · intro i hi
      have g : CallGeometry (s := s) m d a inst values 0 bodyOff := geom hpre hb (by decide) (by decide)
      simpa [E, rs, Sym.eval, Env.base, frameEnv, off] using (g.got [] (by simp)).byte (by simp : "memset" ∈ _) hi
  obtain ⟨hmid, hmem⟩ := front_frames.1
  refine frontBlock hp hpre.1 hb b1_in_code (by decide) front_b1 hwf hm (fun _ _ ↦ by rw [b1_next])
    (after_eq front_b1 ▸ hmid) (fun w hw ↦ ?_) fun st hf hmt hpc ↦ ?_
  · rw [← after_eq front_b1] at hw
    exact ⟨(hmem w hw).1, (hmem w hw).2.trans (by decide)⟩
  rw [← after_eq front_b1] at hmt
  have g : CallGeometry (s := s) m st.data a inst values 0 callOff := geom hpre hf (by decide) (by decide)
  have hdi : reg st.data .rdi = off (frontBase m) wordPointOff :=
    (hmt.regs .rdi (.ptr 0 1304) (by decide +kernel)).trans (eval_ptr0 wordPointOff)
  have hdx : (reg st.data .rdx).toNat = 168 := by
    rw [matchedReg hmt (r := .rdx) (v := .lit 168) (by decide +kernel)]; rfl
  have ht' := setup_transcript hpre ht (hmt.kept hwf) (by decide : 56 ≤ frameSize + 8)
    (show SetupSame m d st.data 56 by
      simpa only [off_zero, Nat.sub_zero] using frontBlockSame hwf hmt (lo := 0) (hi := 56)
        (by decide) (by decide) (fun w hw ↦ ⟨(hmem w hw).1, Nat.zero_le _, (hmem w hw).2⟩))
  have hpre' : MemsetPre st.data := by
    unfold MemsetPre
    rw [hdi, hdx]
    obtain ⟨hm, hn⟩ := localOk g (j := wordPointOff) (k := 168) (by decide) (by decide) (by decide)
    have ha := (g.localRegion (j := wordPointOff) (k := 168) (by decide) (by decide) (by decide)).2
    refine ⟨g.stack, hm, hn, ?_⟩
    change NativeRustcVm.Apart (off (frontBase m) wordPointOff) 168 (rspOf st.data) 8
    simpa [stackBelow] using (Apart.symm' ha)
  rw [b1_next] at hpc
  refine call_then hpc hmset hpre' fun fin hpc' hsp ⟨_, _, hW, hsv⟩ ↦ ?_
  rw [hdi, hdx] at hW
  have hW' : Writes st.data fin.data 0 [fLocal m wordPointOff 168] := by
    intro q hq
    apply hW
    exact fun hq' ↦ hq ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq'⟩
  have hb' := frontCallBody g (by decide) (call_cover_local hpre (j := wordPointOff) (n := 168) (by decide)) hW' hsv hsp
  have ht'' := call_local_tape g (j := wordPointOff) (n := 168) (by decide) (by decide) (by decide) ht' hsv hW'
  have hdata := hpre
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hlen, hlog, _⟩ := hdata
  have hc : reg m .rcx = reg m .rsi := BitVec.eq_of_toNat_eq (hlen.symm.trans hlog)
  have hlogAt := wordAt_write hmt (r := 0) (o := 40) (b := frontBase m) (sz := 3816) rfl
    (by decide) (v := .reg .rcx) (by decide +kernel)
  have hinstAt := wordAt_write hmt (r := 0) (o := 48) (b := frontBase m) (sz := 3816) rfl
    (by decide) (v := .reg .rdx) (by decide +kernel)
  rw [show (Sym.reg .rcx).eval E = reg d .rcx from rfl, hr _ (by simp), hc] at hlogAt
  rw [show (Sym.reg .rdx).eval E = reg d .rdx from rfl, hr _ (by simp)] at hinstAt
  have hspill := spillSame ⟨hlogAt, hinstAt⟩ (d' := fin.data) fun j hj ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> exact local_call_same g hW' (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have keep (r : Reg64) (cr : calleeSaved r = true) (v : Sym) (hv : (after b1 memsetS).reg r = some v) :=
    (hsv.1 r cr).trans (hmt.regs r v hv)
  show Eventually (step1 Host.exe) Q ⟨fin.data, fin.pc⟩
  rw [hpc']
  exact cont fin.data ⟨hb', ht'', hspill,
    (keep .rbx rfl (.reg .rdi) (by decide +kernel)).trans (hr .rdi (by simp)),
    (keep .r13 rfl (.reg .r8) (by decide +kernel)).trans (hr .r8 (by simp)),
    (keep .r14 rfl (.reg .r9) (by decide +kernel)).trans (hr .r9 (by simp)),
    (keep .rbp rfl (.load 1 0 8) (by decide +kernel)).trans (frontLoadArg hpre hb (i := 0) (by decide) [(gotAddr "memset", 8)]),
    (keep .r15 rfl (.ptr 0 1304) (by decide +kernel)).trans (eval_ptr0 wordPointOff),
    keep .r12 rfl (.lit 0) (by decide +kernel)⟩

omit [Host] in
theorem tape_writes {d d' : MachineData} {n : Nat} {r : Region}
    (h : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦
      NativeRustcVm.InRange r.addr r.size q ∨ NativeRustcVm.InRange (reg m .rdi) tstateBytes q ∨
        NativeRustcVm.InRange (stackBelow d n) n q)) : Writes d d' n [r, tRegion m] := by
  intro q hq
  apply h
  rintro (hr | ht | hs)
  · exact hq ⟨r, .tail _ (.head _), hr⟩
  · exact hq ⟨tRegion m, .tail _ (.tail _ (.head _)), ht⟩
  · exact hq ⟨_, .head _, hs⟩

omit [Host] in
theorem tape_cover_local [Kraken.Labels] (hpre : VerifyKeccakPre a s inst values m) {j n : Nat}
    (hjn : j + n ≤ 3760) : ∀ r ∈ [fLocal m j n, tRegion m],
      Within r (fLocal m 0 3760) ∨ ∃ p ∈ frontWrites m, Within r p := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inl (localBelowSlots hpre.1 hjn)
  · exact .inr ⟨_, transcript_mem, within_self _⟩

omit [Host] in
theorem tape_preserve_local [Kraken.Labels] {d d' : MachineData} {S o j l n z : Nat}
    (g : CallGeometry (s := s) m d a inst values S o) (hw : Writes d d' S [fLocal m l z, tRegion m])
    (hj : o + 8 ≤ j) (hl : o + 8 ≤ l) (hjn : j + n ≤ frameSize + 8) (hlz : l + z ≤ frameSize + 8)
    (hn : 0 < n) (hz : 0 < z) (hap : j + n ≤ l ∨ l + z ≤ j) :
    Same d.dmem d'.dmem (off (frontBase m) j) n := by
  have hl' := g.localRegion hj hjn hn
  refine callSame g (r := fLocal m j n) hw (localOk g hj hjn hn).2 (Apart.symm' hl'.2) ?_
  intro w hw'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
  rcases hw' with rfl | rfl
  · exact ⟨(localOk g hl hlz hz).2, batchLocalApart g.outer.1 hjn hlz hn hz hap⟩
  · exact ⟨(extOk g (.inl transcript_mem)).2,
      within_apart hl'.1 (within_self (tRegion m)) (Apart.symm' (Areas.apart_stack (outer_areas g.outer) transcript_mem))⟩

omit [Host] in
theorem sample_size {n : Nat} {t tr : TState} {xs : Array EW}
    (h : (sampleChallenges n).run t = some (xs, tr)) : xs.size = n :=
  Bus.Gkr.sampleChallenges_size h

/-- Sample into a local slice and keep the exact sample equation and write footprint. -/
theorem sample_local {st₀ : MachineState} {t : TState} {j n : Nat} {env : Env} {next : Int64}
    (g : CallGeometry (s := s) m st₀.data a inst values sampleChallengesStack callOff)
    (hs : SampleSpec) (hpc : PcOk env (.call NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel) next st₀)
    (hdi : reg st₀.data .rdi = reg m .rdi) (hsi : reg st₀.data .rsi = off (frontBase m) j)
    (hn : (reg st₀.data .rdx).toNat = n) (ht : TStateAt st₀.data.dmem (reg m .rdi) a t)
    (hj : bodyOff ≤ j) (hend : j + 24 * n ≤ 3760) (hn' : 0 < n)
    (cont : ∀ st xs tr, st.pc = next →
      (sampleChallenges n).run t = some (xs, tr) →
      FrontBody m bodyOff st.data → TStateAt st.data.dmem (reg m .rdi) a tr →
      EWsAt st.data.dmem (off (frontBase m) j) xs.toList →
      Writes st₀.data st.data sampleChallengesStack [fLocal m j (24 * n), tRegion m] →
      Saved st₀.data st.data → Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q st₀ := by
  have hj' : j + 24 * n ≤ frameSize + 8 := hend.trans (by decide)
  have hN : 0 < 24 * n := by omega
  have hpre' : SampleChallengesPre a t st₀.data := by
    unfold SampleChallengesPre
    rw [hdi, hsi, hn]
    exact ⟨g.stack, g.rc, ht, tapeOk g, tapeOut g hj hj' hN, tapeOutGot g hj hj' hN⟩
  refine call_then hpc (hs a t) hpre' fun st hpc' hsp hpost ↦ ?_
  unfold SampleChallengesPost at hpost
  rw [hdi, hsi, hn] at hpost
  obtain ⟨⟨xs, tr, hrun, hxs, htr⟩, hW, hsv⟩ := hpost
  have hw := tape_writes (r := fLocal m j (24 * n)) hW
  exact cont st xs tr hpc' hrun (frontCallBody g (by decide) (tape_cover_local g.outer hend) hw hsv hsp)
    htr hxs hw hsv

/-- The first challenge call samples exactly seven word-index coordinates. -/
theorem sample_words (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m) (hs : SampleSpec)
    {d : MachineData} (h : BeforeBatch m a s d)
    (cont : ∀ d' xs tr, (sampleChallenges keccakWordBits).run s = some (xs, tr) →
      BeforeBatch m a tr d' → EWsAt d'.dmem (off (frontBase m) wordPointOff) xs.toList →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b3Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b2Offset)⟩ := by
  let E := frontEnv m d [] (Host.addrOf (k + b3Offset)).toBitVec
  have hwf : E.WF := fr_wf0 h.frame hpre.1 frame_le
  have hm : Match E wordPointS d := match_ofMachine ⟨rfl, trivial⟩
    ⟨h.frame.fr.rsp_eval, h.pointReg.trans (eval_ptr0 wordPointOff).symm, trivial⟩ trivial trivial trivial
  obtain ⟨hmid, hmem⟩ := front_frames.2.1
  refine frontBlock hp hpre.1 h.frame b2_in_code (by decide) front_b2 hwf hm
    (fun _ _ ↦ by rw [b2_next]) (after_eq front_b2 ▸ hmid) (fun w hw ↦ ?_) fun st hb hmt hpc ↦ ?_
  · rw [← after_eq front_b2] at hw
    exact ⟨(hmem w hw).1, (hmem w hw).2.trans (by decide)⟩
  rw [← after_eq front_b2] at hmt
  have g : CallGeometry (s := s) m st.data a inst values sampleChallengesStack callOff :=
    geom hpre hb (by decide) (by decide +kernel)
  have hdi := (hmt.regs .rdi (.reg .rbx) (by decide +kernel)).trans h.transcriptReg
  have hsi := (hmt.regs .rsi (.ptr 0 1304) (by decide +kernel)).trans (eval_ptr0 wordPointOff)
  have hdx : (reg st.data .rdx).toNat = keccakWordBits := by
    rw [matchedReg hmt (r := .rdx) (v := .lit 7) (by decide +kernel)]; rfl
  have hP : PushOnly m d st.data := frontBlockSame hwf hmt (lo := 32) (hi := 40) (by decide) (by decide)
    (by decide +kernel)
  have hw := frontBlockSame hwf hmt (lo := 0) (hi := 40) (by decide) (by decide)
    (fun w hw ↦ ⟨(hmem w hw).1, Nat.zero_le _, (hmem w hw).2⟩)
  have ht := setup_transcript hpre h.transcript (hmt.kept hwf) (by decide : 40 ≤ frameSize + 8)
    (by simpa only [off_zero, Nat.sub_zero] using hw)
  rw [b2_next] at hpc
  refine sample_local g hs hpc hdi hsi hdx ht (by decide) (by decide) (by decide)
    fun fin xs tr hpc' hrun hfr ht' hxs hW hsv ↦ ?_
  have keep (r : Reg64) (cr : calleeSaved r = true) (hr : r ∈ [.rbx, .r13, .r14, .rbp, .r12]) :
      reg fin.data r = reg d r := (hsv.1 r cr).trans (keeps_reg hmt (by decide +kernel) hr)
  have hSp := spillSame h.spill (d' := fin.data) fun j hj ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> exact
      (push_local hpre.1 hP (by decide) (by decide)).trans
        (tape_preserve_local g hW (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
  show Eventually (step1 Host.exe) Q ⟨fin.data, fin.pc⟩
  rw [hpc']
  exact cont fin.data xs tr hrun ⟨hfr, ht', hSp,
    (keep .rbx rfl (by simp)).trans h.transcriptReg, (keep .r13 rfl (by simp)).trans h.valuesReg,
    (keep .r14 rfl (by simp)).trans h.valuesLen, (keep .rbp rfl (by simp)).trans h.scratchReg,
    (hsv.1 .r15 rfl).trans ((hmt.regs .r15 (.ptr 0 1304) (by decide +kernel)).trans (eval_ptr0 wordPointOff)),
    (keep .r12 rfl (by simp)).trans h.zeroReg⟩ hxs

omit [Host] in
theorem wordEqWithin [Kraken.Labels] (hpre : VerifyKeccakPre a s inst values m) :
    Within (wordEqRegion m) (sRegion m) :=
  within_off (Areas.ok (outer_areas hpre) (List.mem_append_left _ scratch_mem)).2
    (by decide +kernel) (by decide +kernel)

omit [Host] in
theorem wordEqOk [Kraken.Labels] {d : MachineData} {n o : Nat}
    (g : CallGeometry (s := s) m d a inst values n o) : (wordEqRegion m).Ok d.dmem :=
  within_ok (wordEqWithin g.outer) (extOk g (.inl scratch_mem))

omit [Host] in
theorem ext_local_same [Kraken.Labels] {d d' : MachineData} {n o j l : Nat}
    (g : CallGeometry (s := s) m d a inst values n o) (hw : Writes d d' n [fLocal m j l])
    (hj : o + 8 ≤ j) (hjl : j + l ≤ frameSize + 8) (hl : 0 < l)
    {r : Region} (hr : r ∈ frontWrites m ∨ r ∈ outerReads m a inst values) :
    Same d.dmem d'.dmem r.addr r.size := by
  have hl' := g.localRegion hj hjl hl
  have hA := outer_areas g.outer
  refine callSame g hw (extOk g hr).2 (Apart.symm' (extStack g hr)) ?_
  intro w hw'
  obtain rfl := List.mem_singleton.mp hw'
  exact ⟨(localOk g hj hjl hl).2, within_apart (within_self r) hl'.1
      (hr.elim (Areas.apart_stack hA) (fun h ↦ Apart.symm' (Areas.stack_read hA h)))⟩

@[expose] public section
/-- The kernel's complete 128 entries before slicing out the two batches. -/
structure WordKernel (m : MachineData) (a : Region) (tr : TState) (w : Array EW) (d : MachineData) : Prop where
  frame : FrontBody m bodyOff d
  transcript : TStateAt d.dmem (reg m .rdi) a tr
  spill : FrontSpill m d
  kernel : EWsAt d.dmem (wordEqRegion m).addr w.toList
  len : w.size = 128
  transcriptReg : reg d .rbx = reg m .rdi
  valuesReg : reg d .r13 = reg m .r8
  valuesLen : reg d .r14 = reg m .r9
  kernelReg : reg d .rbp = (wordEqRegion m).addr
end

/-- Generate the kernel in its scratch slice without changing the saved frame arguments. -/
theorem wordKernel_step (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hkernel : KernelSpec) {d : MachineData} {tr : TState} {pt : Array EW} (h : BeforeBatch m a tr d)
    (hpt : EWsAt d.dmem (off (frontBase m) wordPointOff) pt.toList) (hptlen : pt.size = keccakWordBits)
    (cont : ∀ d', WordKernel m a tr (eqKernel pt) d' → reg d' .rax = 1#64 →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b4Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b3Offset)⟩ := by
  let E := frontEnv m d [] (Host.addrOf (k + b4Offset)).toBitVec
  have hwf : E.WF := fr_wf0 h.frame hpre.1 frame_le
  have hm : Match E wordPointS d := match_ofMachine ⟨rfl, trivial⟩
    ⟨h.frame.fr.rsp_eval, h.pointReg.trans (eval_ptr0 wordPointOff).symm, trivial⟩ trivial trivial trivial
  obtain ⟨hmid, hmem⟩ := front_frames.2.2.1
  refine frontBlock hp hpre.1 h.frame b3_in_code (by decide) front_b3 hwf hm
    (fun _ _ ↦ by rw [b3_next]) (after_eq front_b3 ▸ hmid) (fun w hw ↦ ?_) fun st hb hmt hpc ↦ ?_
  · rw [← after_eq front_b3] at hw
    exact ⟨(hmem w hw).1, (hmem w hw).2.trans (by decide)⟩
  rw [← after_eq front_b3] at hmt
  have g : CallGeometry (s := s) m st.data a inst values eqKernelStack callOff :=
    geom hpre hb (by decide) (by decide +kernel)
  have hdi : reg st.data .rdi = off (frontBase m) wordPointOff :=
    (hmt.regs .rdi (.ptr 0 1304) (by decide +kernel)).trans (eval_ptr0 wordPointOff)
  have hsi : (reg st.data .rsi).toNat = 7 := by
    rw [matchedReg hmt (r := .rsi) (v := .lit 7) (by decide +kernel)]; rfl
  have hcx : (reg st.data .rcx).toNat = 128 := by
    rw [matchedReg hmt (r := .rcx) (v := .lit 128) (by decide +kernel)]; rfl
  let z : Sym := .bin .add .W64 (.lit 165888) (.reg .rbp)
  have hz : z.eval E = (wordEqRegion m).addr := by
    show 165888#64 + reg d .rbp = _
    rw [h.scratchReg, BitVec.add_comm]
    rfl
  have hdx : reg st.data .rdx = (wordEqRegion m).addr := (hmt.regs .rdx z (by decide +kernel)).trans hz
  have hbp : reg st.data .rbp = (wordEqRegion m).addr := (hmt.regs .rbp z (by decide +kernel)).trans hz
  have hl := g.localRegion (j := wordPointOff) (k := 168) (by decide) (by decide) (by decide)
  have hK := wordEqWithin hpre
  have hA := outer_areas hpre
  have hpre' : EqKernelPre st.data := by
    unfold EqKernelPre SliceOk
    rw [hdi, hsi, hcx, hdx]
    refine ⟨g.stack, by decide, ⟨localOk g (by decide) (by decide) (by decide), Apart.symm' hl.2⟩,
      ⟨wordEqOk g, within_apart hK (within_self (stackRegion st.data eqKernelStack))
        (Apart.symm' (extStack g (.inl scratch_mem)))⟩, ?_⟩
    change NativeRustcVm.Apart (fLocal m wordPointOff 168).addr 168 (wordEqRegion m).addr 3072
    exact within_apart (r := fLocal m wordPointOff 168) hl.1 hK
      (Apart.symm' (Areas.apart_stack hA scratch_mem))
  have hP : PushOnly m d st.data := frontBlockSame hwf hmt (lo := 32) (hi := 40) (by decide) (by decide)
    (by decide +kernel)
  have hpt' := NativeRustcVm.Tables.EWsAt.of_same hpt
    (push_local hpre.1 hP (j := wordPointOff) (n := 168) (by decide) (by decide))
    (by rw [Array.length_toList, hptlen]; decide)
  have hsl : slice st.data (reg st.data .rdi) (reg st.data .rsi) = pt := by
    rw [hdi]
    exact readSlice (hsi.trans hptlen.symm) hpt'
  have hw' := frontBlockSame hwf hmt (lo := 0) (hi := 40) (by decide) (by decide)
    (fun w hw ↦ ⟨(hmem w hw).1, Nat.zero_le _, (hmem w hw).2⟩)
  have ht := setup_transcript hpre h.transcript (hmt.kept hwf) (by decide : 40 ≤ frameSize + 8)
    (by simpa only [off_zero, Nat.sub_zero] using hw')
  rw [b3_next] at hpc
  refine call_then hpc hkernel hpre' fun fin hpc' hsp hpost ↦ ?_
  unfold EqKernelPost at hpost
  rw [hsi, hcx, hdx, hsl, ite_eq_left (by decide : 2 ^ 7 ≤ 128)] at hpost
  obtain ⟨⟨hax, _, hwk⟩, hW, hsv⟩ := hpost
  have hw := changes_one (r := wordEqRegion m) hW
  have hc : ∀ r ∈ [wordEqRegion m], Within r (fLocal m 0 3760) ∨ ∃ p ∈ frontWrites m, Within r p := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact .inr ⟨_, scratch_mem, hK⟩
  have hfr := frontCallBody g (by decide) hc hw hsv hsp
  have ht' := tapeKeep g ht hsv hw (by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    have hts : NativeRustcVm.Apart (tRegion m).addr (tRegion m).size (sRegion m).addr (sRegion m).size :=
      List.rel_of_pairwise_cons hA.2.1.tail (by simp [sRegion])
    exact ⟨(wordEqOk g).2, within_apart hK (within_self (tRegion m)) (Apart.symm' hts),
      within_apart hK (within_self a) (Areas.apart_read hA scratch_mem proof_mem)⟩)
  have hSp := spillSame h.spill (d' := fin.data) fun j hj ↦ by
    have hJ : bodyOff ≤ j ∧ j + 8 ≤ frameSize + 8 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> decide
    have hj' := g.localRegion hJ.1 hJ.2 (by decide)
    refine (push_local hpre.1 hP hJ.1 hJ.2).trans
      (callSame g (r := fLocal m j 8) hw (localOk g hJ.1 hJ.2 (by decide)).2 (Apart.symm' hj'.2) ?_)
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨(wordEqOk g).2, within_apart hj'.1 hK (Apart.symm' (Areas.apart_stack hA scratch_mem))⟩
  have keep (r : Reg64) (cr : calleeSaved r = true) (hr : r ∈ [.rbx, .r13, .r14]) :
      reg fin.data r = reg d r := (hsv.1 r cr).trans (keeps_reg hmt (by decide +kernel) hr)
  show Eventually (step1 Host.exe) Q ⟨fin.data, fin.pc⟩
  rw [hpc']
  exact cont fin.data ⟨hfr, ht', hSp, hwk,
    by rw [NativeVm.Math.Keccak.eqKernel_size, hptlen]; decide,
    (keep .rbx rfl (by simp)).trans h.transcriptReg, (keep .r13 rfl (by simp)).trans h.valuesReg,
    (keep .r14 rfl (by simp)).trans h.valuesLen, (hsv.1 .rbp rfl).trans hbp⟩ hax

omit [Host] in
theorem WordKernel.of_eq {w : Array EW} {tr : TState} {d d' : MachineData}
    (h : WordKernel m a tr w d) (hf : FrontBody m bodyOff d') (hd : d'.dmem = d.dmem)
    (hr : ∀ r ∈ [Reg64.rbx, .r13, .r14, .rbp], reg d' r = reg d r) : WordKernel m a tr w d' :=
  ⟨hf, hd ▸ h.transcript, ⟨hd ▸ h.spill.log, hd ▸ h.spill.instAddr⟩, hd ▸ h.kernel, h.len,
    (hr _ (by simp)).trans h.transcriptReg, (hr _ (by simp)).trans h.valuesReg,
    (hr _ (by simp)).trans h.valuesLen, (hr _ (by simp)).trans h.kernelReg⟩

theorem valuesLen (h : VerifyKeccakPre a s inst values m) :
    keccakInw + keccakInputWords ≤ (reg m .r9).toNat ∧ keccakInw + keccakInputWords ≤ values.size := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he, hl, _⟩ := h
  exact ⟨he ▸ hl, hl⟩

/-- Rejecting on an unset kernel return bit is unreachable after the exact kernel call. -/
theorem kernel_guard (hp : Placed code k) (hst : StackOk m verifyKeccakStack)
    {d : MachineData} {tr : TState} {w : Array EW} (h : WordKernel m a tr w d)
    (h1 : reg d .rax = 1#64)
    (cont : ∀ d', WordKernel m a tr w d' →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b5Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b4Offset)⟩ := by
  let E := frontEnv m d []
  have hwf : E.WF := fr_wf0 h.frame hst frame_le
  refine exec_at (infix_of b4_in_code (by decide) hp) front_b4 hwf nofun rfl
    (frontMatchBody h.frame) fun st hm hpc ↦ ?_
  have hf : FrontBody m bodyOff st.data :=
    h.frame.of_read hwf hm (by decide +kernel) front_slots_le (by decide +kernel)
  have hd := hm.dmem_eq hwf (by decide +kernel)
  have hx : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)).eval E = false := by
    simp only [SBool.eval, Sym.eval, E, Env.ofMachine_regs, show d.regs.get64 .rax = 1#64 from h1]
    decide
  simp only [PcOk, hx, Bool.false_eq_true, ite_false, Nat.add_assoc, b4_next] at hpc
  show Eventually (step1 Host.exe) Q ⟨st.data, st.pc⟩
  rw [hpc]
  exact cont _ (h.of_eq hf hd (fun r hr ↦ keeps_reg hm (by decide +kernel) hr))

/-- Both length guards fall through for a complete table evaluation. -/
theorem length_guard (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    {d : MachineData} (hb : FrontBody m bodyOff d) (hv : reg d .r14 = reg m .r9)
    {b : List Directive} {i j limit : Nat} {T : SState} (hplace : b.IsInfixAt code i) (hne : b ≠ [])
    (hrun : exec b bodyS = some (T, .cond (.cmp .ult .W64 (.reg .r14) (.lit limit)) label_1))
    (hnext : i + b.length = j) (hlen : limit ≤ keccakInw + keccakInputWords) (hmid : MidOk frameSize bodyOff frontSlots T = true)
    (hmem : T.mem = []) (hk : Keeps T [.rbx, .r13, .r14, .rbp])
    (cont : ∀ d', FrontBody m bodyOff d' → d'.dmem = d.dmem →
      (∀ r ∈ [.rbx, .r13, .r14, .rbp], reg d' r = reg d r) →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + j)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + i)⟩ := by
  let E := frontEnv m d []
  have hwf : E.WF := fr_wf0 hb hpre.1 frame_le
  refine exec_at (infix_of hplace hne hp) hrun hwf nofun rfl (frontMatchBody hb) fun st hm hpc ↦ ?_
  have hlt : (SBool.cmp .ult .W64 (.reg .r14) (.lit limit)).eval E = false := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
    change decide ((reg d .r14).toNat < limit % 2 ^ 64) = false
    have hsmall : keccakInw + keccakInputWords < 2 ^ 64 := by decide
    rw [hv, Nat.mod_eq_of_lt (by omega : limit < 2 ^ 64), decide_eq_false]
    have := (valuesLen hpre).1
    omega
  simp only [PcOk, hlt, Bool.false_eq_true, ite_false, Nat.add_assoc, hnext] at hpc
  show Eventually (step1 Host.exe) Q ⟨st.data, st.pc⟩
  rw [hpc]
  exact cont _ (hb.of_read hwf hm hmid front_slots_le hmem) (hm.dmem_eq hwf hmem)
    (fun r hr ↦ keeps_reg hm hk hr)

@[expose] def batchSlice (xs : Array EW) (start n : Nat) : Array EW :=
  (Array.range n).map fun i ↦ xs.getD (start + i) 0

omit [Host] in
theorem batchSlice_size (xs : Array EW) (start n : Nat) : (batchSlice xs start n).size = n := by
  simp [batchSlice]

omit [Host] in
theorem batchSlice_extract {xs : Array EW} {j n : Nat} (hn : j + n ≤ xs.size) :
    batchSlice xs j n = xs.extract j (j + n) := by
  apply Array.ext
  · simp [batchSlice, Array.size_extract, Nat.min_eq_left hn]
  · intro i hi _
    have h : i < n := by simpa only [batchSlice_size] using hi
    have hj : j + i < xs.size := by omega
    simp [batchSlice, hj, Array.getD_eq_getD_getElem?]

omit [Host] in
theorem sliceData {d : DataMem} {p : BitVec 64} {xs : Array EW} {j n : Nat}
    (h : EWsAt d p xs.toList) (hn : j + n ≤ xs.size) :
    EWsAt d (off p (24 * j)) (batchSlice xs j n).toList := by
  rw [NativeRustcVm.ewsAt_iff]
  intro i hi
  have hin : i < n := by simpa only [Array.length_toList, batchSlice_size] using hi
  rw [Array.getElem_toList]
  have he : (batchSlice xs j n)[i] = xs.getD (j + i) 0 := by simp [batchSlice]
  rw [he, off_add, show 24 * j + 24 * i = 24 * (j + i) by omega]
  exact ewsAt_getD h (by omega)

/-- Both dot sites use cubic sret and immutable slices of the same kernel and table. -/
theorem dot_batch {st : MachineState} {env : Env} {next : Int64} {w : Array EW} {i j p n : Nat}
    (g : CallGeometry (s := s) m st.data a inst values dotStack callOff)
    (hdot : DotSpec) (hpc : PcOk env (.call NativeRustcVmX64.Vm.Dot.entryLabel) next st)
    (hw : EWsAt st.data.dmem (wordEqRegion m).addr w.toList) (hwN : w.size = 128)
    (hjn : j + n ≤ 128) (hpn : p + n ≤ values.size) (hn : 0 < n)
    (hi : bodyOff ≤ i) (hi' : i + 24 ≤ 3760)
    (hd : reg st.data .rdi = off (frontBase m) i)
    (hs : reg st.data .rsi = off (wordEqRegion m).addr (24 * j)) (hl : (reg st.data .rdx).toNat = n)
    (hx : reg st.data .rcx = off (reg m .r8) (24 * p)) (hc : (reg st.data .r8).toNat = n)
    (cont : ∀ st', st'.pc = next → FrontBody m bodyOff st'.data →
      NativeRustcVm.EWAt st'.data.dmem (off (frontBase m) i) (dot (batchSlice w j n) (batchSlice values p n)) →
      Writes st.data st'.data dotStack [fLocal m i 24] → Saved st.data st'.data →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  let vr := ewsRegion (reg m .r8) values.size
  have hvr : vr ∈ outerReads m a inst values := by simp [vr, outerReads]
  have hd0 := g.outer
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv, _, _⟩ := hd0
  have hv' : EWsAt st.data.dmem vr.addr values.toList :=
    NativeRustcVm.Tables.EWsAt.of_same hv (front_read g.outer g.frame hvr) (by simp [vr, ewsRegion])
  have hA := outer_areas g.outer
  have ha := wordEqOk g
  have hb := extOk g (.inr hvr)
  have hQa : Within (ewsRegion (off (wordEqRegion m).addr (24 * j)) n) (wordEqRegion m) := by
    have hpos : 24 * j < 3072 := by omega
    exact within_off ha.2 hpos (by omega)
  have hQb : Within (ewsRegion (off (reg m .r8) (24 * p)) n) vr := by
    have hpos : 24 * p < vr.size := by simp only [vr, ewsRegion]; omega
    exact within_off hb.2 hpos (by show 24 * p + 24 * n ≤ 24 * values.size; omega)
  have hd' := g.localRegion (j := i) (k := 24) hi (hi'.trans (by decide)) (by decide)
  have hsk := within_apart (wordEqWithin g.outer) (within_self (stackRegion st.data dotStack))
    (Apart.symm' (extStack g (.inl scratch_mem)))
  have hP : DotPre st.data := by
    unfold DotPre SliceOk EWResultOk EWResultApart
    rw [hd, hs, hl, hx, hc]
    exact ⟨g.stack, ⟨within_ok hQa ha, within_apart hQa (within_self (stackRegion st.data dotStack)) hsk⟩,
      ⟨within_ok hQb hb, within_apart hQb (within_self (stackRegion st.data dotStack))
        (Apart.symm' (extStack g (.inr hvr)))⟩,
      ⟨localOk g hi (hi'.trans (by decide)) (by decide), Apart.symm' hd'.2⟩,
      within_apart hd'.1 ⟨(wordEqWithin g.outer).1.trans hQa.1, hQa.2.trans (wordEqWithin g.outer).2⟩
        (Apart.symm' (Areas.apart_stack hA scratch_mem)),
      within_apart hd'.1 hQb (Areas.stack_read hA hvr), by simpa using hn⟩
  have hX : slice st.data (reg st.data .rsi) (reg st.data .rdx) = batchSlice w j n := by
    rw [hs]
    exact readSlice (hl.trans (batchSlice_size ..).symm) (sliceData hw (by omega))
  have hY : slice st.data (reg st.data .rcx) (reg st.data .r8) = batchSlice values p n := by
    rw [hx]
    exact readSlice (hc.trans (batchSlice_size ..).symm) (sliceData hv' hpn)
  refine call_then hpc hdot hP fun st' hpc' hsp hpost ↦ ?_
  unfold DotPost at hpost
  rw [hd, hX, hY] at hpost
  obtain ⟨hv, hW, hsv⟩ := hpost
  have hw' := changes_one (r := fLocal m i 24) hW
  exact cont st' hpc' (frontCallBody g (by decide) (call_cover_local g.outer hi') hw' hsv hsp) hv hw' hsv

end
end NativeRustcVmX64.KeccakGkr.VerifyKeccak
