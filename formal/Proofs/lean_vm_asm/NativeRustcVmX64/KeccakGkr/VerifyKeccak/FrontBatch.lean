module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontTape
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.Back.Combined
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Powers.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names
public import NativeRustcVmX64.Bus.GkrModel
public import NativeVm.Math.Keccak.Facts
public import NativeVm.Math.Tables.Model

/-! Caller-owned buffers and placed calls for the word-evaluation batch. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.KeccakGkr
open NativeRustcVmX64.Layout.BuildFrame NativeRustcVmX64.Vm.VerifyKeccak NativeVm.Model
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region WordAt EWsAt EWAt)
open NativeRustcVm.KeccakGkr (wordWeightsOff scratchBytes)
open NativeRustcVm.Transcript (off off_add off_zero TStateAt tstateBytes)
open NativeRustcVm.Layout (Same)

@[expose] public section

abbrev SqueezeSpec [Host] := ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel)
  (SqueezePre sp) (SqueezePost sp)
abbrev SampleSpec [Host] := ∀ a s,
  Spec (Labels.label NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel) (SampleChallengesPre a s) (SampleChallengesPost a s)
abbrev PowersSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.Powers.entryLabel) PowersPre PowersPost
abbrev DotSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost

/-- The spill words used from batching through the opening. -/
structure FrontSpill (m d : MachineData) : Prop where
  log : WordAt d.dmem (off (frontBase m) logOff) (UInt64.ofBitVec (reg m .rsi))
  instAddr : WordAt d.dmem (off (frontBase m) instOff) (UInt64.ofBitVec (reg m .rdx))

/-- The batching challenge squeezed into its local, before its powers. -/
structure Challenged (m : MachineData) (a : Region) (tr : TState) (c : EW) (d : MachineData) : Prop where
  frame : FrontBody m bodyOff d
  transcript : TStateAt d.dmem (reg m .rdi) a tr
  spill : FrontSpill m d
  challenge : EWAt d.dmem (off (frontBase m) challengeOff) c
  transcriptReg : reg d .rbx = reg m .rdi
  valuesReg : reg d .r13 = reg m .r8
  valuesLen : reg d .r12 = reg m .r9
  scratchReg : reg d .rbp = keccakScratch m
  challengeReg : reg d .r14 = off (frontBase m) challengeOff

/-- The output words, then the input words, each weighed by a power of the challenge. -/
abbrev wordCount : Nat := keccakOutputWords + keccakInputWords

abbrev wordEqRegion (m : MachineData) : Region := ⟨off (keccakScratch m) wordWeightsOff, 24 * wordCount⟩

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
theorem local_call_same [Labels] {d d' : MachineData} {S o j l n z : Nat}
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
theorem call_cover_local [Labels] (hpre : VerifyKeccakPre a s inst values m) {j n : Nat}
    (hj : j + n ≤ 3616) : ∀ r ∈ [fLocal m j n], Within r (fLocal m 0 3616) ∨ ∃ p ∈ frontWrites m, Within r p := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact .inl (localBelowSlots hpre.1 hj)

omit [Host] in
theorem call_local_tape [Labels] {d d' : MachineData} {S o j n : Nat}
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
theorem tape_cover_local [Labels] (hpre : VerifyKeccakPre a s inst values m) {j n : Nat}
    (hjn : j + n ≤ 3616) : ∀ r ∈ [fLocal m j n, tRegion m],
      Within r (fLocal m 0 3616) ∨ ∃ p ∈ frontWrites m, Within r p := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inl (localBelowSlots hpre.1 hjn)
  · exact .inr ⟨_, transcript_mem, within_self _⟩

omit [Host] in
theorem tape_preserve_local [Labels] {d d' : MachineData} {S o j l n z : Nat}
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
    (hj : bodyOff ≤ j) (hend : j + 24 * n ≤ 3616) (hn' : 0 < n)
    (cont : ∀ st xs tr, st.pc = next →
      (sampleChallenges n).run t = some (xs, tr) →
      FrontBody m bodyOff st.data → TStateAt st.data.dmem (reg m .rdi) a tr →
      EWsAt st.data.dmem (off (frontBase m) j) xs.toList →
      Writes st₀.data st.data sampleChallengesStack [fLocal m j (24 * n), tRegion m] →
      Saved st₀.data st.data → Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q st₀ := by
  have hj' : j + 24 * n ≤ frameSize + 8 := hend.trans (by native_decide)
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
  exact cont st xs tr hpc' hrun (frontCallBody g (by native_decide) (tape_cover_local g.outer hend) hw hsv hsp)
    htr hxs hw hsv

/-- Squeeze into a local slot and keep the exact challenge, transcript and write footprint. -/
theorem squeeze_local {st₀ : MachineState} {t : TState} {j : Nat} {env : Env} {next : Int64}
    (g : CallGeometry (s := s) m st₀.data a inst values squeezeStack callOff)
    (hsq : SqueezeSpec) (hpc : PcOk env (.call NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) next st₀)
    (hdi : reg st₀.data .rdi = off (frontBase m) j) (hsi : reg st₀.data .rsi = reg m .rdi)
    (ht : TStateAt st₀.data.dmem (reg m .rdi) a t) (hj : bodyOff ≤ j) (hend : j + 24 ≤ 3616)
    (cont : ∀ st c tr, st.pc = next → sampleChallenge.run t = some (c, tr) →
      FrontBody m bodyOff st.data → TStateAt st.data.dmem (reg m .rdi) a tr →
      EWAt st.data.dmem (off (frontBase m) j) c →
      Writes st₀.data st.data squeezeStack [fLocal m j 24, tRegion m] →
      Saved st₀.data st.data → Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q st₀ := by
  have hj' : j + 24 ≤ frameSize + 8 := hend.trans (by native_decide)
  have tok := tapeOk g
  have ho := tapeOut g hj hj' (by native_decide)
  have hs := ht.footprint.1
  have hsz : NativeRustcVm.Transcript.spongeBytes ≤ tstateBytes := by native_decide
  have hpre' : SqueezePre t.sponge st₀.data := by
    unfold SqueezePre
    rw [hdi, hsi]
    refine ⟨g.stack, g.rc,
      ⟨fun i hi ↦ hs.1 i (Nat.lt_of_lt_of_le hi hsz), ?_, ?_, ?_⟩, ht.sponge, ho.1, ho.2.1, ?_,
        ho.2.2.2.2.2, ho.2.2.2.2.1, ?_⟩
    · have hs' := hs.2
      change (reg m .rdi).toNat + tstateBytes ≤ 2 ^ 64 at hs'
      change (reg m .rdi).toNat + NativeRustcVm.Transcript.spongeBytes ≤ 2 ^ 64
      exact Nat.le_trans (Nat.add_le_add_left hsz _) hs'
    · exact (NativeRustcVm.Apart.mono_right (Apart.symm' tok.1) (Nat.le_refl _)
        (Nat.add_le_add_left hsz _)).symm
    · exact (NativeRustcVm.Apart.mono_right (Apart.symm' tok.2.2) (Nat.le_refl _)
        (Nat.add_le_add_left hsz _)).symm
    · exact NativeRustcVm.Apart.mono_right ho.2.2.1 (Nat.le_refl _) (Nat.add_le_add_left hsz _)
    · refine (g.got [⟨reg m .rdi, NativeRustcVm.Transcript.spongeBytes⟩, fLocal m j 24, rcRegion] ?_).symbols
        (by simp)
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨_, .tail _ (List.mem_append_left _ transcript_mem), le_rfl, Nat.add_le_add_left hsz _⟩
      · exact ⟨_, List.mem_cons_self, (g.localRegion hj hj' (by native_decide)).1⟩
      · exact ⟨_, .tail _ (List.mem_append_right _ rc_mem), within_self _⟩
  refine call_then hpc (hsq t.sponge) hpre' fun st hpc' hsp hpost ↦ ?_
  obtain ⟨hc, hsp', hso, hsv⟩ := hpost
  rw [hdi] at hc
  rw [hsi] at hsp'
  rw [hdi, hsi] at hso
  have hw := tape_writes (m := m) (r := fLocal m j 24) (NativeRustcVm.SameOutside.mono hso fun _ hq ↦
    hq.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl (inRange_mono' h hsz))) (.inr ∘ .inr))
  have ht' := tapeSqueeze g ht hsv (r := fLocal m j 24) hso ⟨ho.2.1, ho.2.2.1, ho.2.2.2.1⟩ hsp'
  exact cont st t.sponge.squeeze.1 { t with sponge := t.sponge.squeeze.2 } hpc' rfl
    (frontCallBody g (by native_decide) (tape_cover_local g.outer hend) hw hsv hsp) ht' hc hw hsv

/-- The entry check falls through for a full instance point; the prologue then squeezes the
batching challenge, keeping the original arguments. -/
theorem entry_step (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m) (hsq : SqueezeSpec)
    (cont : ∀ d c tr, sampleChallenge.run s = some (c, tr) → Challenged m a tr c d →
      Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨m, Labels.label entryLabel⟩ := by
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
  refine exec_then (b0_in_code.trans hp.1 (by native_decide)) front_b0 hwf (by intro l hh; cases hh) hm ?_
  intro st0 hm0 hpc0
  have hd0 : st0.data.dmem = m.dmem := hm0.dmem_eq hwf front_check.2
  have hr0 : ∀ r ∈ [Reg64.rdi, .rdx, .rcx, .r8, .r9], reg st0.data r = reg m r := fun r hr ↦
    keeps_reg hm0 (by native_decide) hr
  have hf0 : Frame m frameSize [] frameSize st0.data :=
    Frame.of_block Frame.entry hwf hm0 (after_eq front_b0 ▸ front_check.1) (by simp)
  simp only [PcOk] at hpc0
  sym_simp_at hpc0
  simp only [E, Env.ofMachine_regs, hc, hlt, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ite_false] at hpc0
  simp only [low_ext, Arrays.low8_replaceLow, Nat.add_assoc, b0_next] at hpc0
  show Eventually (step1 Host.exe) Q ⟨st0.data, st0.pc⟩
  rw [hpc0]
  let E1 := frontEnv m st0.data (argRest m) (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  have hwf1 : E1.WF := frontWfArgsKept hpre hf0.kept
  have hm1 : Match E1 squeezeS st0.data := match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf0.rsp_eval, trivial⟩
    trivial trivial ⟨arg_alias 0, arg_alias 1, trivial⟩
  refine exec_then (b1_in_code.trans hp.1 (by native_decide)) front_b1 hwf1 (fun _ _ ↦ rfl) hm1
    fun st1 hm1' hpc1 ↦ ?_
  rw [← after_eq front_b1] at hm1'
  obtain ⟨hpro, hpw⟩ := front_entry
  have hlow : SetupSame m st0.data st1.data frameSize :=
    sameOutside_low hwf1 hm1' (r := 0) rfl (Nat.le_add_right _ _) hpw
  have hb1 : FrontBody m callOff st1.data :=
    ⟨Frame.of_prologue hf0 hwf1 hm1' hpro front_slots_le front_slots_saved, by
      rw [← hd0]
      exact hlow.mono fun _ h ↦ Or.inr (inRange_frame_stack hpre.1.2.1 hpre.1.1 frame_le h)⟩
  rw [Nat.add_assoc, b1_next] at hpc1
  have g : CallGeometry (s := s) m st1.data a inst values squeezeStack callOff :=
    geom hpre hb1 (by native_decide) (by native_decide)
  have ht1 := setup_transcript hpre (by rw [hd0]; exact ht) (hm1'.kept hwf1) (Nat.le_add_right _ _) hlow
  have hdi : reg st1.data .rdi = off (frontBase m) challengeOff :=
    (hm1'.regs .rdi (.ptr 0 128) (by native_decide)).trans (eval_ptr0 challengeOff)
  have hsi : reg st1.data .rsi = reg m .rdi :=
    (hm1'.regs .rsi (.reg .rdi) (by native_decide)).trans (hr0 .rdi (by simp))
  have hlogAt := wordAt_write hm1' (r := 0) (o := 40) (b := frontBase m) (sz := 3672) rfl
    (by native_decide) (v := .reg .rcx) (by native_decide)
  have hinstAt := wordAt_write hm1' (r := 0) (o := 48) (b := frontBase m) (sz := 3672) rfl
    (by native_decide) (v := .reg .rdx) (by native_decide)
  rw [show (Sym.reg .rcx).eval E1 = reg st0.data .rcx from rfl, hr0 _ (by simp), hc] at hlogAt
  rw [show (Sym.reg .rdx).eval E1 = reg st0.data .rdx from rfl, hr0 _ (by simp)] at hinstAt
  have hArg : E1.load 1 0 8 = stackArg m 0 :=
    frontLoadArgOf hpre (by rw [hd0]; exact fun _ _ ↦ rfl) (i := 0) (by native_decide)
  refine squeeze_local g hsq hpc1 hdi hsi ht1 (by native_decide) (by native_decide)
    fun st2 c tr hpc2 hrun hfr ht2 hch hW hsv ↦ ?_
  have hSp := spillSame ⟨hlogAt, hinstAt⟩ (d' := st2.data) fun j hj ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> exact tape_preserve_local g hW (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have keep (r : Reg64) (cr : calleeSaved r = true) (v : Sym) (hv : (after b1 squeezeS).reg r = some v) :=
    (hsv.1 r cr).trans (hm1'.regs r v hv)
  show Eventually (step1 Host.exe) Q ⟨st2.data, st2.pc⟩
  rw [hpc2]
  exact cont st2.data c tr hrun ⟨hfr, ht2, hSp, hch,
    (keep .rbx rfl (.reg .rdi) (by native_decide)).trans (hr0 .rdi (by simp)),
    (keep .r13 rfl (.reg .r8) (by native_decide)).trans (hr0 .r8 (by simp)),
    (keep .r12 rfl (.reg .r9) (by native_decide)).trans (hr0 .r9 (by simp)),
    (keep .rbp rfl (.load 1 0 8) (by native_decide)).trans hArg,
    (keep .r14 rfl (.ptr 0 128) (by native_decide)).trans (eval_ptr0 challengeOff)⟩

omit [Host] in
theorem wordEqWithin [Labels] (hpre : VerifyKeccakPre a s inst values m) :
    Within (wordEqRegion m) (sRegion m) :=
  within_off (Areas.ok (outer_areas hpre) (List.mem_append_left _ scratch_mem)).2
    (by native_decide) (by native_decide)

omit [Host] in
theorem wordEqOk [Labels] {d : MachineData} {n o : Nat}
    (g : CallGeometry (s := s) m d a inst values n o) : (wordEqRegion m).Ok d.dmem :=
  within_ok (wordEqWithin g.outer) (extOk g (.inl scratch_mem))

omit [Host] in
theorem ext_local_same [Labels] {d d' : MachineData} {n o j l : Nat}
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
/-- The challenge's powers in their scratch slice, before slicing out the two batches. -/
structure WordKernel (m : MachineData) (a : Region) (tr : TState) (w : Array EW) (d : MachineData) : Prop where
  frame : FrontBody m bodyOff d
  transcript : TStateAt d.dmem (reg m .rdi) a tr
  spill : FrontSpill m d
  kernel : EWsAt d.dmem (wordEqRegion m).addr w.toList
  len : w.size = wordCount
  transcriptReg : reg d .rbx = reg m .rdi
  valuesReg : reg d .r13 = reg m .r8
  valuesLen : reg d .r12 = reg m .r9
  kernelReg : reg d .rbp = (wordEqRegion m).addr
  scratchReg : reg d .r15 = keccakScratch m
end

/-- Write the challenge's powers into their scratch slice without changing the saved frame arguments. -/
theorem powers_step (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hpow : PowersSpec) {d : MachineData} {tr : TState} {c : EW} (h : Challenged m a tr c d)
    (cont : ∀ d', WordKernel m a tr (powers c wordCount) d' →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b3Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b2Offset)⟩ := by
  let E := frontEnv m d [] (Host.addrOf (k + b3Offset)).toBitVec
  have hwf : E.WF := fr_wf0 h.frame hpre.1 frame_le
  have hm : Match E challengeS d := match_ofMachine ⟨rfl, trivial⟩
    ⟨h.frame.fr.rsp_eval, h.challengeReg.trans (eval_ptr0 challengeOff).symm, trivial⟩ trivial trivial trivial
  obtain ⟨hmid, hmem⟩ := front_frames.1
  refine frontBlock hp hpre.1 h.frame b2_in_code (by native_decide) front_b2 hwf hm
    (fun _ _ ↦ by rw [b2_next]) (after_eq front_b2 ▸ hmid) (fun w hw ↦ ?_) fun st hb hmt hpc ↦ ?_
  · rw [← after_eq front_b2] at hw
    exact ⟨(hmem w hw).1, (hmem w hw).2.trans (by native_decide)⟩
  rw [← after_eq front_b2] at hmt
  have g : CallGeometry (s := s) m st.data a inst values powersStack callOff :=
    geom hpre hb (by native_decide) (by native_decide)
  have hdi : reg st.data .rdi = off (frontBase m) challengeOff :=
    (hmt.regs .rdi (.ptr 0 128) (by native_decide)).trans (eval_ptr0 challengeOff)
  have hdx : (reg st.data .rdx).toNat = wordCount := by
    rw [matchedReg hmt (r := .rdx) (v := .lit 63) (by native_decide)]; rfl
  let z : Sym := .bin .add .W64 (.lit 165888) (.reg .rbp)
  have hz : z.eval E = (wordEqRegion m).addr := by
    show 165888#64 + reg d .rbp = _
    rw [h.scratchReg, BitVec.add_comm]
    rfl
  have hsi : reg st.data .rsi = (wordEqRegion m).addr := (hmt.regs .rsi z (by native_decide)).trans hz
  have hbp : reg st.data .rbp = (wordEqRegion m).addr := (hmt.regs .rbp z (by native_decide)).trans hz
  have h15 : reg st.data .r15 = keccakScratch m :=
    (hmt.regs .r15 (.reg .rbp) (by native_decide)).trans h.scratchReg
  have hl := g.localRegion (j := challengeOff) (k := 24) (by native_decide) (by native_decide) (by native_decide)
  have hK := wordEqWithin hpre
  have hA := outer_areas hpre
  have hpre' : PowersPre st.data := by
    unfold PowersPre SliceOk EWResultOk EWResultApart Readable OffStack
    rw [hdi, hsi, hdx]
    exact ⟨g.stack, ⟨wordEqOk g, within_apart hK (within_self (stackRegion st.data powersStack))
        (Apart.symm' (extStack g (.inl scratch_mem)))⟩,
      ⟨localOk g (by native_decide) (by native_decide) (by native_decide), Apart.symm' hl.2⟩,
      within_apart (r := fLocal m challengeOff 24) hl.1 hK (Apart.symm' (Areas.apart_stack hA scratch_mem))⟩
  have hP : PushOnly m d st.data := frontBlockSame hwf hmt (lo := 32) (hi := 40) (by native_decide) (by native_decide)
    (by native_decide)
  have hc := NativeRustcVm.Layout.EWAt.of_same h.challenge
    (push_local hpre.1 hP (j := challengeOff) (n := 24) (by native_decide) (by native_decide)) le_rfl
  have hw' := frontBlockSame hwf hmt (lo := 0) (hi := 40) (by native_decide) (by native_decide)
    (fun w hw ↦ ⟨(hmem w hw).1, Nat.zero_le _, (hmem w hw).2⟩)
  have ht := setup_transcript hpre h.transcript (hmt.kept hwf) (by decide : 40 ≤ frameSize + 8)
    (by simpa only [off_zero, Nat.sub_zero] using hw')
  rw [b2_next] at hpc
  refine call_then hpc hpow hpre' fun fin hpc' hsp hpost ↦ ?_
  unfold PowersPost at hpost
  rw [hdi, hsi, hdx, NativeRustcVm.ewOf_of_ewAt hc] at hpost
  obtain ⟨hwk, hW, hsv⟩ := hpost
  have hw := changes_one (r := wordEqRegion m) hW
  have hcov : ∀ r ∈ [wordEqRegion m], Within r (fLocal m 0 3616) ∨ ∃ p ∈ frontWrites m, Within r p := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact .inr ⟨_, scratch_mem, hK⟩
  have hfr := frontCallBody g (by native_decide) hcov hw hsv hsp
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
      rcases hj with rfl | rfl <;> native_decide
    have hj' := g.localRegion hJ.1 hJ.2 (by native_decide)
    refine (push_local hpre.1 hP hJ.1 hJ.2).trans
      (callSame g (r := fLocal m j 8) hw (localOk g hJ.1 hJ.2 (by native_decide)).2 (Apart.symm' hj'.2) ?_)
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨(wordEqOk g).2, within_apart hj'.1 hK (Apart.symm' (Areas.apart_stack hA scratch_mem))⟩
  have keep (r : Reg64) (cr : calleeSaved r = true) (hr : r ∈ [.rbx, .r13, .r12]) :
      reg fin.data r = reg d r := (hsv.1 r cr).trans (keeps_reg hmt (by native_decide) hr)
  show Eventually (step1 Host.exe) Q ⟨fin.data, fin.pc⟩
  rw [hpc']
  exact cont fin.data ⟨hfr, ht', hSp, hwk, NativeVm.Math.Tables.powers_size _ _,
    (keep .rbx rfl (by simp)).trans h.transcriptReg, (keep .r13 rfl (by simp)).trans h.valuesReg,
    (keep .r12 rfl (by simp)).trans h.valuesLen, (hsv.1 .rbp rfl).trans hbp, (hsv.1 .r15 rfl).trans h15⟩

omit [Host] in
theorem WordKernel.of_eq {w : Array EW} {tr : TState} {d d' : MachineData}
    (h : WordKernel m a tr w d) (hf : FrontBody m bodyOff d') (hd : d'.dmem = d.dmem)
    (hr : ∀ r ∈ [Reg64.rbx, .r13, .r12, .rbp, .r15], reg d' r = reg d r) : WordKernel m a tr w d' :=
  ⟨hf, hd ▸ h.transcript, ⟨hd ▸ h.spill.log, hd ▸ h.spill.instAddr⟩, hd ▸ h.kernel, h.len,
    (hr _ (by simp)).trans h.transcriptReg, (hr _ (by simp)).trans h.valuesReg,
    (hr _ (by simp)).trans h.valuesLen, (hr _ (by simp)).trans h.kernelReg,
    (hr _ (by simp)).trans h.scratchReg⟩

theorem valuesLen (h : VerifyKeccakPre a s inst values m) :
    keccakInw + keccakInputWords ≤ (reg m .r9).toNat ∧ keccakInw + keccakInputWords ≤ values.size := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he, hl, _⟩ := h
  exact ⟨he ▸ hl, hl⟩

/-- Both length guards fall through for a complete table evaluation. -/
theorem length_guard (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    {d : MachineData} (hb : FrontBody m bodyOff d)
    {b : List Directive} {i j : Nat} {c : SBool} {T : SState} (hplace : b.IsInfixAt code i) (hne : b ≠ [])
    (hrun : exec b bodyS = some (T, .cond c label_3))
    (hnext : i + b.length = j) (hc : c.eval (frontEnv m d []) = false)
    (hmid : MidOk frameSize bodyOff frontSlots T = true)
    (hmem : T.mem = []) (hk : Keeps T [.rbx, .r13, .r12, .rbp, .r15])
    (cont : ∀ d', FrontBody m bodyOff d' → d'.dmem = d.dmem →
      (∀ r ∈ [.rbx, .r13, .r12, .rbp, .r15], reg d' r = reg d r) →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + j)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + i)⟩ := by
  let E := frontEnv m d []
  have hwf : E.WF := fr_wf0 hb hpre.1 frame_le
  refine exec_at (infix_of hplace hne hp) hrun hwf nofun rfl (frontMatchBody hb) fun st hm hpc ↦ ?_
  have hc' : c.eval E = false := hc
  simp only [PcOk, hc', Bool.false_eq_true, ite_false, Nat.add_assoc, hnext] at hpc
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
    (hw : EWsAt st.data.dmem (wordEqRegion m).addr w.toList) (hwN : w.size = wordCount)
    (hjn : j + n ≤ wordCount) (hpn : p + n ≤ values.size) (hn : 0 < n)
    (hi : bodyOff ≤ i) (hi' : i + 24 ≤ 3616)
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
    have hpos : 24 * j < 24 * wordCount := by omega
    exact within_off ha.2 hpos (by omega)
  have hQb : Within (ewsRegion (off (reg m .r8) (24 * p)) n) vr := by
    have hpos : 24 * p < vr.size := by simp only [vr, ewsRegion]; omega
    exact within_off hb.2 hpos (by show 24 * p + 24 * n ≤ 24 * values.size; omega)
  have hd' := g.localRegion (j := i) (k := 24) hi (hi'.trans (by native_decide)) (by native_decide)
  have hsk := within_apart (wordEqWithin g.outer) (within_self (stackRegion st.data dotStack))
    (Apart.symm' (extStack g (.inl scratch_mem)))
  have hP : DotPre st.data := by
    unfold DotPre SliceOk EWResultOk EWResultApart
    rw [hd, hs, hl, hx, hc]
    exact ⟨g.stack, ⟨within_ok hQa ha, within_apart hQa (within_self (stackRegion st.data dotStack)) hsk⟩,
      ⟨within_ok hQb hb, within_apart hQb (within_self (stackRegion st.data dotStack))
        (Apart.symm' (extStack g (.inr hvr)))⟩,
      ⟨localOk g hi (hi'.trans (by native_decide)) (by native_decide), Apart.symm' hd'.2⟩,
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
  exact cont st' hpc' (frontCallBody g (by native_decide) (call_cover_local g.outer hi') hw' hsv hsp) hv hw' hsv

end
end NativeRustcVmX64.KeccakGkr.VerifyKeccak
