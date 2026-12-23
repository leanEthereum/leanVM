module

public import NativeRustcVmX64.Ring.Switch.Basic
public import Bridge.Elf.X64.Spec.Mem
public import NativeRustcVmX64.KeccakGkr.Common
public import NativeRustcVm.Transcript.Update

/-! `ring_switch` clears and samples `f` and `g`, calls the coefficient and target routines,
and copies the target into `RingW`. The compiled call has no failure branch. -/

namespace NativeRustcVmX64.Ring.Switch

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.RingSwitch NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Ring

public section

variable [Host] {m : MachineData} {a : NativeRustcVm.Region} {s : TState} {k : Nat}

private abbrev SetSpec := Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost
private abbrev SampleSpec := ∀ a s,
  Spec (Labels.label NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel)
    (SampleChallengesPre a s) (SampleChallengesPost a s)

private structure Bases (m d : MachineData) : Prop where
  t : reg d .r13 = tr m
  s : reg d .r14 = sl m
  o : reg d .rbx = out m
  f : reg d .r15 = off (fb m) 32
  g : reg d .r12 = off (fb m) 224

omit [Host] in
private theorem Bases.saved {d d' : MachineData} (hb : Bases m d) (hs : Saved d d') : Bases m d' :=
  ⟨(hs.1 .r13 rfl).trans hb.t, (hs.1 .r14 rfl).trans hb.s, (hs.1 .rbx rfl).trans hb.o,
    (hs.1 .r15 rfl).trans hb.f, (hs.1 .r12 rfl).trans hb.g⟩

private theorem bare_wf {d : MachineData} {ret : BitVec 64} {o : Nat}
    (h : P m a s) (hc : Ctx m o d) : (frameEnv m d 464 [] (fun _ ↦ 0) ret).WF :=
  frame_wf ⟨h.frame_m hc.frame.kept, h.frame_nw⟩ nofun (List.pairwise_singleton _ _)

private theorem out_wf {d : MachineData} {ret : BitVec 64} {o : Nat}
    (h : P m a s) (hc : Ctx m o d) :
    (frameEnv m d 464 [(out m, 1560)] (fun _ ↦ 0) ret).WF :=
  frame_wf ⟨h.frame_m hc.frame.kept, h.frame_nw⟩
    (fun p hp ↦ by rw [List.mem_singleton] at hp; subst p
                   exact ⟨Mapped.keeps h.outOk.1 hc.frame.kept, h.outOk.2.1⟩)
    (List.pairwise_pair.mpr (apart_frame h.outOk.2.2.2.2.1 h.st.1 h.frame_le).symm)

private theorem sample_match {d : MachineData} {ret : BitVec 64} (hc : Ctx m 8 d) (hb : Bases m d) :
    Match (frameEnv m d 464 [] (fun _ ↦ 0) ret) sampleS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hc.frame.rsp_eval, hb.f.trans (eval_ptr0 32).symm,
    hb.g.trans (eval_ptr0 224).symm, trivial⟩ trivial trivial trivial

private theorem out_match {d : MachineData} {ret : BitVec 64} (hc : Ctx m 8 d) (hb : Bases m d) :
    Match (frameEnv m d 464 [(out m, 1560)] (fun _ ↦ 0) ret) outS d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.frame.rsp_eval, hb.f.trans (eval_ptr0 32).symm,
    hb.g.trans (eval_ptr0 224).symm, known_ptr rfl hb.o, trivial⟩ trivial trivial trivial

private theorem not_frame_off {x n o : Nat} (h : P m a s) (hx : x + n ≤ 472)
    (ho : o < 472) (hap : o < x ∨ x + n ≤ o) : ¬ InRange (off (fb m) x) n (off (fb m) o) := by
  have hw : (fb m).toNat + 472 ≤ 2 ^ 64 := h.frame_nw
  change ¬ NativeRustcVm.InRange (off (fb m) x) n (off (fb m) o)
  rw [inRange_off_iff (by omega) (by omega)]
  omega

private theorem low_apart (h : P m a s) {o n : Nat} (hlo : 8 ≤ o) (hhi : o + n ≤ 464) :
    NativeRustcVm.Apart (off (fb m) o) n (fb m) 8 := by
  have ha := h.off_disj (x := o) (y := 0) (n := n) (k := 8) (by omega) (by native_decide) (.inr hlo)
  change NativeRustcVm.Apart (off (fb m) o) n (off (fb m) 0) 8 at ha
  simpa only [off_zero] using ha

private theorem memset_pre {d : MachineData} {j : Nat} (h : P m a s) (hc : Ctx m 0 d)
    (hdi : reg d .rdi = off (fb m) j) (hdx : reg d .rdx = 192#64)
    (hj : 8 ≤ j) (hEnd : j + 192 ≤ 416) : MemsetPre d := by
  have hread := h.frame_read hc.frame.kept (o := j) (n := 192) (by omega)
  have hap := low_apart h hj (by omega : j + 192 ≤ 464)
  unfold MemsetPre
  simp only [hdi, hdx, show (192#64).toNat = 192 from rfl, hc.sp]
  exact ⟨stackOk_callee h.st hc.frame.kept hc.sp (by unfold ringSwitchStack; omega),
    hread.1, hread.2, hap⟩

private theorem memset_after {d d' : MachineData} {j : Nat} (h : P m a s)
    (hc : Ctx m 0 d) (hT : TStateAt d.dmem (tr m) a s)
    (hdi : reg d .rdi = off (fb m) j) (hdx : reg d .rdx = 192#64) (hEnd : j + 192 ≤ 416)
    (hsp : rspOf d' = rspOf d + 8#64) (hpost : MemsetPost d d') :
    Ctx m 8 d' ∧ TStateAt d'.dmem (tr m) a s ∧ Saved d d' := by
  obtain ⟨-, -, hW, hsv⟩ := hpost
  simp only [hdi, hdx, show (192#64).toNat = 192 from rfl] at hW
  have hsub : ∀ q, InRange (off (fb m) j) 192 q → InRange (fb m) 464 q :=
    fun _ hq ↦ h.in_frame (by omega) hq
  exact ⟨hc.call hsv hsp hW (fun q hq ↦ h.frame_ch (hsub q hq))
    (fun z hz hlt ↦ not_frame_off h (by omega) hlt (.inr (by omega))),
    hT.frame hsv.2 (fun q hq ↦ h.frame_misses (hsub q hq)) hW, hsv⟩

private theorem start_at {st : MachineState} {pc : Int64} {R : MachineState → Prop}
    (e : st.pc = pc) (h : Eventually (step1 Host.exe) R ⟨st.data, pc⟩) :
    Eventually (step1 Host.exe) R st := by
  cases st with
  | mk d p => cases e; exact h

private theorem sample_pre {d : MachineData} {t : TState} {o : Nat} (h : P m a s) (hc : Ctx m 0 d)
    (ht : TStateAt d.dmem (tr m) a t) (hdi : reg d .rdi = tr m) (hsi : reg d .rsi = off (fb m) o)
    (hdx : reg d .rdx = 8#64) (ho : 8 ≤ o) (hf : o + 192 ≤ 416) : SampleChallengesPre a t d := by
  have hle : 464 + sampleChallengesStack ≤ ringSwitchStack := by unfold ringSwitchStack; omega
  unfold SampleChallengesPre
  simp only [hdi, hsi, hdx, show (8#64).toNat = 8 from rfl]
  refine ⟨stackOk_callee h.st hc.frame.kept hc.sp hle,
    RcAt.callee h.rc (rc_keep hc.same (fun _ hq ↦ h.ch_misses_rc hq)) hc.sp h.st.1 hle, ht,
    TStateOk.callee h.tok hc.sp h.st.1 hle,
    OutOk.frame h.st hle hc.sp hc.frame.kept ho (by omega) h.tok h.rc, ?_⟩
  apply h.got_memcpy hc.same hc.sp hle
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨_, by simp [areas], le_rfl, le_rfl⟩
  · exact ⟨_, by simp [areas], le_rfl, le_rfl⟩
  · exact ⟨_, List.mem_cons_self, h.cover_frame (n := 192) (by omega)⟩
  · exact ⟨_, by simp [areas], le_rfl, le_rfl⟩

private abbrev SamplesWrites (m : MachineData) (o : Nat) (q : BitVec 64) : Prop :=
  InRange (fb m) 8 q ∨ InRange (off (fb m) o) 192 q ∨ InRange (tr m) tstateBytes q ∨
    InRange (stackBelow m (464 + sampleChallengesStack)) sampleChallengesStack q

private theorem sample_at (h : P m a s) (hs : SampleSpec) {bb : List Directive} {i o : Nat}
    (hcode : bb.IsInfixAt Host.prog i)
    (hexec : exec bb sampleS = some (after bb sampleS, .call NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel))
    (hargs : SampleArgs (after bb sampleS) o) (ho : 8 ≤ o) (hf : o + 192 ≤ 416)
    {d : MachineData} {t : TState} (hc : Ctx m 8 d) (hb : Bases m d) (ht : TStateAt d.dmem (tr m) a t) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (i + bb.length) ∧
      Ctx m 8 st.data ∧ Bases m st.data ∧ SameOutside d.dmem st.data.dmem (SamplesWrites m o) ∧
      ∃ xs t', (sampleChallenges 8).run t = some (xs, t') ∧
        TStateAt st.data.dmem (tr m) a t' ∧ arr st.data (off (fb m) o) ringWidth = xs)
      ⟨d, Host.addrOf i⟩ := by
  let E := frameEnv m d 464 [] (fun _ ↦ 0) (Host.addrOf (i + bb.length)).toBitVec
  have hwf : E.WF := bare_wf h hc
  refine exec_then hcode hexec hwf (fun _ _ ↦ rfl) (sample_match hc hb) fun st hm hpc ↦ ?_
  obtain ⟨hbody, hdi, hsi, hdx, hr13, hr14, hrbx, hr15, hr12⟩ := hargs
  obtain ⟨hc', hW⟩ := hc.of_block h hwf hm hbody
  have hT := ht.frame (hm.kept hwf) (fun _ hq ↦ h.frame_misses (Ring.inRange_le hq (by native_decide))) hW
  have hdi' := (hm.regs .rdi _ hdi).trans hb.t
  have hsi' := (hm.regs .rsi _ hsi).trans (eval_ptr0 o)
  have hdx' : reg st.data .rdx = 8#64 := hm.regs .rdx _ hdx
  have hb' : Bases m st.data := ⟨(hm.regs .r13 _ hr13).trans hb.t, (hm.regs .r14 _ hr14).trans hb.s,
    (hm.regs .rbx _ hrbx).trans hb.o, (hm.regs .r15 _ hr15).trans (eval_ptr0 32),
    (hm.regs .r12 _ hr12).trans (eval_ptr0 224)⟩
  refine call_then hpc (hs a t) (sample_pre h hc' hT hdi' hsi' hdx' ho hf) fun fin hpc' hsp' hpost ↦ ?_
  obtain ⟨⟨xs, t', hr, hx, ht'⟩, hC, hS⟩ := hpost
  simp only [hdi', hsi', hdx', show (8#64).toNat = 8 from rfl] at hr hx ht' hC
  have hn : 464 + sampleChallengesStack ≤ ringSwitchStack := by unfold ringSwitchStack; omega
  have hc'' := hc'.call hS hsp' hC (fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact h.frame_ch (h.in_frame (by omega) hq)
    · exact .inr (.inl hq)
    · exact h.callee_ch hc'.sp hn hq) (fun j hj hlt ↦ by
    rintro (hq | hq | hq)
    · exact not_frame_off h (by omega) hlt (.inr (by omega)) hq
    · exact h.off_not_in h.tok.1 ht.footprint.1.2 hlt hq
    · exact Ring.not_callee h.st hc'.sp hn hlt hq)
  have he := stackBelow_callee (n' := sampleChallengesStack) hc'.sp (by have := h.st.1; omega)
  have hw' : SameOutside d.dmem fin.data.dmem (SamplesWrites m o) :=
    NativeRustcVm.SameOutside.trans' (NativeRustcVm.SameOutside.mono hW fun _ hq ↦ .inl hq)
      (NativeRustcVm.SameOutside.mono hC fun _ hq ↦ .inr (by rwa [← he]))
  have hsz : xs.size = 8 := NativeRustcVm.Transcript.pushes_size (by
    rwa [← NativeRustcVm.Transcript.sampleChallenges_eq])
  exact .done _ ⟨hpc', hc'', hb'.saved hS, hw', xs, t', hr, ht', arr_sample hsz hx⟩

omit [Host] in
private theorem keep_arr {d d' : MachineData} {R : BitVec 64 → Prop} {p : BitVec 64}
    (hs : SameOutside d.dmem d'.dmem R) (hn : NoWrap p 192)
    (hmiss : ∀ q, InRange p 192 q → ¬ R q) : arr d' p ringWidth = arr d p ringWidth :=
  congrArg List.toArray (NativeRustcVm.ewsOf_congr fun j hj ↦
    hs _ (hmiss _ (inRange_off_self hj (by have hw : p.toNat + 192 ≤ 2 ^ 64 := hn; omega))))

private theorem keep_f {d d' : MachineData} {f : Array EW} (h : P m a s)
    (hs : SameOutside d.dmem d'.dmem (SamplesWrites m 224))
    (hF : arr d (off (fb m) 32) ringWidth = f) : arr d' (off (fb m) 32) ringWidth = f := by
  have hn := (h.frame_read (d := m) (fun _ hp ↦ hp) (o := 32) (n := 192) (by native_decide)).2
  have hg := (h.frame_read (d := m) (fun _ hp ↦ hp) (o := 224) (n := 192) (by native_decide)).2
  rw [keep_arr hs hn]
  · exact hF
  · intro q hq
    rintro (hq' | hq' | hq' | hq')
    · exact NativeRustcVm.Apart.not_inRange (low_apart h (by native_decide) (by native_decide))
        hn (h.frame_nw.mono (by native_decide)) hq hq'
    · exact NativeRustcVm.Apart.not_inRange
        (h.off_disj (x := 32) (y := 224) (n := 192) (k := 192) (by native_decide) (by native_decide) (.inl (by native_decide)))
        hn hg hq hq'
    · exact (h.frame_misses (h.in_frame (by native_decide) hq)).1 hq'
    · have hN := h.st.1
      have hB : 464 + sampleChallengesStack ≤ ringSwitchStack := by unfold ringSwitchStack; omega
      have hbase := stackBelow_toNat (m := m) (n := 464) (by omega)
      have hcallee := stackBelow_toNat (m := m) (n := 464 + sampleChallengesStack) (by omega)
      have hqf : NativeRustcVm.InRange (fb m) 464 q := h.in_frame (by native_decide) hq
      rw [inRange_iff' (h.frame_nw.mono (by native_decide)), hbase] at hqf
      have htop := h.st.2.1
      change NativeRustcVm.InRange (stackBelow m (464 + sampleChallengesStack)) sampleChallengesStack q at hq'
      rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; rw [hcallee]; omega), hcallee] at hq'
      omega

private theorem outputs_miss (h : P m a s) {q : BitVec 64}
    (hq : InRange (out m) ringWBytes q ∨ InRange (stackBelow m ringSwitchStack) ringSwitchStack q) :
    ¬ InRange (tr m) tstateBytes q ∧ ¬ InRange a.addr a.size q := by
  obtain ⟨⟨_, ht⟩, ⟨_, ha⟩, _⟩ := h.ts.footprint
  rcases hq with hq | hq
  · exact ⟨NativeRustcVm.Apart.not_inRange h.outOk.2.2.1 h.outOk.2.1 ht hq,
      NativeRustcVm.Apart.not_inRange h.outOk.2.2.2.1 h.outOk.2.1 ha hq⟩
  · exact ⟨NativeRustcVm.Apart.not_inRange h.tok.1.symm (noWrap_stackBelow h.st) ht
      (Ring.inRange_le hq (by omega)),
      NativeRustcVm.Apart.not_inRange h.tok.2.1.symm (noWrap_stackBelow h.st) ha
        (Ring.inRange_le hq (by omega))⟩

private theorem finish (h : P m a s) (hp : Placed code k)
    (hcoeff : Spec (Labels.label NativeRustcVmX64.Vm.RingCoefficients.entryLabel)
      RingCoefficientsPre RingCoefficientsPost)
    (htarget : Spec (Labels.label NativeRustcVmX64.Vm.RingTarget.entryLabel) RingTargetPre RingTargetPost)
    {st : MachineState} {f g : Array EW} {tf tg : TState}
    (hpc : st.pc = Host.addrOf (k + b3Offset + b3.length)) (hc : Ctx m 8 st.data)
    (hb : Bases m st.data) (ht : TStateAt st.data.dmem (tr m) a tg)
    (hF : arr st.data (off (fb m) 32) ringWidth = f)
    (hG : arr st.data (off (fb m) 224) ringWidth = g)
    (hrf : (sampleChallenges 8).run s = some (f, tf))
    (hrg : (sampleChallenges 8).run tf = some (g, tg)) :
    Eventually (step1 Host.exe) (fun fin ↦ fin.pc = retOf m ∧ rspOf fin.data = rspOf m + 8#64 ∧
      RingSwitchPost a s m fin.data) st := by
  have hwf := out_wf (ret := (Host.addrOf (k + b4Offset + b4.length)).toBitVec) h hc
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) exit_b4 hwf (fun _ _ ↦ rfl)
    (hpc.trans (by rw [Nat.add_assoc]; rfl)) (out_match hc hb) fun sc hm hcp ↦ ?_
  obtain ⟨hbody, hdi, hsi, hdx, hbx, hr15, hr12, hr14, hr13⟩ := ok_b4
  obtain ⟨hc₄, hw₄⟩ := hc.of_block h hwf hm hbody
  have eDi : reg sc.data .rdi = off (fb m) 32 := (hm.regs .rdi _ hdi).trans (eval_ptr0 32)
  have eSi : reg sc.data .rsi = off (fb m) 224 := (hm.regs .rsi _ hsi).trans (eval_ptr0 224)
  have eDx : reg sc.data .rdx = off (out m) 24 := hm.regs .rdx _ hdx
  have hCoeffN : 464 + ringCoefficientsStack ≤ ringSwitchStack := by unfold ringSwitchStack; omega
  have hoN : NativeRustcVm.NoWrap (out m) 1560 := h.outOk.2.1
  have hoSub : NativeRustcVm.NoWrap (off (out m) 24) 1536 := hoN.sub (by native_decide)
  have hOutAddr : (off (out m) 24).toNat = (out m).toNat + 24 :=
    toNat_off (by have hw : (out m).toNat + 1560 ≤ 2 ^ 64 := hoN; omega)
  have hApart : ∀ j, j + 192 ≤ 464 → Apart (off (out m) 24) 1536 (off (fb m) j) 192 := by
    intro j hj
    have hf := apart_frame h.outOk.2.2.2.2.1 h.st.1 h.frame_le
    change NativeRustcVm.Apart (out m) 1560 (fb m) 472 at hf
    unfold NativeRustcVm.Apart at hf
    unfold Apart
    rw [hOutAddr, h.off_nat (by omega)]
    omega
  have hpre₄ : RingCoefficientsPre sc.data := by
    unfold RingCoefficientsPre
    rw [eDi, eSi, eDx]
    refine ⟨stackOk_callee h.st hc₄.frame.kept hc₄.sp hCoeffN,
      h.frame_arr hc₄.frame.kept hc₄.sp (by native_decide) (by native_decide) hCoeffN,
      h.frame_arr hc₄.frame.kept hc₄.sp (by native_decide) (by native_decide) hCoeffN,
      ⟨⟨Mapped.keeps (mapped_off h.outOk.1 (by native_decide)) hc₄.frame.kept, hoSub⟩, ?_⟩,
      hApart _ (by native_decide), hApart _ (by native_decide), ?_⟩
    · have hs := apart_callee h.outOk.2.2.2.2.1 hc₄.sp h.st.1 hCoeffN
      change NativeRustcVm.Apart (out m) 1560 (stackBelow sc.data ringCoefficientsStack)
        (ringCoefficientsStack + 8) at hs
      unfold NativeRustcVm.Apart at hs
      unfold OffStack Apart
      rw [hOutAddr]
      change (out m).toNat + 24 + 1536 ≤ _ ∨ _ ≤ (out m).toNat + 24
      omega
    · apply h.got_memcpy hc₄.same hc₄.sp hCoeffN
      intro p hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self, h.cover_frame (n := 192) (by native_decide)⟩
      · exact ⟨_, List.mem_cons_self, h.cover_frame (n := 192) (by native_decide)⟩
      · exact ⟨(out m, ringWBytes), by simp [areas],
          by dsimp only [Prod.fst]; rw [hOutAddr]; omega,
          by dsimp only [Prod.fst, Prod.snd]; rw [hOutAddr]; rfl⟩
  have hKeep₄ (j : Nat) (hj : 8 ≤ j) (hEnd : j + 192 ≤ 464) :
      arr sc.data (off (fb m) j) ringWidth = arr st.data (off (fb m) j) ringWidth :=
    keep_arr hw₄ (h.frame_read hc.frame.kept hEnd).2 (fun _ hq ↦
      NativeRustcVm.Apart.not_inRange (low_apart h hj hEnd)
        (h.frame_read hc.frame.kept hEnd).2 (h.frame_nw.mono (by native_decide)) hq)
  refine call_then hcp hcoeff hpre₄ fun sc' hpc₄ hsp₄ ⟨hCs, hwCs, hsv₄⟩ ↦ ?_
  rw [eDi, eSi, eDx, hKeep₄ 32 (by native_decide) (by native_decide), hKeep₄ 224 (by native_decide) (by native_decide), hF, hG] at hCs
  rw [eDx] at hwCs
  have hWc : ∀ q, (InRange (off (out m) 24) (24 * coeffCount) q ∨
      InRange (stackBelow sc.data ringCoefficientsStack) ringCoefficientsStack q) →
      InRange (out m) ringWBytes q ∨ InRange (stackBelow m ringSwitchStack) ringSwitchStack q := by
    intro q hq
    exact hq.elim (fun hq ↦ .inl (inRange_of_off hoN (by native_decide) hq))
      (fun hq ↦ .inr (Ring.callee_in h.st hc₄.sp hCoeffN hq))
  have hc₄' := hc₄.call hsv₄ hsp₄ hwCs
    (fun q hq ↦ (hWc q hq).elim .inl (fun hp' ↦ .inr (.inr hp'))) (fun j hj hlt ↦ by
      rintro (hq | hq)
      · exact h.off_not_in h.outOk.2.2.2.2.1 hoN hlt (inRange_of_off hoN (by native_decide) hq)
      · exact Ring.not_callee h.st hc₄.sp hCoeffN hlt hq)
  have ht₄ := ht.frame (hm.kept hwf) (fun _ hq ↦ h.frame_misses (Ring.inRange_le hq (by native_decide))) hw₄
  have ht₄' := ht₄.frame hsv₄.2 (fun q hq ↦ outputs_miss h (hWc q hq)) hwCs
  have hb₄ : Bases m sc.data := ⟨(hm.regs .r13 _ hr13).trans hb.t, (hm.regs .r14 _ hr14).trans hb.s,
    (hm.regs .rbx _ hbx).trans (eval_ptr rfl), (hm.regs .r15 _ hr15).trans (eval_ptr0 32),
    (hm.regs .r12 _ hr12).trans (eval_ptr0 224)⟩
  have hwf₅ := bare_wf (ret := (Host.addrOf (k + b5Offset + b5.length)).toBitVec) h hc₄'
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) exit_b5 hwf₅ (fun _ _ ↦ rfl)
    (hpc₄.trans (by rw [Nat.add_assoc]; rfl)) (sample_match hc₄' (hb₄.saved hsv₄)) fun sr hm₅ hpc₅ ↦ ?_
  obtain ⟨hbody₅, hdi₅, hsi₅, hdx₅, hcx₅, hbx₅⟩ := ok_b5
  obtain ⟨hc₅, hw₅⟩ := hc₄'.of_block h hwf₅ hm₅ hbody₅
  have eDi₅ : reg sr.data .rdi = off (fb m) 8 := (hm₅.regs .rdi _ hdi₅).trans (eval_ptr0 8)
  have eSi₅ : reg sr.data .rsi = sl m := (hm₅.regs .rsi _ hsi₅).trans (hb₄.saved hsv₄).s
  have eDx₅ : reg sr.data .rdx = off (fb m) 32 := (hm₅.regs .rdx _ hdx₅).trans (eval_ptr0 32)
  have eCx₅ : reg sr.data .rcx = off (fb m) 224 := (hm₅.regs .rcx _ hcx₅).trans (eval_ptr0 224)
  have hTargetN : 464 + ringTargetStack ≤ ringSwitchStack := by unfold ringSwitchStack; omega
  have hpre₅ : RingTargetPre sr.data := by
    unfold RingTargetPre
    rw [eDi₅, eSi₅, eDx₅, eCx₅]
    exact ⟨stackOk_callee h.st hc₅.frame.kept hc₅.sp hTargetN,
      ⟨⟨Mapped.keeps h.slOk.1.1 hc₅.frame.kept, h.slOk.1.2⟩,
        apart_callee h.slOk.2 hc₅.sp h.st.1 hTargetN⟩,
      h.frame_arr hc₅.frame.kept hc₅.sp (by native_decide) (by native_decide) hTargetN,
      h.frame_arr hc₅.frame.kept hc₅.sp (by native_decide) (by native_decide) hTargetN,
      h.frame_arr hc₅.frame.kept hc₅.sp (by native_decide) (by native_decide) hTargetN⟩
  have hKeep₅ (j : Nat) (hj : 8 ≤ j) (hEnd : j + 192 ≤ 464) :
      arr sr.data (off (fb m) j) ringWidth = arr sc.data (off (fb m) j) ringWidth := by
    have hn := (h.frame_read hc₄.frame.kept hEnd).2
    refine keep_arr (NativeRustcVm.SameOutside.trans hwCs hw₅) hn (fun q hq ↦ ?_)
    rintro ((hq' | hq') | hq')
    · exact NativeRustcVm.Apart.not_inRange (hApart j hEnd).symm hn hoSub hq hq'
    · exact (inRange_callee hc₄.sp h.st.2.1 h.st.1 hCoeffN hq').2
        (Ring.inRange_le (h.in_frame hEnd hq) (by native_decide))
    · exact NativeRustcVm.Apart.not_inRange (low_apart h hj hEnd)
        hn (h.frame_nw.mono (by native_decide)) hq hq'
  refine call_then hpc₅ htarget hpre₅ fun sr' hpc₆ hsp₆ ⟨hTarget, hWr, hsv₆⟩ ↦ ?_
  rw [eDi₅, eSi₅, eDx₅, eCx₅, h.arr_sl hc₅.same, hKeep₅ 32 (by native_decide) (by native_decide),
    hKeep₅ 224 (by native_decide) (by native_decide), hKeep₄ 32 (by native_decide) (by native_decide),
    hKeep₄ 224 (by native_decide) (by native_decide), hF, hG] at hTarget
  rw [eDi₅] at hWr
  have hRr : ∀ q, (InRange (off (fb m) 8) 24 q ∨
      InRange (stackBelow sr.data ringTargetStack) ringTargetStack q) →
      InRange (stackBelow m ringSwitchStack) ringSwitchStack q := fun q hq ↦
    hq.elim (fun hq ↦ Ring.frame_in h.st h.frame_le (h.in_frame (by native_decide) hq))
      (Ring.callee_in h.st hc₅.sp hTargetN)
  have hc₆ := hc₅.call hsv₆ hsp₆ hWr (fun q hq ↦ .inr (.inr (hRr q hq))) (fun j hj hlt ↦ by
    rintro (hq | hq)
    · exact not_frame_off h (by native_decide) hlt (.inr (by omega)) hq
    · exact Ring.not_callee h.st hc₅.sp hTargetN hlt hq)
  have ht₅ := ht₄'.frame (hm₅.kept hwf₅) (fun _ hq ↦ h.frame_misses (Ring.inRange_le hq (by native_decide))) hw₅
  have ht₆ := ht₅.frame hsv₆.2 (fun q hq ↦ outputs_miss h (.inr (hRr q hq))) hWr
  have eBx₆ : reg sr'.data .rbx = out m :=
    (hsv₆.1 .rbx rfl).trans ((hm₅.regs .rbx _ hbx₅).trans (hb₄.saved hsv₄).o)
  have hwf₆ := out_wf (ret := 0) h hc₆
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) exit_b6 hwf₆ nofun
    (hpc₆.trans (by rw [Nat.add_assoc]; rfl))
    (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc₆.frame.rsp_eval, known_ptr rfl eBx₆, trivial⟩
      trivial trivial trivial) fun fin hm₆ hpc_fin ↦ ?_
  obtain ⟨hepi, hmem, hw0, hw1, hw2⟩ := ok_b6
  obtain ⟨hsv_fin, hsp_fin⟩ := hc₆.frame.epilogue hwf₆ hm₆ hepi
  have hWfin : SameOutside sr'.data.dmem fin.data.dmem (InRange (out m) 24) :=
    sameOutside_low hwf₆ hm₆ (r := 1) rfl (by native_decide) hmem
  have ht_fin := ht₆.frame (hm₆.kept hwf₆)
    (fun q hq ↦ outputs_miss h (.inl (Ring.inRange_le hq (by native_decide)))) hWfin
  have hTfin : NativeRustcVm.EWAt fin.data.dmem (out m) (ringTarget (arr m (sl m) coeffCount) f g) := by
    rw [← NativeRustcVm.ewOf_of_ewAt hTarget]
    have hw := KeccakGkr.Match.ewAt_write (r := 1) (o := 0) (b := out m) hm₆ rfl (by native_decide)
      (by simpa only [Nat.zero_add] using hw0) (by simpa only [Nat.zero_add] using hw1)
      (by simpa only [Nat.zero_add] using hw2)
    simp only [off_zero, Sym.eval, load_eq_wordOf, UInt64.ofBitVec_toBitVec] at hw
    change NativeRustcVm.EWAt fin.data.dmem (out m)
      ⟨NativeRustcVm.wordOf sr'.data.dmem (off (fb m) 8),
        NativeRustcVm.wordOf sr'.data.dmem (off (fb m) 16),
        NativeRustcVm.wordOf sr'.data.dmem (off (fb m) 24)⟩ at hw
    simpa only [NativeRustcVm.ewOf, NativeRustcVm.addr_add_add] using hw
  have hsz {xs : Array EW} {u v : TState} (hr : (sampleChallenges 8).run u = some (xs, v)) :
      xs.size = 8 := NativeRustcVm.Transcript.pushes_size (by
    rwa [← NativeRustcVm.Transcript.sampleChallenges_eq])
  have hCoeffSize : (ringCoefficients f g).size = coeffCount := by
    simpa [hsz hrf, hsz hrg, coeffCount] using ringCoefficients_size f.toList g
  have hCfin : NativeRustcVm.EWsAt fin.data.dmem (off (out m) 24) (ringCoefficients f g).toList := by
    apply ewsAt_keep (NativeRustcVm.SameOutside.trans (NativeRustcVm.SameOutside.trans hw₅ hWr) hWfin)
    · rw [Array.length_toList, hCoeffSize]; native_decide
    · rw [Array.length_toList, hCoeffSize]
      intro q hq
      rintro ((hq' | hq' | hq') | hq')
      · exact NativeRustcVm.Apart.not_inRange
          (apart_frame h.outOk.2.2.2.2.1 h.st.1 h.frame_le) hoN h.frame_nw
          (inRange_of_off hoN (by native_decide) hq) (Ring.inRange_le hq' (by native_decide))
      · exact NativeRustcVm.Apart.not_inRange
          (apart_frame h.outOk.2.2.2.2.1 h.st.1 h.frame_le) hoN h.frame_nw
          (inRange_of_off hoN (by native_decide) hq) (Ring.inRange_le (h.in_frame (by native_decide) hq') (by native_decide))
      · exact NativeRustcVm.Apart.not_inRange h.outOk.2.2.2.2.1 hoN (noWrap_stackBelow h.st)
          (inRange_of_off hoN (by native_decide) hq)
          (Ring.inRange_le (Ring.callee_in h.st hc₅.sp hTargetN hq') (by omega))
      · exact NativeRustcVm.Apart.not_inRange
          (by unfold NativeRustcVm.Apart; rw [hOutAddr]; exact .inr le_rfl) hoSub
          (hoN.mono (show 24 ≤ 1560 by native_decide)) hq hq'
    · exact hCs
  have hr := ringSwitch_some (s := arr m (sl m) coeffCount) hrf hrg
  simp only [PcOk] at hpc_fin
  exact .done _ ⟨hpc_fin.trans (hc₆.frame.load_ret h.st h.frame_le), hsp_fin,
    ⟨_, _, _, hr, ⟨hTfin, hCoeffSize, hCfin⟩, ht_fin⟩,
    NativeRustcVm.SameOutside.trans' hc₆.same
      (NativeRustcVm.SameOutside.mono hWfin fun _ hq ↦ .inl (Ring.inRange_le hq (by native_decide))), hsv_fin⟩

/-- `ring_switch` meets its exact, unconditional v8 contract. -/
theorem ringSwitch_spec (hp : Placed code k)
    (hmset : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    (hcoeff : Spec (Labels.label NativeRustcVmX64.Vm.RingCoefficients.entryLabel)
      RingCoefficientsPre RingCoefficientsPost)
    (htarget : Spec (Labels.label NativeRustcVmX64.Vm.RingTarget.entryLabel) RingTargetPre RingTargetPost)
    (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmX64.Vm.RingSwitch.entryLabel) (RingSwitchPre a s) (RingSwitchPost a s) := by
  intro m hpre
  have h := P.intro hpre
  let E₀ := frameEnv m m 464 [(gotAddr "memset", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have hG := h.got.1 "memset" (by simp)
  have hwf₀ : E₀.WF := frame_wf ⟨h.frame_m (fun _ hp ↦ hp), h.frame_nw⟩
    (fun x hx ↦ by rw [List.mem_singleton] at hx; subst x
                   exact ⟨h.got.mapped (by simp), hG.2.1⟩)
    (List.pairwise_pair.mpr (apart_frame hG.2.2.1 h.st.1 h.frame_le).symm)
  have hm₀ : Match E₀ entryS m := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      simpa [E₀, Sym.eval, Env.base, frameEnv] using h.got.byte (by simp : "memset" ∈ _) hi
  rw [hp.label NativeRustcVmX64.Vm.RingSwitch.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf₀ (fun _ _ ↦ rfl) hm₀
    fun st₀ hm₀' hpc₀ ↦ ?_
  obtain ⟨hpro, hw₀, hdi₀, hsi₀, hdx₀, hbx₀, hr14₀, hr13₀, hr15₀, hbp₀⟩ := ok_b0
  have hw₀' := sameOutside_low hwf₀ hm₀' (r := 0) rfl (show 464 ≤ 472 by native_decide) hw₀
  have hc₀ : Ctx m 0 st₀.data := ⟨Frame.of_prologue Frame.entry hwf₀ hm₀' hpro slots_le slots_cs,
    hw₀'.mono fun _ hq ↦ h.frame_ch hq⟩
  have ht₀ := h.ts.frame hc₀.frame.kept (fun _ hq ↦ h.frame_misses hq) hw₀'
  have hdi₀' := (hm₀'.regs .rdi _ hdi₀).trans (eval_ptr0 32)
  have hdx₀' : reg st₀.data .rdx = 192#64 := hm₀'.regs .rdx _ hdx₀
  have eBx₀ : reg st₀.data .rbx = out m := hm₀'.regs .rbx _ hbx₀
  have e14₀ : reg st₀.data .r14 = sl m := hm₀'.regs .r14 _ hr14₀
  have e13₀ : reg st₀.data .r13 = tr m := hm₀'.regs .r13 _ hr13₀
  have e15₀ : reg st₀.data .r15 = off (fb m) 32 := (hm₀'.regs .r15 _ hr15₀).trans (eval_ptr0 32)
  have eBp₀ : reg st₀.data .rbp = (Labels.label "memset").toBitVec := hm₀'.regs .rbp _ hbp₀
  refine call_then hpc₀ hmset (memset_pre h hc₀ hdi₀' hdx₀' (by native_decide) (by native_decide))
    fun st₁ hpc₁ hsp₁ hp₁ ↦ ?_
  obtain ⟨hc₁, ht₁, hs₁⟩ := memset_after h hc₀ ht₀ hdi₀' hdx₀' (by native_decide) hsp₁ hp₁
  have hwf₁ := bare_wf (ret := (Host.addrOf (k + b1Offset + b1.length)).toBitVec) h hc₁
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf₁ (fun _ _ ↦ rfl)
    (hpc₁.trans (by rw [Nat.add_assoc]; rfl))
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hc₁.frame.rsp_eval, (hs₁.1 .rbp rfl).trans eBp₀, trivial⟩
      trivial trivial trivial) fun st₁' hm₁' hpc₁' ↦ ?_
  obtain ⟨hB₁, hdi₁, hsi₁, hdx₁, hr12₁, hbx₁, hr14₁, hr13₁, hr15₁⟩ := ok_b1
  obtain ⟨hc₁', hW₁⟩ := hc₁.of_block h hwf₁ hm₁' hB₁
  have ht₁' := ht₁.frame (hm₁'.kept hwf₁)
    (fun _ hq ↦ h.frame_misses (Ring.inRange_le hq (by native_decide))) hW₁
  have hdi₁' := (hm₁'.regs .rdi _ hdi₁).trans (eval_ptr0 224)
  have hdx₁' : reg st₁'.data .rdx = 192#64 := hm₁'.regs .rdx _ hdx₁
  have hb₁' : Bases m st₁'.data :=
    ⟨(hm₁'.regs .r13 _ hr13₁).trans ((hs₁.1 .r13 rfl).trans e13₀),
     (hm₁'.regs .r14 _ hr14₁).trans ((hs₁.1 .r14 rfl).trans e14₀),
     (hm₁'.regs .rbx _ hbx₁).trans ((hs₁.1 .rbx rfl).trans eBx₀),
     (hm₁'.regs .r15 _ hr15₁).trans ((hs₁.1 .r15 rfl).trans e15₀),
     (hm₁'.regs .r12 _ hr12₁).trans (eval_ptr0 224)⟩
  refine call_then hpc₁' hmset (memset_pre h hc₁' hdi₁' hdx₁' (by native_decide) (by native_decide))
    fun st₂ hpc₂ hsp₂ hp₂ ↦ ?_
  obtain ⟨hc₂, ht₂, hs₂⟩ := memset_after h hc₁' ht₁' hdi₁' hdx₁' (by native_decide) hsp₂ hp₂
  refine Eventually.bind (sample_at h hsc (infix_of b2_in_code (by simp [b2]) hp) exit_b2 ok_b2
    (by native_decide) (by native_decide) hc₂ (hb₁'.saved hs₂) ht₂ |> start_at (hpc₂.trans (by rw [Nat.add_assoc]; rfl)))
    fun sf ⟨hpcf, hcf, hbf, _, f, tf, hrf, htf, hF⟩ ↦ ?_
  refine Eventually.bind (sample_at h hsc (infix_of b3_in_code (by simp [b3]) hp) exit_b3 ok_b3
    (by native_decide) (by native_decide) hcf hbf htf |> start_at (hpcf.trans (by rw [Nat.add_assoc]; rfl)))
    fun sg ⟨hpcg, hcg, hbg, hWg, g, tg, hrg, htg, hG⟩ ↦ ?_
  exact finish h hp hcoeff htarget hpcg hcg hbg htg (keep_f h hWg hF) hG hrf hrg

end
end NativeRustcVmX64.Ring.Switch
