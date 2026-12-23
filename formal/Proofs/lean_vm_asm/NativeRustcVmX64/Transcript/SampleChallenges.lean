module

public import NativeRustcVmX64.Transcript.Callee
public import NativeRustcVmX64.Transcript.SampleChallenges.Exec
public import NativeRustcVm.Transcript.Loop
public import NativeVm.Equiv.Transcript
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges.Names
public meta import NativeRustcVmX64.Transcript.SampleChallenges.Exec

/-!
# `TState::sample_challenges` on x86-64

The bulk call squeezes cubic challenges into a stack slot via the RDI result pointer
and RSI sponge pointer, and copies each challenge to the corresponding output slot.
-/

namespace NativeRustcVmX64.Transcript.SampleChallenges

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateSampleChallenges
open NativeRustcVm.Transcript NativeVm.Model

@[expose] public section

/-- The processed challenges and transcript state, with the live registers for the next round. -/
structure Inv (m0 : MachineData) (a : NativeRustcVm.Region) (s : TState) (i : Nat) (d : MachineData) : Prop where
  frame : Frame m0 80 slots 8 d
  r14 : reg d .r14 = reg m0 .rdi
  rbx : reg d .rbx = reg m0 .rsi
  r12 : reg d .r12 = BulkCount.offset (reg m0 .rdx).toNat
  r13 : reg d .r13 = BulkCount.offset i
  r15 : reg d .r15 = off (stackBelow m0 80) 16
  run : ∃ xs s', (pushes sampleChallenge i).run s = some (xs, s') ∧
    NativeRustcVm.EWsAt d.dmem (reg m0 .rsi) xs.toList ∧ TStateAt d.dmem (reg m0 .rdi) a s'
  same : NativeRustcVm.SameOutside m0.dmem d.dmem (fun q ↦
    NativeRustcVm.InRange (reg m0 .rsi) (24 * (reg m0 .rdx).toNat) q ∨
      NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow m0 sampleChallengesStack) sampleChallengesStack q)

end

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 80 := by native_decide

variable [Host] {k : Nat}

/-- **One round of the loop**: a challenge squeezed and stored; the loop goes on or returns. -/
theorem step (hp : Placed code k)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    {a : NativeRustcVm.Region} {s : TState} {m0 : MachineData} (hpre : SampleChallengesPre a s m0) {i : Nat}
    (hi : i < (reg m0 .rdx).toNat) {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TStateSampleChallenges.b2Offset))
    (hI : Inv m0 a s i st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        SampleChallengesPost a s m0 st'.data) ∨
      (st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TStateSampleChallenges.b2Offset) ∧ i + 1 < (reg m0 .rdx).toNat ∧
        Inv m0 a s (i + 1) st'.data)) st := by
  obtain ⟨hst, hrc, hts, htok, ⟨hom, hon, hoT, hoA, hoS, hoR⟩, hgot⟩ := hpre
  set t := reg m0 .rdi with htdef
  set o := reg m0 .rsi with hodef
  set n := (reg m0 .rdx).toNat with hndef
  set fb := stackBelow m0 80 with hfb
  have hn : sampleChallengesStack ≤ (rspOf m0).toNat := hst.1
  have h8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hfnw : NativeRustcVm.NoWrap fb (80 + 8) := frame_noWrap hst (by native_decide)
  obtain ⟨⟨hTm, hTn⟩, ⟨hAm, hAn⟩, -⟩ := hts.footprint
  have hTn' : t.toNat + 728 ≤ 2 ^ 64 := hTn
  have hon' : o.toNat + 24 * n ≤ 2 ^ 64 := hon
  have hsnw := noWrap_stackBelow hst
  have hTF : NativeRustcVm.Apart t 728 fb (80 + 8) := apart_frame htok.1 hn (by native_decide)
  have hAF : NativeRustcVm.Apart a.addr a.size fb (80 + 8) :=
    apart_frame htok.2.1 hn (by native_decide)
  have hoF : NativeRustcVm.Apart o (24 * n) fb (80 + 8) := apart_frame hoS hn (by native_decide)
  have hRF : ∀ q, NativeRustcVm.InRange fb (80 + 8) q →
      ¬ NativeRustcVm.InRange t tstateBytes q ∧ ¬ NativeRustcVm.InRange a.addr a.size q :=
    fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart hTF hTn hfnw h hq,
      fun h ↦ not_inRange_of_apart hAF hAn hfnw h hq⟩
  have hfS : ∀ q, NativeRustcVm.InRange fb 80 q →
      NativeRustcVm.InRange (stackBelow m0 sampleChallengesStack) sampleChallengesStack q :=
    fun q h ↦ inRange_frame_stack h8 hn (by native_decide) h
  obtain ⟨hf, hx14, hx3, hx12, hx13, hx15, ⟨xs, s', hrun, hews, hts'⟩, hsame⟩ := hI
  have hxs : xs.size = i := pushes_size hrun
  -- `b2`: `call squeeze`.
  have hwf := frame_wf (m0 := m0) (d := st.data) (F := 80) (rest := []) (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.TStateSampleChallenges.b2Offset + b2.length)).toBitVec)
    ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf.kept, hfnw⟩ (by simp)
    (List.pairwise_singleton _ _)
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf (fun _ _ ↦ rfl) hpc
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf.rsp_eval, hx15.trans (eval_ptr0 16).symm, trivial⟩ trivial trivial trivial)
    fun st3 hm3 hpc3 => ?_
  obtain ⟨hmid3, hws3, hx7₃, hx6₃, hx14₃, hx3₃, hx12₃, hx13₃, hx15₃⟩ := after_eq run_b2 ▸ ok_b2
  have hf3 : Frame m0 80 slots 0 st3.data := Frame.of_block hf hwf hm3 hmid3 slots_le
  have hs3 : NativeRustcVm.SameOutside st.data.dmem st3.data.dmem (NativeRustcVm.InRange fb 8) :=
    sameOutside_low hwf hm3 (r := 0) rfl (by native_decide) hws3
  have hsp3 : rspOf st3.data = fb := by rw [hf3.sp, off_zero]
  have hX7₃ : reg st3.data .rdi = off fb 16 := (hm3.regs .rdi _ hx7₃).trans (eval_ptr0 16)
  have hX6₃ : reg st3.data .rsi = t := (hm3.regs .rsi _ hx6₃).trans hx14
  -- `squeeze`.
  have hrcOut : ∀ q, (NativeRustcVm.InRange o (24 * n) q ∨ NativeRustcVm.InRange t tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow m0 sampleChallengesStack) sampleChallengesStack q) →
      ¬ NativeRustcVm.InRange rcAddr 192 q := by
    rintro q (hq | hq | hq) h
    · exact not_inRange_of_apart (Apart.symm' hoR) hrc.2.1 hon h hq
    · exact not_inRange_of_apart (Apart.symm' htok.2.2) hrc.2.1 hTn h hq
    · exact not_inRange_of_apart hrc.2.2 hrc.2.1 hsnw h (inRange_mono hq (by omega))
  have hso3 : NativeRustcVm.SameOutside m0.dmem st3.data.dmem (fun q ↦
      NativeRustcVm.InRange o (24 * n) q ∨ NativeRustcVm.InRange t tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow m0 sampleChallengesStack) sampleChallengesStack q) :=
    fun q hq ↦ by
      rw [hs3 q fun h ↦ hq (Or.inr (Or.inr (hfS q (inRange_mono h (by native_decide)))))]
      exact hsame q hq
  have hts3 : TStateAt st3.data.dmem t a s' :=
    hts'.frame (hm3.kept hwf) (fun q hq ↦ hRF q (inRange_mono hq (by native_decide))) hs3
  have hpre3 : SqueezePre s'.sponge st3.data := by
    unfold SqueezePre
    rw [hX7₃, hX6₃]
    have h1 : t.toNat + 728 ≤ (stackBelow m0 sampleChallengesStack).toNat ∨
        (stackBelow m0 sampleChallengesStack).toNat + (sampleChallengesStack + 8) ≤ t.toNat :=
      htok.1
    have h2 : t.toNat + 728 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ t.toNat := htok.2.2
    obtain ⟨hcm, hcn, hcT, -, hcS, hcR⟩ := OutOk.frame (n' := squeezeStack) (ob := 16)
      (l := 24) hst (by native_decide) hsp3 hf3.kept (by native_decide) (by native_decide) htok hrc
    refine ⟨stackOk_callee hst hf3.kept hsp3 (by native_decide),
      RcAt.callee hrc (rc_keep hso3 hrcOut) hsp3 hn (by native_decide),
      ⟨fun j hj ↦ hts3.footprint.1.1 j (by simp only [spongeBytes] at hj; show j < 728; omega), ?_,
        apart_callee (n := sampleChallengesStack) (F := 80) ?_ hsp3 hn (by native_decide), ?_⟩,
      hts3.sponge, hcm, hcn, ?_, hcR, hcS, ?_⟩
    · show t.toNat + 368 ≤ 2 ^ 64; omega
    · show t.toNat + 368 ≤ _ ∨ _ ≤ t.toNat; omega
    · show t.toNat + 368 ≤ _ ∨ _ ≤ t.toNat; omega
    · change (off fb 16).toNat + 24 ≤ t.toNat ∨ t.toNat + 368 ≤ (off fb 16).toNat
      change (off fb 16).toNat + 24 ≤ t.toNat ∨ t.toNat + 728 ≤ (off fb 16).toNat at hcT
      omega
    · refine got_callee hgot (got_keep hgot hst (writes := [(o, 24 * n), (t, tstateBytes)])
        (by
          intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> simp [o, n, t])
        (by
          intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact hon
          · exact hTn)
        (by simpa [or_assoc] using hso3))
        hsp3 hn (by native_decide) ?_
      intro l hl b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact Apart.sub ((hgot.1 l hl).2.2.2 (t, tstateBytes) (by simp [t]))
          (Nat.le_refl _) (by simp only [spongeBytes, tstateBytes]; omega)
      · exact got_apart_frame hgot hst hl (ob := 16) (len := 24) (by native_decide) (by native_decide)
      · exact (hgot.1 l hl).2.2.2 (rcAddr, 192) (by simp)
  refine call_then hpc3 (hsq s'.sponge) hpre3
    fun st4 hpc4 hrsp4 ⟨hc4, hsp4, hs4, hsv4⟩ => ?_
  rw [hX7₃] at hc4
  rw [hX6₃] at hsp4
  rw [hX7₃, hX6₃] at hs4
  have houtF : ∀ q, NativeRustcVm.InRange (off fb 16) 24 q → NativeRustcVm.InRange fb 80 q :=
    fun _ h ↦ inRange_of_off (by unfold NativeRustcVm.NoWrap at hfnw ⊢; omega) (by native_decide) h
  have hcal4 : ∀ q, NativeRustcVm.InRange (stackBelow st3.data squeezeStack) squeezeStack q →
      NativeRustcVm.InRange (stackBelow m0 sampleChallengesStack) sampleChallengesStack q ∧
        ¬ NativeRustcVm.InRange fb (80 + 8) q :=
    fun q hq ↦ inRange_callee hsp3 h8 hn (by native_decide) hq
  have hT368 : ∀ q, NativeRustcVm.InRange t spongeBytes q → NativeRustcVm.InRange t 728 q :=
    fun q h ↦ inRange_mono h (by simp only [spongeBytes]; omega)
  have hslot : ∀ j, 16 + 24 ≤ j → j < 80 + 8 → ∀ q, q = off fb j →
      ¬ (NativeRustcVm.InRange (off fb 16) 24 q ∨ NativeRustcVm.InRange t spongeBytes q ∨
        NativeRustcVm.InRange (stackBelow st3.data squeezeStack) squeezeStack q) := by
    rintro j hj1 hj2 q rfl (h | h | h)
    · rw [inRange_off_iff (by omega) (by omega)] at h; omega
    · exact not_inRange_of_apart hTF hTn hfnw (hT368 _ h) (inRange_off_self hj2 (by omega))
    · exact (hcal4 _ h).2 (inRange_off_self hj2 (by omega))
  have hf4 : Frame m0 80 slots 8 st4.data :=
    Frame.call_slots hf3 hsv4 hrsp4 hs4
      (fun p hp i hi ↦ hslot _ (by
        simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
        (by have := slots_le p hp; omega) _ rfl)
      (fun j hj ↦ hslot _ (by omega) (by omega) _ rfl)
  have hts4 : TStateAt st4.data.dmem t a { s' with sponge := s'.sponge.squeeze.2 } := by
    refine hts3.with_sponge hsv4.2 (R := fun q ↦ NativeRustcVm.InRange (off fb 16) 24 q ∨
      NativeRustcVm.InRange (stackBelow st3.data squeezeStack) squeezeStack q) ?_
      (fun q hq ↦ hs4 q ?_) hsp4
    · rintro q (h | h)
      · exact hRF q (inRange_mono (houtF q h) (by native_decide))
      · have hk := inRange_mono (hcal4 q h).1 (show sampleChallengesStack ≤ sampleChallengesStack + 8 by omega)
        exact ⟨fun h' ↦ not_inRange_of_apart htok.1 hTn hsnw h' hk,
          fun h' ↦ not_inRange_of_apart htok.2.1 hAn hsnw h' hk⟩
    · rintro (h | h | h)
      · exact hq (Or.inr (Or.inl h))
      · obtain ⟨j, hj, hw, hq'⟩ := touch_of_inRange (o := 0) (n := 368)
          (hTn' : NativeRustcVm.NoWrap t 728) (by native_decide) (by rwa [off_zero])
        exact hq (Or.inl ⟨j, hj, hw.2, hq'⟩)
      · exact hq (Or.inr (Or.inr h))
  have hlen : 24 * xs.toList.length ≤ 24 * n := by
    rw [Array.length_toList, hxs]; omega
  have hews3 : NativeRustcVm.EWsAt st3.data.dmem o xs.toList :=
    ewsAt_keep hs3 (by omega) (fun q hq hr ↦ not_inRange_of_apart hoF hon hfnw
      (inRange_mono hq hlen) (inRange_mono hr (by native_decide))) hews
  have hews4 : NativeRustcVm.EWsAt st4.data.dmem o xs.toList := by
    refine ewsAt_keep hs4 (by omega) (fun q hq hr ↦ ?_) hews3
    have hq' : NativeRustcVm.InRange o (24 * n) q := inRange_mono hq hlen
    rcases hr with hr | hr | hr
    · exact not_inRange_of_apart hoF hon hfnw hq' (inRange_mono (houtF q hr) (by native_decide))
    · exact not_inRange_of_apart hoT hon hTn hq' (hT368 q hr)
    · exact not_inRange_of_apart hoS hon hsnw hq' (inRange_mono (hcal4 q hr).1 (by omega))
  have hso4 : NativeRustcVm.SameOutside m0.dmem st4.data.dmem (fun q ↦
      NativeRustcVm.InRange o (24 * n) q ∨ NativeRustcVm.InRange t tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow m0 sampleChallengesStack) sampleChallengesStack q) :=
    fun q hq ↦ by
      simp only [not_or] at hq
      rw [hs4 q (by
        rintro (h | h | h)
        · exact hq.2.2 (hfS q (houtF q h))
        · exact hq.2.1 (hT368 q h)
        · exact hq.2.2 (hcal4 q h).1)]
      exact hso3 q (by simp only [not_or]; exact hq)
  have hsv34 : ∀ r, calleeSaved r = true → (after b2 callS).reg r = some (.reg r) →
      reg st4.data r = reg st.data r := fun r hr h ↦ (hsv4.1 r hr).trans (hm3.regs r _ h)
  have hX14₄ : reg st4.data .r14 = t := (hsv34 .r14 rfl hx14₃).trans hx14
  have hX3₄ : reg st4.data .rbx = o := (hsv34 .rbx rfl hx3₃).trans hx3
  have hX12₄ : reg st4.data .r12 = BulkCount.offset n := (hsv34 .r12 rfl hx12₃).trans hx12
  have hX13₄ : reg st4.data .r13 = BulkCount.offset i := (hsv34 .r13 rfl hx13₃).trans hx13
  have hX15₄ : reg st4.data .r15 = off fb 16 :=
    (hsv4.1 .r15 rfl).trans ((hm3.regs .r15 _ hx15₃).trans (eval_ptr0 16))
  -- Copy the cubic result from the frame to the indexed output element.
  set w := off o (24 * i) with hw
  have hwn : w.toNat = o.toNat + 24 * i := toNat_off (by omega)
  have hwF : NativeRustcVm.Apart fb (80 + 8) w 24 := by
    have h : o.toNat + 24 * n ≤ fb.toNat ∨ fb.toNat + (80 + 8) ≤ o.toNat := hoF
    show fb.toNat + (80 + 8) ≤ w.toNat ∨ w.toNat + 24 ≤ fb.toNat
    omega
  have hwf4 := frame_wf (m0 := m0) (d := st4.data) (F := 80) (rest := [(w, 24)])
    (vars := fun _ ↦ 0) (ret := 0)
    ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf4.kept, hfnw⟩
    (by
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨Mapped.keeps (mapped_off hom (by omega)) hf4.kept,
        by show w.toNat + 24 ≤ 2 ^ 64; omega⟩)
    (List.pairwise_pair.mpr hwF)
  have hcurs : outAddr.eval (frameEnv m0 st4.data 80 [(w, 24)]) = w + BitVec.ofInt 64 0 := by
    simp only [outAddr, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show st4.data.regs.get64 .rbx = o from hX3₄,
      show st4.data.regs.get64 .r13 = BulkCount.offset i from hX13₄, ofInt_zero64, BitVec.add_zero]
    rfl
  have hm4 : Match (frameEnv m0 st4.data 80 [(w, 24)]) storeS st4.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf4.rsp_eval, trivial⟩ trivial trivial ⟨hcurs, trivial⟩
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit_b3 hwf4 nofun
    (hpc4.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.TStateSampleChallenges.b2_next)) hm4 fun st5 hm5 hpc5 => ?_
  obtain ⟨hmid5, hw0, hw1, hw2, hws5, hx14₅, hx3₅, hx12₅, hx13₅, hx15₅⟩ := after_eq run_b3 ▸ ok_b3
  have hf5 : Frame m0 80 slots 8 st5.data := Frame.of_block hf4 hwf4 hm5 hmid5 slots_le
  have hs5 : NativeRustcVm.SameOutside st4.data.dmem st5.data.dmem (NativeRustcVm.InRange w 24) :=
    sameOutside_region hwf4 hm5 (r := 1) rfl hws5
  set c := s'.sponge.squeeze.1 with hcdef
  have hel : NativeRustcVm.EWAt st5.data.dmem w c := by
    rw [ewAt_iff, off_off, off_off] at hc4
    refine ewAt_iff.mpr ⟨?_, ?_, ?_⟩
    · have h := wordAt_write hm5 (r := 1) (o := 0) (b := w) (sz := 24) rfl (by native_decide) hw0
      rwa [off_zero, show (Sym.load 0 16 8).eval (frameEnv m0 st4.data 80 [(w, 24)]) = _ from
        load_ofMachine (o := 16) rfl hc4.1] at h
    · have h := wordAt_write hm5 (r := 1) (o := 8) (b := w) (sz := 24) rfl (by native_decide) hw1
      rwa [show (Sym.load 0 24 8).eval (frameEnv m0 st4.data 80 [(w, 24)]) = _ from
        load_ofMachine (o := 24) rfl hc4.2.1] at h
    · have h := wordAt_write hm5 (r := 1) (o := 16) (b := w) (sz := 24) rfl (by native_decide) hw2
      rwa [show (Sym.load 0 32 8).eval (frameEnv m0 st4.data 80 [(w, 24)]) = _ from
        load_ofMachine (o := 32) rfl hc4.2.2] at h
  have hews5 : NativeRustcVm.EWsAt st5.data.dmem o (xs.push c).toList := by
    refine ewsAt_push.mpr ⟨ewsAt_keep hs5 (by omega) (fun q hq hr ↦ ?_) hews4, ?_⟩
    · rw [Array.length_toList, hxs] at hq
      have hwnw : NativeRustcVm.NoWrap w 24 := by show w.toNat + 24 ≤ 2 ^ 64; omega
      have hon24 : NativeRustcVm.NoWrap o (24 * i) := by show o.toNat + 24 * i ≤ 2 ^ 64; omega
      rw [inRange_iff' hon24] at hq
      rw [inRange_iff' hwnw] at hr
      omega
    · rw [hxs]; exact hel
  have hwo : ∀ q, NativeRustcVm.InRange w 24 q → NativeRustcVm.InRange o (24 * n) q := by
    intro q hq
    have hwnw : NativeRustcVm.NoWrap w 24 := by show w.toNat + 24 ≤ 2 ^ 64; omega
    rw [inRange_iff' hwnw] at hq
    rw [inRange_iff' hon]
    omega
  have hts5 : TStateAt st5.data.dmem t a { s' with sponge := s'.sponge.squeeze.2 } :=
    hts4.frame (hm5.kept hwf4) (fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart hoT hon hTn (hwo q hq) h,
      fun h ↦ not_inRange_of_apart hoA hon hAn (hwo q hq) h⟩) hs5
  have hso5 : NativeRustcVm.SameOutside m0.dmem st5.data.dmem (fun q ↦
      NativeRustcVm.InRange o (24 * n) q ∨ NativeRustcVm.InRange t tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow m0 sampleChallengesStack) sampleChallengesStack q) :=
    fun q hq ↦ by
      rw [hs5 q fun h ↦ hq (Or.inl (hwo q h))]
      exact hso4 q hq
  have hrun' : (pushes sampleChallenge (i + 1)).run s =
      some (xs.push c, { s' with sponge := s'.sponge.squeeze.2 }) := by
    rw [pushes_succ, hrun]; rfl
  have hX14₅ : reg st5.data .r14 = t := (hm5.regs .r14 _ hx14₅).trans hX14₄
  have hX3₅ : reg st5.data .rbx = o := (hm5.regs .rbx _ hx3₅).trans hX3₄
  have hX12₅ : reg st5.data .r12 = BulkCount.offset n := (hm5.regs .r12 _ hx12₅).trans hX12₄
  have hX13₅ : reg st5.data .r13 = BulkCount.offset (i + 1) :=
    (hm5.regs .r13 _ hx13₅).trans (BulkCount.next_eval hX13₄)
  have hX15₅ : reg st5.data .r15 = off fb 16 := (hm5.regs .r15 _ hx15₅).trans hX15₄
  have hcond : (BulkCount.more .r12 .r13).eval (frameEnv m0 st4.data 80 [(w, 24)]) =
      decide (i + 1 ≠ n) := BulkCount.more_eval hX12₄ hX13₄ hi (by omega)
  simp only [PcOk] at hpc5
  rw [hcond] at hpc5
  by_cases hlast : i + 1 = n
  · -- The end: the epilogue.
    simp only [hlast, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      at hpc5
    have hwf5 := frame_wf (m0 := m0) (d := st5.data) (F := 80) (rest := []) (vars := fun _ ↦ 0)
      (ret := 0) ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf5.kept, hfnw⟩ (by simp)
      (List.pairwise_singleton _ _)
    refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf5 nofun
      (hpc5.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.TStateSampleChallenges.b3_next))
      (match_ofMachine ⟨rfl, trivial⟩ ⟨hf5.rsp_eval, trivial⟩ trivial trivial trivial)
      fun st6 hm6 hpc6 => ?_
    refine exec_at (infix_of b5_in_code (by simp [b5]) hp) (exec_after run_b4 exit_end) hwf5 nofun
      (hpc6.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.TStateSampleChallenges.b4_next)) hm6 fun st7 hm7 hpc7 => ?_
    obtain ⟨hepi, hmem7⟩ := ok_end
    obtain ⟨hsv7, hrsp7⟩ := Frame.epilogue hf5 hwf5 hm7 hepi
    have hd7 : st7.data.dmem = st5.data.dmem := hm7.dmem_eq hwf5 hmem7
    simp only [PcOk] at hpc7
    refine .done _ (Or.inl ⟨by rw [hpc7]; exact hf5.load_ret hst (by native_decide), hrsp7,
      ⟨xs.push c, _, ?_, hd7 ▸ hews5, hd7 ▸ hts5⟩, fun q hq ↦ by rw [hd7]; exact hso5 q hq,
      hsv7⟩)
    rw [sampleChallenges_eq, show (reg m0 .rdx).toNat = i + 1 from hlast.symm]; exact hrun'
  · simp only [hlast, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hpc5
    exact .done _ (Or.inr ⟨hpc5.trans (hp.label NativeRustcVmX64.Vm.TStateSampleChallenges.label_2_at), by omega,
      ⟨hf5, hX14₅, hX3₅, hX12₅, hX13₅, hX15₅, ⟨_, _, hrun', hews5, hts5⟩, hso5⟩⟩)

/-- **`TState::sample_challenges` meets its contract.** -/
theorem sampleChallenges_spec (hp : Placed code k)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel) (SampleChallengesPre a s)
      (SampleChallengesPost a s) := by
  intro m0 hpre
  obtain ⟨hst, hrc, hts, htok, ⟨hom, hon, hoT, hoA, hoS, hoR⟩, -⟩ := id hpre
  set t := reg m0 .rdi with htdef
  set o := reg m0 .rsi with hodef
  set n := (reg m0 .rdx).toNat with hndef
  set fb := stackBelow m0 80 with hfb
  have hn : sampleChallengesStack ≤ (rspOf m0).toNat := hst.1
  have h8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hfnw : NativeRustcVm.NoWrap fb (80 + 8) := frame_noWrap hst (by native_decide)
  obtain ⟨⟨hTm, hTn⟩, ⟨hAm, hAn⟩, -⟩ := hts.footprint
  have hTF : NativeRustcVm.Apart t 728 fb (80 + 8) := apart_frame htok.1 hn (by native_decide)
  have hAF : NativeRustcVm.Apart a.addr a.size fb (80 + 8) :=
    apart_frame htok.2.1 hn (by native_decide)
  -- `b0`: `n = 0`?
  have hwf0 := frame_wf (m0 := m0) (d := m0) (F := 80) (rest := []) (vars := fun _ ↦ 0)
    (ret := 0) ⟨frame_mapped hst (by native_decide), hfnw⟩ (by simp) (List.pairwise_singleton _ _)
  have hm0 : Match (frameEnv m0 m0 80 [] (fun _ ↦ 0) 0) entryS m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial trivial
  unfold NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.TStateSampleChallenges.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf0 nofun hm0
    fun st1 hm1 hpc1 => ?_
  simp only [PcOk] at hpc1
  split at hpc1
  · -- `n = 0`: nothing to sample.
    rename_i hc
    have hn0 : n = 0 := by
      sym_simp_at hc
      simp only [Env.ofMachine_regs, BitVec.and_self, beq_iff_eq] at hc
      show (m0.regs.get64 .rdx).toNat = 0
      rw [hc]; rfl
    refine exec_at (infix_of b5_in_code (by simp [b5]) hp) exit_b5a hwf0 nofun
      (hpc1.trans (hp.label NativeRustcVmX64.Vm.TStateSampleChallenges.label_4_at)) hm1 fun st2 hm2 hpc2 => ?_
    obtain ⟨hk2, hmem2, hrsp2⟩ := ok_b5a
    have hd2 : st2.data.dmem = m0.dmem := hm2.dmem_eq hwf0 hmem2
    simp only [PcOk] at hpc2
    refine .done _ ⟨by rw [hpc2]; exact Frame.entry.load_ret hst (by native_decide),
      (hm2.regs .rsp _ hrsp2).trans ((eval_ptr0 (o := 88)).trans (frame_add 80 8)),
      ⟨#[], s, by rw [show (reg m0 .rdx).toNat = 0 from hn0]; rfl, ewsAt_nil _ _, hd2 ▸ hts⟩,
      fun q _ ↦ by rw [hd2], Match.saved hm0 hm2 hwf0 rfl hk2⟩
  rename_i hc
  have hn0 : n ≠ 0 := by
    intro h0
    apply hc
    sym_simp
    simp only [Env.ofMachine_regs, BitVec.and_self, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    exact h0
  -- `b1`: the prologue, the byte offset and limit.
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf0 nofun
    (hpc1.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.TStateSampleChallenges.b0_next)) hm1 fun st2 hm2 hpc2 => ?_
  obtain ⟨hpro, hws2, hx14, hx3, hx12, hx13, hx15⟩ := after_eq run_b1 ▸ ok_b1
  have hf2 : Frame m0 80 slots 8 st2.data :=
    Frame.of_prologue Frame.entry hwf0 hm2 hpro slots_le (by native_decide)
  have hs2 : NativeRustcVm.SameOutside m0.dmem st2.data.dmem (NativeRustcVm.InRange fb 80) :=
    sameOutside_low hwf0 hm2 (r := 0) rfl (by native_decide) hws2
  have hX12 : reg st2.data .r12 = BulkCount.offset n :=
    (hm2.regs .r12 _ hx12).trans (BulkCount.initial_eval _)
  have hInv : Inv m0 a s 0 st2.data := by
    refine ⟨hf2, hm2.regs .r14 _ hx14, hm2.regs .rbx _ hx3, hX12, hm2.regs .r13 _ hx13,
      (hm2.regs .r15 _ hx15).trans (eval_ptr0 16),
      ⟨#[], s, pushes_zero _ _, ewsAt_nil _ _, ?_⟩, fun q hq ↦ ?_⟩
    · exact hts.frame hf2.kept (fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart hTF hTn hfnw h
        (inRange_mono hq (by native_decide)), fun h ↦ not_inRange_of_apart hAF hAn hfnw h
        (inRange_mono hq (by native_decide))⟩) hs2
    · exact hs2 q fun h ↦ hq (Or.inr (Or.inr (inRange_frame_stack h8 hn (by native_decide) h)))
  refine loop (I := fun j st ↦ ∃ i, j = n - i ∧ i < n ∧ st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TStateSampleChallenges.b2Offset) ∧
      Inv m0 a s i st.data)
    (fun j st ⟨i, hj, hi, hpc, hI⟩ ↦ Eventually.mono (step hp hsq hpre hi hpc hI) fun st' h ↦ ?_)
    ⟨0, rfl, by omega, hpc2.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.TStateSampleChallenges.b1_next), hInv⟩
  rcases h with h | ⟨hpc', hlt, hI'⟩
  · exact Or.inl h
  · exact Or.inr ⟨n - (i + 1), by omega, i + 1, rfl, hlt, hpc', hI'⟩

end

end NativeRustcVmX64.Transcript.SampleChallenges
