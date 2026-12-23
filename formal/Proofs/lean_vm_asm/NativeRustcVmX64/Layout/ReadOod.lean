module

public import NativeRustcVmX64.Layout.ReadOod.Exec
public import NativeRustcVmX64.Layout.Stack.Common
public import NativeVm.Model.Stack
public import Bridge.NativeRustcVmX64.Code.Vm.ReadOod.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalar.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges.Names
public meta import NativeRustcVmX64.Layout.ReadOod.Exec
public meta import NativeRustcVmX64.Spec.Layout

/-!
# `read_ood` on x86-64

The length check precedes the frame. The first call samples into the output buffer, the second
reads the `Option<EW>` into the frame. A successful read copies all three limbs to the output;
the failed read returns `0` without writing the value.
-/

namespace NativeRustcVmX64.Layout.ReadOod

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ReadOod NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Layout
open NativeRustcVmX64.Layout.Stack (eval_ptr_off tag8_eval big_false sampleChallenges_size)

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ F := by native_decide

/-- `readOod` step by step. -/
theorem run_eq (n : Nat) (s : TState) :
    (readOod n).run s = ((sampleChallenges n).run s).bind fun q ↦
      (readScalar.run q.2).bind fun r ↦ some (⟨.eq q.1, r.1⟩, r.2) := by
  simp only [readOod, StateT.run_bind, Option.bind_eq_bind]
  rfl

/-- What `read_ood` may change: the output, the `TState`, its stack. -/
abbrev Out (m0 : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange (reg m0 .rdx) eqClaimBytes q ∨
    NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q ∨
    NativeRustcVm.InRange (stackBelow m0 readOodStack) readOodStack q

variable [Host] {k : Nat}

/-- **`read_ood`'s contract.** -/
theorem readOod_spec (hp : Placed code k)
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel) (SampleChallengesPre a s)
      (SampleChallengesPost a s))
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s))
    (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmX64.Vm.ReadOod.entryLabel) (ReadOodPre a s) (ReadOodPost a s) := by
  rintro m0 ⟨hst, hrc, hts, htok, hlog, hout, hgot⟩
  set t := reg m0 .rdi with htdef
  set o := reg m0 .rdx with hodef
  set L := (reg m0 .rsi).toNat with hLdef
  set fb := stackBelow m0 F with hfb
  have hL : L ≤ 30 := hlog
  have hn : readOodStack ≤ (rspOf m0).toNat := hst.1
  have h8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hfnw : NativeRustcVm.NoWrap fb (F + 8) := frame_noWrap hst (by native_decide)
  have hfnw80 : NativeRustcVm.NoWrap fb F := hfnw.mono (by native_decide)
  have hsnw := noWrap_stackBelow hst
  obtain ⟨⟨hTm, hTn⟩, ⟨hAm, hAn⟩, -⟩ := hts.footprint
  obtain ⟨hOm, hOn, hOT, hOA, hOS, hOR⟩ := hout
  rw [show eqClaimBytes = 752 from rfl] at hOm hOn hOT hOA hOS hOR
  have hON : o.toNat + 752 ≤ 2 ^ 64 := hOn
  have hTF : NativeRustcVm.Apart t tstateBytes fb (F + 8) := apart_frame htok.1 hn (by native_decide)
  have hAF : NativeRustcVm.Apart a.addr a.size fb (F + 8) :=
    apart_frame htok.2.1 hn (by native_decide)
  have hOF : NativeRustcVm.Apart o 752 fb (F + 8) := apart_frame hOS hn (by native_decide)
  have hRF : ∀ q, NativeRustcVm.InRange fb (F + 8) q →
      ¬ NativeRustcVm.InRange t tstateBytes q ∧ ¬ NativeRustcVm.InRange a.addr a.size q :=
    fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart hTF hTn hfnw h hq,
      fun h ↦ not_inRange_of_apart hAF hAn hfnw h hq⟩
  have hRO : ∀ q, NativeRustcVm.InRange o 752 q →
      ¬ NativeRustcVm.InRange t tstateBytes q ∧ ¬ NativeRustcVm.InRange a.addr a.size q :=
    fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart hOT hOn hTn hq h,
      fun h ↦ not_inRange_of_apart hOA hOn hAn hq h⟩
  have hOSt : ∀ q, NativeRustcVm.InRange o 752 q →
      ¬ NativeRustcVm.InRange (stackBelow m0 readOodStack) (readOodStack + 8) q :=
    fun q hq h ↦ not_inRange_of_apart hOS hOn hsnw hq h
  have hOFr : ∀ q, NativeRustcVm.InRange o 752 q → ¬ NativeRustcVm.InRange fb (F + 8) q :=
    fun q hq h ↦ not_inRange_of_apart hOF hOn hfnw hq h
  have hrcOut : ∀ q, Out m0 q → ¬ NativeRustcVm.InRange rcAddr 192 q := by
    rintro q (hq | hq | hq) h
    · exact not_inRange_of_apart hOR hOn hrc.2.1 hq h
    · exact not_inRange_of_apart (Apart.symm' htok.2.2) hrc.2.1 hTn h hq
    · exact not_inRange_of_apart hrc.2.2 hrc.2.1 hsnw h (inRange_mono hq (by omega))
  have hfS : ∀ q, NativeRustcVm.InRange fb F q → Out m0 q := fun q hq ↦
    .inr (.inr (inRange_frame_stack h8 hn (by native_decide) hq))
  have hcalOut : ∀ {d : MachineData} {n' : Nat}, rspOf d = fb → F + n' ≤ readOodStack →
      ∀ q, NativeRustcVm.InRange (stackBelow d n') n' q →
        Out m0 q ∧ ¬ NativeRustcVm.InRange fb (F + 8) q ∧ ¬ NativeRustcVm.InRange o 752 q :=
    fun hsp hn' q hq ↦ by
      obtain ⟨h1, h2⟩ := inRange_callee hsp h8 hn hn' hq
      exact ⟨.inr (.inr h1), h2,
        fun ho ↦ hOSt q ho (inRange_mono h1 (by omega))⟩
  have hfr : ∀ {d : MachineData} {o' : Nat} {ret : BitVec 64}, Frame m0 F slots o' d →
      (frameEnv m0 d F [] (fun _ ↦ 0) ret).WF := fun hf ↦
    frame_wf ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf.kept, hfnw⟩ (by simp)
      (List.pairwise_singleton _ _)
  have hfrO : ∀ {d : MachineData} {o' : Nat} {ret : BitVec 64}, Frame m0 F slots o' d →
      (frameEnv m0 d F [(o, 752)] (fun _ ↦ 0) ret).WF := fun hf ↦
    frame_wf ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf.kept, hfnw⟩
      (fun x hx ↦ by
        obtain rfl := List.mem_singleton.mp hx
        exact ⟨Mapped.keeps hOm hf.kept, hOn⟩)
      (List.pairwise_pair.mpr (Apart.symm' hOF))
  have hsp_of : ∀ {d : MachineData}, Frame m0 F slots 0 d → rspOf d = fb :=
    fun hf ↦ by rw [hf.sp, off_zero]
  have hgotBytes : ∀ {d : MachineData},
      NativeRustcVm.SameOutside m0.dmem d.dmem (Out m0) →
      ∀ l ∈ ["memcpy"], ∀ i < 8,
        d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
          m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
    intro d hs
    exact got_keep hgot hst (writes := [(o, eqClaimBytes), (t, tstateBytes)])
      (by simp [hodef, htdef]) (by
        intro a' ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hOn
        · exact hTn)
      (hs.mono (by intro q hq; simpa [Out, hodef, htdef, or_assoc] using hq))
  let next := (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  let E := frameEnv m0 m0 F [(o, 752)] (fun _ ↦ 0) next
  have hwf0 : E.WF :=
    frame_wf ⟨frame_mapped hst (by native_decide), hfnw⟩
      (fun x hx ↦ by
        obtain rfl := List.mem_singleton.mp hx
        exact ⟨hOm, hOn⟩)
      (List.pairwise_pair.mpr (Apart.symm' hOF))
  have hm0 : Match E entryS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨match_rsp, by change reg m0 .rdx = o + BitVec.ofInt 64 0; rw [Transcript.ofInt_zero64, BitVec.add_zero],
        trivial⟩ trivial trivial trivial
  rw [hp.label NativeRustcVmX64.Vm.ReadOod.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf0 nofun hm0
    fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  have hb : bigSym.eval E = false := by
    simp only [bigSym, SBool.eval, Sym.eval]
    exact big_false _ hL
  rw [hb] at hpc1
  simp (config := {decide := true}) only [↓reduceIte] at hpc1
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf0 (fun _ _ ↦ rfl)
    (hpc1.trans (congrArg Host.addrOf (by rw [Nat.add_assoc]; exact congrArg (k + ·) b0_next))) hm1
    fun st5 hm5 hpc5 ↦ ?_
  obtain ⟨hmid5, hws5, hw5, hx7₅, hx6₅, hx2₅, hx3₅, hx14₅⟩ := ok_b1
  have hf5 : Frame m0 F slots 0 st5.data :=
    Frame.of_prologue Frame.entry hwf0 hm5 hmid5 slots_le (by native_decide)
  have hsp5 := hsp_of hf5
  have hs5 : NativeRustcVm.SameOutside m0.dmem st5.data.dmem
      (fun q ↦ NativeRustcVm.InRange fb F q ∨ NativeRustcVm.InRange o 8 q) := by
    have h := sameOutside_W2 hwf0 hm5 (r := 0) (r' := 1) rfl rfl
      (W := fun j ↦ j < F) (W' := fun j ↦ j < 8) fun w hw ↦ by
        rcases hws5 w hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨h1, by omega, fun j _ hj ↦ by omega⟩
        · exact .inr ⟨h1, by omega, fun j _ hj ↦ by omega⟩
    refine NativeRustcVm.Transcript.SameOutside.mono h fun q hq ↦ ?_
    rcases hq with ⟨j, -, hj, rfl⟩ | ⟨j, -, hj, rfl⟩
    · exact .inl (inRange_off_self hj (by native_decide))
    · exact .inr (inRange_off_self hj (by omega))
  have h8F : ∀ q, NativeRustcVm.InRange fb 8 q → NativeRustcVm.InRange fb F q :=
    fun q h ↦ inRange_mono h (by native_decide)
  have h8O : ∀ q, NativeRustcVm.InRange o 8 q → NativeRustcVm.InRange o 752 q :=
    fun q h ↦ inRange_mono h (by omega)
  have hso5 : NativeRustcVm.SameOutside m0.dmem st5.data.dmem (Out m0) := fun q hq ↦ by
    exact hs5 q fun h ↦ h.elim (fun h' ↦ hq (hfS q h')) fun h' ↦ hq (.inl (h8O q h'))
  have hlen5 : NativeRustcVm.WordAt st5.data.dmem o L.toUInt64 := by
    have h := wordAt_write hm5 (r := 1) (o := 0) rfl (by native_decide) (by simpa only [Nat.zero_add] using hw5)
    rw [off_zero] at h
    refine (congrArg (NativeRustcVm.WordAt st5.data.dmem o) ?_).mp h
    apply UInt64.toBitVec_inj.mp
    change reg m0 .rsi = BitVec.ofNat 64 L
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  have hX7₅ : reg st5.data .rdi = t := hm5.regs .rdi _ hx7₅
  have hX6₅ : reg st5.data .rsi = off o 8 := (hm5.regs .rsi _ hx6₅).trans (eval_ptr_off rfl 8)
  have hX2₅ : (reg st5.data .rdx).toNat = L := by
    rw [show reg st5.data .rdx = _ from hm5.regs .rdx _ hx2₅]
    rfl
  have hX3₅ : reg st5.data .rbx = o := (hm5.regs .rbx _ hx3₅).trans (eval_ptr rfl)
  have hX14₅ : reg st5.data .r14 = t := hm5.regs .r14 _ hx14₅
  have hts5 : TStateAt st5.data.dmem t a s :=
    hts.frame (hm5.kept hwf0) (fun q hq ↦ hq.elim
      (fun h ↦ hRF q (inRange_mono h (by omega))) fun h ↦ hRO q (h8O q h)) hs5
  have hoff8 : (off o 8).toNat = o.toNat + 8 := toNat_off (by omega)
  have hpsc : SampleChallengesPre a s st5.data := by
    show StackOk _ _ ∧ RcAt _ _ ∧ TStateAt _ (reg st5.data .rdi) a s ∧
      TStateOk _ (reg st5.data .rdi) a _ ∧
      OutOk _ (reg st5.data .rdi) a (reg st5.data .rsi) (24 * (reg st5.data .rdx).toNat) _ ∧ _
    rw [hX7₅, hX6₅, hX2₅]
    have hOS5 := apart_callee hOS hsp5 hn (n' := sampleChallengesStack) (by native_decide)
    refine ⟨stackOk_callee hst hf5.kept hsp5 (by native_decide),
      RcAt.callee hrc (rc_keep hso5 hrcOut) hsp5 hn (by native_decide), hts5,
      TStateOk.callee htok hsp5 hn (by native_decide), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      rw [off_add]
      exact hf5.kept _ (hOm _ (by omega))
    · show (off o 8).toNat + _ ≤ _; rw [hoff8]; omega
    · exact NativeRustcVm.Apart.mono hOT (by omega) (by omega) le_rfl le_rfl
    · exact NativeRustcVm.Apart.mono hOA (by omega) (by omega) le_rfl le_rfl
    · exact NativeRustcVm.Apart.mono hOS5 (by omega) (by omega) le_rfl le_rfl
    · exact NativeRustcVm.Apart.mono hOR (by omega) (by omega) le_rfl le_rfl
    · apply got_callee hgot (hgotBytes hso5) hsp5 hn (by native_decide)
      intro l hl a' ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact (hgot.1 l hl).2.2.2 _ (by simp [htdef])
      · exact (hgot.1 l hl).2.2.2 _ (by simp)
      · exact Transcript.Apart.sub ((hgot.1 l hl).2.2.2 (o, eqClaimBytes) (by simp [hodef]))
          (by dsimp only; rw [hoff8]; omega)
          (by rw [hoff8]; change _ ≤ o.toNat + 752; omega)
      · exact (hgot.1 l hl).2.2.2 _ (by simp)
  refine call_then hpc5 (hsc a s) hpsc
    fun st6 hpc6 hrsp6 ⟨⟨xs, s2, hr2, hxs, hts6⟩, hs6, hsv6⟩ => ?_
  rw [hX7₅, hX6₅, hX2₅] at hs6
  rw [hX7₅] at hts6
  rw [hX6₅] at hxs
  rw [hX2₅] at hr2
  have hxsz : xs.size = L := sampleChallenges_size hr2
  have hin8 : ∀ q, NativeRustcVm.InRange (off o 8) (24 * L) q → NativeRustcVm.InRange o 752 q :=
    fun q h ↦ inRange_of_off hOn (by omega) h
  have hf6 : Frame m0 F slots 8 st6.data := by
    refine Frame.call hf5 hsv6 hrsp6 hs6 (fun q hq h ↦ ?_) hfnw slots_le
    rcases hq with hq | hq | hq
    · exact hOFr q (hin8 q hq) h
    · exact not_inRange_of_apart hTF hTn hfnw hq h
    · exact (hcalOut hsp5 (by native_decide) q hq).2.1 h
  have hso6 : NativeRustcVm.SameOutside m0.dmem st6.data.dmem (Out m0) := fun q hq ↦ by
    rw [hs6 q fun h ↦ h.elim (fun h' ↦ hq (.inl (hin8 q h'))) fun h' ↦ h'.elim
      (fun h'' ↦ hq (.inr (.inl h''))) fun h'' ↦ hq (hcalOut hsp5 (by native_decide) q h'').1]
    exact hso5 q hq
  have hlen6 : NativeRustcVm.WordAt st6.data.dmem o L.toUInt64 := by
    refine NativeRustcVm.BytesAt.of_sameOutside hlen5 hs6 fun i hi ↦ ?_
    have hi8 : i < 8 := by simpa [NativeRustcVm.length_wordBytes] using hi
    have hq : NativeRustcVm.InRange o 752 (o + BitVec.ofNat 64 i) :=
      inRange_off_self (b := o) (j := i) (by omega) (by omega)
    rintro (h | h | h)
    · have h' : NativeRustcVm.InRange (off o 8) (24 * L) (o + BitVec.ofNat 64 i) := h
      rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; rw [hoff8]; omega), hoff8,
        show (o + BitVec.ofNat 64 i).toNat = o.toNat + i from toNat_off (b := o) (j := i)
          (by omega)] at h'
      omega
    · exact (hRO _ hq).1 h
    · exact (hcalOut hsp5 (by native_decide) _ h).2.2 hq
  have hY3₆ : reg st6.data .rbx = o := (hsv6.1 .rbx rfl).trans hX3₅
  have hY14₆ : reg st6.data .r14 = t := (hsv6.1 .r14 rfl).trans hX14₅
  have hm6 : Match (frameEnv m0 st6.data F [] (fun _ ↦ 0)
      (Host.addrOf (k + b2Offset + b2.length)).toBitVec) callS st6.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hf6.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 (hfr hf6) (fun _ _ ↦ rfl)
    (hpc6.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b1_next]))) hm6 fun st7 hm7 hpc7 => ?_
  obtain ⟨hmid7, hws7, hx7₇, hx6₇, hx3₇⟩ := ok_b2
  have hf7 : Frame m0 F slots 0 st7.data := Frame.of_block hf6 (hfr hf6) hm7 hmid7 slots_le
  have hsp7 := hsp_of hf7
  have hs7 : NativeRustcVm.SameOutside st6.data.dmem st7.data.dmem (NativeRustcVm.InRange fb 8) :=
    sameOutside_low (hfr hf6) hm7 (r := 0) rfl (by native_decide) hws7
  have hso7 : NativeRustcVm.SameOutside m0.dmem st7.data.dmem (Out m0) := fun q hq ↦ by
    rw [hs7 q fun h ↦ hq (hfS q (h8F q h))]; exact hso6 q hq
  have hX7₇ : reg st7.data .rdi = off fb 8 := (hm7.regs .rdi _ hx7₇).trans (eval_ptr0 8)
  have hX6₇ : reg st7.data .rsi = t := (hm7.regs .rsi _ hx6₇).trans hY14₆
  have hX3₇ : reg st7.data .rbx = o := (hm7.regs .rbx _ hx3₇).trans hY3₆
  have hts7 : TStateAt st7.data.dmem t a s2 :=
    hts6.frame (hm7.kept (hfr hf6)) (fun q hq ↦ hRF q (inRange_mono hq (by omega))) hs7
  have hprs : ReadScalarPre a s2 st7.data := by
    show StackOk _ _ ∧ RcAt _ _ ∧ TStateAt _ (reg st7.data .rsi) a s2 ∧
      TStateOk _ (reg st7.data .rsi) a _ ∧ OutOk _ (reg st7.data .rsi) a (reg st7.data .rdi) 32 _ ∧ _
    rw [hX7₇, hX6₇]
    refine ⟨stackOk_callee hst hf7.kept hsp7 (by native_decide),
      RcAt.callee hrc (rc_keep hso7 hrcOut) hsp7 hn (by native_decide), hts7,
      TStateOk.callee htok hsp7 hn (by native_decide),
      OutOk.frame hst (by native_decide) hsp7 hf7.kept (by native_decide) (by native_decide) htok hrc, ?_⟩
    apply got_callee hgot (hgotBytes hso7) hsp7 hn (by native_decide)
    intro l hl a' ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact (hgot.1 l hl).2.2.2 _ (by simp [htdef])
    · exact (hgot.1 l hl).2.2.2 _ (by simp)
    · exact got_apart_frame hgot hst hl (by native_decide) (by dsimp only; native_decide)
    · exact (hgot.1 l hl).2.2.2 _ (by simp)
  refine call_then hpc7 (hrs a s2) hprs fun st8 hpc8 hrsp8 ⟨hopt, hnext8, hs8, hsv8⟩ => ?_
  rw [hX7₇] at hopt hs8
  rw [hX6₇] at hnext8 hs8
  have hslot : ∀ j, 64 ≤ j → j < F + 8 → ∀ q, q = off fb j →
      ¬ (NativeRustcVm.InRange (off fb 8) 32 q ∨ NativeRustcVm.InRange t tstateBytes q ∨
        NativeRustcVm.InRange (stackBelow st7.data readScalarStack) readScalarStack q) := by
    rintro j hj1 hj2 q rfl (h | h | h)
    · rw [inRange_off_iff (by dsimp only [F] at hj2; omega) (by native_decide)] at h; omega
    · exact not_inRange_of_apart hTF hTn hfnw h (inRange_off_self hj2 (by native_decide))
    · exact (hcalOut hsp7 (by native_decide) _ h).2.1 (inRange_off_self hj2 (by native_decide))
  have hf8 : Frame m0 F slots 8 st8.data :=
    Frame.call_slots hf7 hsv8 hrsp8 hs8
      (fun p hp i hi ↦ hslot _ (by
        simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> dsimp only <;> omega)
        (by have := slots_le p hp; omega) _ rfl)
      (fun j hj ↦ hslot _ (by dsimp only [F]; omega) (by omega) _ rfl)
  have hR8 : ∀ q, (NativeRustcVm.InRange (off fb 8) 32 q ∨ NativeRustcVm.InRange t tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow st7.data readScalarStack) readScalarStack q) →
      Out m0 q ∧ ¬ NativeRustcVm.InRange o 752 q := by
    rintro q (h | h | h)
    · have hf := inRange_of_off hfnw80 (by native_decide) h
      exact ⟨hfS q hf, fun ho ↦ hOFr q ho (inRange_mono hf (by omega))⟩
    · exact ⟨.inr (.inl h), fun ho ↦ (hRO q ho).1 h⟩
    · exact ⟨(hcalOut hsp7 (by native_decide) q h).1, (hcalOut hsp7 (by native_decide) q h).2.2⟩
  have hso8 : NativeRustcVm.SameOutside m0.dmem st8.data.dmem (Out m0) := fun q hq ↦ by
    rw [hs8 q fun h ↦ hq (hR8 q h).1]; exact hso7 q hq
  have hkO8 : ∀ {p : BitVec 64} {bs : List UInt8}, NativeRustcVm.BytesAt st6.data.dmem p bs →
      (∀ i < bs.length, NativeRustcVm.InRange o 752 (p + BitVec.ofNat 64 i)) →
      NativeRustcVm.BytesAt st8.data.dmem p bs := fun h hin ↦
    NativeRustcVm.BytesAt.of_sameOutside
      (NativeRustcVm.BytesAt.of_sameOutside h hs7 fun i hi h' ↦
        hOFr _ (hin i hi) (inRange_mono h' (by omega)))
      hs8 fun i hi h' ↦ (hR8 _ h').2 (hin i hi)
  have hewsLen : (xs.toList.flatMap NativeRustcVm.ewBytes).length = 24 * L := by
    rw [NativeRustcVm.length_ewsBytes]; simp [hxsz]
  have hlen8 : NativeRustcVm.WordAt st8.data.dmem o L.toUInt64 :=
    hkO8 hlen6 fun i hi ↦ inRange_off_self (b := o) (j := i)
      (by simp [NativeRustcVm.length_wordBytes] at hi; omega) (by omega)
  have hews8 : NativeRustcVm.EWsAt st8.data.dmem (off o 8) xs.toList :=
    hkO8 hxs fun i hi ↦ by
      rw [hewsLen] at hi
      rw [off_add]
      exact inRange_off_self (by omega) (by omega)
  have hY3₈ : reg st8.data .rbx = o := (hsv8.1 .rbx rfl).trans hX3₇
  let E8 := frameEnv m0 st8.data F [(o, 752)] (fun _ ↦ 0) 0
  have hwf8 : E8.WF := hfrO hf8
  have hm8 : Match E8 outS st8.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf8.rsp_eval, known_ptr rfl hY3₈, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit_b3 hwf8 nofun
    (hpc8.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b2_next]))) hm8 fun st9 hm9 hpc9 => ?_
  simp only [PcOk] at hpc9
  cases hr3 : readScalar.run s2 with
  | none =>
    rw [hr3] at hopt
    have htag : E8.load 0 8 4 = BitVec.ofNat 64 (0 : UInt64).toNat :=
      load4_of_tag (Or.inl rfl) hopt
    have hc : tagFail.eval E8 = true := by simp only [tagFail, SBool.eval, Sym.eval, htag]; native_decide
    rw [hc, ite_eq_left rfl, hp.label NativeRustcVmX64.Vm.ReadOod.label_4_at] at hpc9
    have hnone : (readOod L).run s = none := by simp [run_eq, hr2, hr3]
    refine exec_at (infix_of b6_in_code (by simp [b6]) hp) exit_b6 hwf8 nofun hpc9 hm9
      fun st11 hm11 hpc11 ↦ ?_
    obtain ⟨hepi, hmem11, hrax11⟩ := ok_b6
    obtain ⟨hsv11, hrsp11⟩ := Frame.epilogue hf8 hwf8 hm11 hepi
    have hd11 := hm11.dmem_eq hwf8 hmem11
    simp only [PcOk] at hpc11
    refine .done _ ⟨by rw [hpc11]; exact hf8.load_ret hst (by native_decide), hrsp11, ?_, ?_, ?_, hsv11⟩
    · rw [hnone]; show (st11.data.regs.get64 .rax).toNat % 256 = 0
      rw [hm11.regs .rax _ hrax11]; rfl
    · intro c s' hg; rw [hnone] at hg; cases hg
    · intro q hq; rw [hd11]; exact hso8 q hq
  | some p =>
    obtain ⟨v, s3⟩ := p
    rw [hr3] at hopt
    obtain ⟨ht1, hel⟩ := (hopt : OptEWAt st8.data.dmem (off fb 8) (some v))
    rw [ewAt_iff, off_off, off_off, off_off] at hel
    have htag : E8.load 0 8 4 = BitVec.ofNat 64 (1 : UInt64).toNat :=
      load4_of_tag (Or.inr rfl) ht1
    have hc : tagFail.eval E8 = false := by simp only [tagFail, SBool.eval, Sym.eval, htag]; native_decide
    rw [hc] at hpc9
    simp (config := {decide := true}) only [↓reduceIte] at hpc9
    have hsome : (readOod L).run s = some (⟨.eq xs, v⟩, s3) := by simp [run_eq, hr2, hr3]
    refine exec_at (infix_of b4_in_code (by simp [b4]) hp) exit_b4 hwf8 nofun
      (hpc9.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b3_next]))) hm9 fun st11 hm11 hpc11 ↦ ?_
    obtain ⟨hepi, hrax11, hw728, hw736, hw744, hws11⟩ := ok_b4
    obtain ⟨hsv11, hrsp11⟩ := Frame.epilogue hf8 hwf8 hm11 hepi
    have hs11 : NativeRustcVm.SameOutside st8.data.dmem st11.data.dmem
        (fun q ↦ Touch fb (F + 8) (fun j ↦ j < F) q ∨ Touch o 752 (fun j ↦ 728 ≤ j) q) :=
      sameOutside_W2 hwf8 hm11 (r := 0) (r' := 1) rfl rfl fun w hw ↦ by
        rcases hws11 w hw with ⟨hr, hq⟩ | ⟨hr, hl, hh⟩
        · exact .inl ⟨hr, by dsimp only [F]; omega, fun j _ hj ↦ by dsimp only [F]; omega⟩
        · exact .inr ⟨hr, hh, fun j hj _ ↦ by omega⟩
    have hf11 : ∀ q, Touch fb (F + 8) (fun j ↦ j < F) q → NativeRustcVm.InRange fb F q := by
      rintro q ⟨j, -, hj, rfl⟩
      exact inRange_off_self hj (by native_decide)
    have hk11 : ∀ {j : Nat} {bs : List UInt8}, j + bs.length ≤ 728 →
        NativeRustcVm.BytesAt st8.data.dmem (off o j) bs →
        NativeRustcVm.BytesAt st11.data.dmem (off o j) bs := fun hle h ↦
      bytesAt_keep hOn (fun q hq ho ↦ hOFr q ho (inRange_of_touch hfnw hq))
        (fun q hq ↦ hs11 q (fun h ↦ hq h.symm)) (by omega) (fun i hi hW ↦ by omega) h
    have hl16 : E8.load 0 16 8 = v.c0.toBitVec := load_ofMachine (o := 16) rfl hel.1
    have hl24 : E8.load 0 24 8 = v.c1.toBitVec := load_ofMachine (o := 24) rfl hel.2.1
    have hl32 : E8.load 0 32 8 = v.c2.toBitVec := load_ofMachine (o := 32) rfl hel.2.2
    have hv : NativeRustcVm.EWAt st11.data.dmem (off o 728) v := by
      rw [ewAt_iff, off_off, off_off]
      have w0 := wordAt_write hm11 (r := 1) (o := 728) rfl (by native_decide) hw728
      have w1 := wordAt_write hm11 (r := 1) (o := 736) rfl (by native_decide) hw736
      have w2 := wordAt_write hm11 (r := 1) (o := 744) rfl (by native_decide) hw744
      simpa only [Sym.eval, hl16, hl24, hl32, UInt64.ofBitVec_toBitVec] using And.intro w0 (And.intro w1 w2)
    simp only [PcOk] at hpc11
    refine .done _ ⟨by rw [hpc11]; exact hf8.load_ret hst (by native_decide), hrsp11, ?_, ?_, ?_, hsv11⟩
    · show (reg st11.data .rax).toNat % 256 = (okWord ((readOod L).run s).isSome).toNat
      rw [hsome, show reg st11.data .rax = _ from hm11.regs .rax _ hrax11]
      exact merge_one_mod _
    · intro c s' h
      rw [hsome] at h
      cases h
      have hxl : xs.toList.length = L := by simp [hxsz]
      refine ⟨⟨xs, rfl, ⟨by rw [hxl]; exact hL, ?_, ?_⟩, hv⟩, ?_⟩
      · rw [hxl]
        simpa only [NativeRustcVm.WordAt, off_zero, hodef] using
          hk11 (j := 0) (bs := NativeRustcVm.wordBytes L.toUInt64)
          (by rw [NativeRustcVm.length_wordBytes]; omega) (by rw [off_zero]; exact hlen8)
      · exact hk11 (j := 8) (by rw [hewsLen]; omega) hews8
      · refine (hnext8 v s3 hr3).frame (hm11.kept hwf8) (fun q hq ↦ ?_) hs11
        exact hq.elim (fun h ↦ hRF q (inRange_of_touch hfnw h)) (fun h ↦ hRO q (inRange_of_touch hOn h))
    · intro q hq
      rw [hs11 q fun h ↦ h.elim (fun h' ↦ hq (hfS q (hf11 q h'))) (fun h' ↦ hq (.inl (inRange_of_touch hOn h')))]
      exact hso8 q hq

end

end NativeRustcVmX64.Layout.ReadOod
