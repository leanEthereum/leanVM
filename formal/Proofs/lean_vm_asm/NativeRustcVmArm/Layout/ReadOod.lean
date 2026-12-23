module

public import Bridge.NativeRustcVmArm.Code.Vm.ReadOod.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalar.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateSampleChallenges.Names
public import NativeRustcVmArm.Layout.ReadOod.Exec
public import NativeRustcVmArm.Transcript.Callee
public import NativeRustcVmArm.Spec.Layout
public import NativeRustcVm.Transcript.Loop
public import NativeRustcVm.Transcript.Update
public import NativeRustcVmArm.Layout.Common
public meta import NativeRustcVmArm.Layout.ReadOod.Exec

/-!
# `read_ood`

`b0` checks the stack log-size. `b1` builds the frame and samples the challenge point into
the claim; `b2` and `b3` read and check the value. `b4` adds that value to the claim.
-/

namespace NativeRustcVmArm.Layout.ReadOod

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ReadOod
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Layout

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 96 := by native_decide

/-- `readOod` step by step. -/
theorem run_eq (n : Nat) (s : TState) :
    (readOod n).run s = ((sampleChallenges n).run s).bind fun q ↦
        (readScalar.run q.2).bind fun r ↦ some (⟨.eq q.1, r.1⟩, r.2) := rfl

private theorem frame_or_output {f o q : BitVec 64}
    (h : Layout.InRegions [(f, 96), (o, 752)] q) :
    NativeRustcVm.InRange f 96 q ∨ NativeRustcVm.InRange o 752 q := by
  obtain ⟨r, hr, hq⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl hq
  · exact Or.inr hq

/-- What `read_ood` may change: the output, the `TState`, its stack. -/
abbrev Out (m0 : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange m0.regs.X2.toBitVec eqClaimBytes q ∨
    NativeRustcVm.InRange m0.regs.X0.toBitVec tstateBytes q ∨
    NativeRustcVm.InRange (stackBelow m0 readOodStack) readOodStack q

variable [Host] {k : Nat}

/-- `b6`: `0`, the epilogue. -/
theorem finish_fail (hp : Placed code k) {m0 d : MachineData}
    {rest : List (BitVec 64 × Nat)} {S S6 : SState} (hrun : exec b6 S = some (S6, .ret))
    (hok : EpiOk 96 slots S6 = true ∧ S6.mem = [] ∧ S6.reg .X0 = some (.lit 0))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.ReadOod.b6Offset)) (hf : Frame m0 96 slots d)
    (hwf : (frameEnv m0 d 96 rest).WF) (hm : Match (frameEnv m0 d 96 rest) S st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ st'.data.regs.X0 = 0 ∧
      st'.data.dmem = d.dmem ∧ Saved m0 st'.data) st := by
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) hrun hwf hpc hm fun st1 hm1 hpc1 => ?_
  obtain ⟨hepi, hmem, hx0⟩ := hok
  obtain ⟨hsv, hsl⟩ := Frame.epilogue hf hwf hm1 hepi
  have hx30 : st1.data.regs.X30 = m0.regs.X30 := hsl (64, .X30) (List.mem_cons_self ..)
  exact .done _ ⟨by simp only [PcOk] at hpc1; rw [hpc1]; simp only [retOf, hx30],
    UInt64.toBitVec_inj.mp (hm1.regs .X0 _ hx0), hm1.dmem_eq hwf hmem, hsv⟩

set_option maxHeartbeats 1000000 in
/-- **`read_ood`'s contract.** -/
theorem readOod_spec (hp : Placed code k)
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel) (SampleChallengesPre a s)
      (SampleChallengesPost a s))
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s))
    (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmArm.Vm.ReadOod.entryLabel) (ReadOodPre a s) (ReadOodPost a s) := by
  rintro m0 ⟨hst, hrc, hts, htok, hlog, hout⟩
  set t := m0.regs.X0.toBitVec
  set o := m0.regs.X2.toBitVec
  set L := m0.regs.X1.toNat with hLdef
  set fb := frameBase m0 96
  have hL : L ≤ 30 := hlog
  have hn : readOodStack ≤ m0.regs.SP.toNat := hst.2.1
  have hFrame : 96 ≤ readOodStack := by native_decide
  have hlt := m0.regs.SP.toNat_lt
  have hfnw : NativeRustcVm.NoWrap fb 96 := frame_noWrap (m := m0) (F := 96) (by omega)
  have hfbN : fb.toNat = m0.regs.SP.toNat - 96 := frameBase_toNat hn (by native_decide)
  have hsbN : (stackBelow m0 readOodStack).toNat = m0.regs.SP.toNat - readOodStack :=
    toNat_stackBelow hn
  have hsnw : NativeRustcVm.NoWrap (stackBelow m0 readOodStack) readOodStack := by
    unfold NativeRustcVm.NoWrap; omega
  obtain ⟨⟨hTm, hTn⟩, ⟨hAm, hAn⟩, -⟩ := hts.footprint
  obtain ⟨hOm, hOn, hOT, hOA, hOS, hOR⟩ := hout
  rw [show eqClaimBytes = 752 from rfl] at hOm hOn hOT hOA hOS hOR
  have hON : o.toNat + 752 ≤ 2 ^ 64 := hOn
  have hTF : NativeRustcVm.Apart t tstateBytes fb 96 := apart_frame htok.1 hn (by native_decide)
  have hAF : NativeRustcVm.Apart a.addr a.size fb 96 := apart_frame htok.2.1 hn (by native_decide)
  have hOF : NativeRustcVm.Apart o 752 fb 96 := apart_frame hOS hn (by native_decide)
  have hRF : ∀ q, NativeRustcVm.InRange fb 96 q →
      ¬ NativeRustcVm.InRange t tstateBytes q ∧ ¬ NativeRustcVm.InRange a.addr a.size q :=
    fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart hTF hTn hfnw h hq,
      fun h ↦ not_inRange_of_apart hAF hAn hfnw h hq⟩
  have hRO : ∀ q, NativeRustcVm.InRange o 752 q →
      ¬ NativeRustcVm.InRange t tstateBytes q ∧ ¬ NativeRustcVm.InRange a.addr a.size q :=
    fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart hOT hOn hTn hq h,
      fun h ↦ not_inRange_of_apart hOA hOn hAn hq h⟩
  have hrcOut : ∀ q, Out m0 q → ¬ NativeRustcVm.InRange rcAddr 192 q := by
    rintro q (hq | hq | hq) h
    · exact not_inRange_of_apart hOR hOn hrc.2.1 hq h
    · exact not_inRange_of_apart (Apart.symm' htok.2.2) hrc.2.1 hTn h hq
    · exact not_inRange_of_apart hrc.2.2 hrc.2.1 hsnw h hq
  have hframeOut : ∀ q, NativeRustcVm.InRange fb 96 q → Out m0 q := fun q hq ↦
    .inr (.inr (inRange_frame_stack hn (by native_decide) hq))
  have hcalOut : ∀ {d : MachineData} {n' : Nat}, d.regs.SP.toBitVec = fb → n' ≤ readOodStack - 96 →
      ∀ q, NativeRustcVm.InRange (stackBelow d n') n' q →
        Out m0 q ∧ ¬ NativeRustcVm.InRange fb 96 q := fun hsp hn' q hq ↦ by
    obtain ⟨h1, h2⟩ := inRange_callee hsp hn (by native_decide) hn' hq
    exact ⟨.inr (.inr h1), h2⟩
  have hfr : ∀ {d : MachineData}, Frame m0 96 slots d → (frameEnv m0 d 96 []).WF := fun hf ↦
    Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 96) hst (by native_decide)) hf.kept, hfnw⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hfrO : ∀ {d : MachineData}, Kept m0.dmem d.dmem →
      (frameEnv m0 d 96 [(o, 752)]).WF :=
    fun hk ↦ Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 96) hst (by native_decide)) hk, hfnw⟩,
      ⟨Mapped.keeps hOm hk, hOn⟩, trivial⟩ (List.pairwise_pair.mpr (Apart.symm' hOF))
  have hsp' : ∀ {d : MachineData}, Frame m0 96 slots d →
      d.regs.SP.toNat = m0.regs.SP.toNat - 96 := fun hf ↦ by
    rw [← UInt64.toNat_toBitVec, hf.sp, hfbN]
  have hm0 : Match (frameEnv m0 m0 96 [(o, 752)]) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, trivial⟩
      frameBase_add.symm ⟨known_ptr rfl rfl, trivial⟩ trivial trivial trivial
  have hwf0 := hfrO (fun _ h ↦ h)
  unfold NativeRustcVmArm.Vm.ReadOod.entryLabel
  rw [hp.label (j := NativeRustcVmArm.Vm.ReadOod.entryOffset) NativeRustcVmArm.Vm.ReadOod.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf0 hm0 fun st0 hm0' hpc0 ↦ ?_
  let x := (m0.regs.getXReg .X1).toBitVec
  have hbranch : (!(x.ult 30#64) && !(x == 30#64)) = false := by
    simp only [BitVec.ult, Bool.and_eq_false_imp, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, Bool.not_false, beq_iff_eq]
    intro h
    apply BitVec.eq_of_toNat_eq
    change L = 30
    change ¬ L < 30 at h
    omega
  simp only [PcOk] at hpc0
  sym_simp at hpc0
  simp only [Env.ofMachine_regs] at hpc0
  have hbody := Transcript.exec_after run_b0 run_b1
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) hbody hwf0
    (hpc0.trans (by change (if (!(x.ult 30#64) && !(x == 30#64)) = true then _ else _) = _
                    simp only [hbranch, Bool.false_eq_true, ↓reduceIte]
                    rfl)) hm0'
    fun st4 hm4 hpc4 ↦ ?_
  have hb1 := ok_b1
  rw [Layout.after_eq run_b0, Layout.after_eq hbody] at hb1
  obtain ⟨hpro, hx0₄, hx1₄, hx2₄, hx19, hx20, hw4, hws4⟩ := hb1
  have hf4 : Frame m0 96 slots st4.data := Frame.of_prologue hwf0 hm4 hpro slots_le
  have hs4 := Layout.Match.sameOutside_regions hm4 hwf0 hws4
  have hso4 : SameOutside m0.dmem st4.data.dmem (Out m0) :=
    NativeRustcVm.SameOutside.mono hs4
      fun q hq ↦ (frame_or_output hq).elim (hframeOut q) Or.inl
  have hlen4 : NativeRustcVm.WordAt st4.data.dmem (off o 0) m0.regs.X1 :=
    Transcript.wordAt_write hm4 (r := 1) (o := 0) (b := o) (sz := 752) rfl (by native_decide)
      (v := .reg .X1) hw4
  have hX0₄ : st4.data.regs.X0.toBitVec = t := hm4.regs .X0 _ hx0₄
  have hX1₄ : st4.data.regs.X1.toBitVec = off o 8 := hm4.regs .X1 _ hx1₄
  have hX2₄ : st4.data.regs.X2.toNat = L := congrArg BitVec.toNat (hm4.regs .X2 _ hx2₄)
  have hts4 : TStateAt st4.data.dmem t a s :=
    hts.frame hf4.kept (fun q h ↦ (frame_or_output h).elim (hRF q) (hRO q)) hs4
  have hoff8 : (off o 8).toNat = o.toNat + 8 := toNat_off (by omega)
  have hpsc : SampleChallengesPre a s st4.data := by
    show StackOk _ _ ∧ RcAt _ _ ∧ TStateAt _ st4.data.regs.X0.toBitVec a s ∧
      TStateOk _ st4.data.regs.X0.toBitVec a _ ∧
      OutOk _ st4.data.regs.X0.toBitVec a st4.data.regs.X1.toBitVec (24 * st4.data.regs.X2.toNat) _
    rw [hX0₄, hX1₄, hX2₄]
    have hOS4 := apart_callee hOS hf4.sp hn (by native_decide) (n' := sampleChallengesStack) (by native_decide)
    refine ⟨stackOk_callee hst hf4.kept hf4.sp (by native_decide) (by native_decide) (by native_decide),
      RcAt.callee hrc (rc_keep hso4 hrcOut) hn (by native_decide) (hsp' hf4) (by native_decide), hts4,
      TStateOk.callee htok hf4.sp hn (by native_decide) (by native_decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [off, NativeRustcVm.addr_add_add]
      exact hf4.kept _ (hOm _ (by omega))
    · show (off o 8).toNat + _ ≤ _; rw [hoff8]; omega
    · exact NativeRustcVm.Apart.mono hOT (by omega) (by omega) le_rfl le_rfl
    · exact NativeRustcVm.Apart.mono hOA (by omega) (by omega) le_rfl le_rfl
    · exact NativeRustcVm.Apart.mono hOS4 (by omega) (by omega) le_rfl le_rfl
    · exact NativeRustcVm.Apart.mono hOR (by omega) (by omega) le_rfl le_rfl
  refine call_then hpc4 (hsc a s) hpsc fun st5 hpc5 ⟨⟨xs, s2, hr2, hxs, hts5⟩, hs5, hsv5⟩ => ?_
  rw [hX0₄, hX1₄, hX2₄] at hs5
  rw [hX0₄] at hts5
  rw [hX1₄] at hxs
  rw [hX2₄] at hr2
  have hxsz : xs.size = L := by
    rw [sampleChallenges_eq] at hr2
    exact pushes_size hr2
  have hin8 : ∀ q, NativeRustcVm.InRange (off o 8) (24 * L) q → NativeRustcVm.InRange o 752 q :=
    fun q h ↦ inRange_of_off hOn (by omega) h
  have hf5 : Frame m0 96 slots st5.data := by
    refine Frame.call hf4 hsv5 hs5 (fun q hq h ↦ ?_) hfnw slots_le
    rcases hq with hq | hq | hq
    · exact not_inRange_of_apart hOF hOn hfnw (hin8 q hq) h
    · exact not_inRange_of_apart hTF hTn hfnw hq h
    · exact (hcalOut hf4.sp (by native_decide) q hq).2 h
  have hso5 : SameOutside m0.dmem st5.data.dmem (Out m0) := fun q hq ↦ by
    rw [hs5 q fun h ↦ h.elim (fun h' ↦ hq (.inl (hin8 q h'))) fun h' ↦ h'.elim
      (fun h'' ↦ hq (.inr (.inl h''))) fun h'' ↦ hq (hcalOut hf4.sp (by native_decide) q h'').1]
    exact hso4 q hq
  -- The length word survives `sample_challenges`.
  have hlen5 : NativeRustcVm.WordAt st5.data.dmem (off o 0) m0.regs.X1 := by
    refine bytesAt_congr hlen4 fun i hi ↦ hs5 _ ?_
    have hi8 : i < 8 := by simpa [NativeRustcVm.length_wordBytes] using hi
    have hq : NativeRustcVm.InRange o 752 (off o 0 + BitVec.ofNat 64 i) := by
      rw [off_zero]; exact inRange_off_self (by omega) (by omega)
    rintro (h | h | h)
    · have hA8 : NativeRustcVm.Apart o 8 (off o 8) (24 * L) := by
        unfold NativeRustcVm.Apart; rw [hoff8]; omega
      rw [off_zero] at hq h
      exact not_inRange_of_apart hA8 (by unfold NativeRustcVm.NoWrap; omega)
        (by unfold NativeRustcVm.NoWrap; rw [hoff8]; omega) (inRange_off_self hi8 (by omega)) h
    · exact not_inRange_of_apart hOT hOn hTn hq h
    · exact not_inRange_of_apart hOS hOn hsnw hq
        (inRange_callee hf4.sp hn (by native_decide) (n' := sampleChallengesStack) (by native_decide) h).1
  -- Registers kept: X19 the output, X20 the `TState`.
  have h19₄ : st4.data.regs.X19 = m0.regs.X2 :=
    UInt64.toBitVec_inj.mp ((hm4.regs .X19 _ hx19).trans (eval_ptr rfl))
  have h20₄ : st4.data.regs.X20 = m0.regs.X0 := UInt64.toBitVec_inj.mp (hm4.regs .X20 _ hx20)
  have h19₅ : st5.data.regs.X19 = m0.regs.X2 := (hsv5.1 .X19 rfl).trans h19₄
  have h20₅ : st5.data.regs.X20 = m0.regs.X0 := (hsv5.1 .X20 rfl).trans h20₄
  -- Bytes of the output kept by a change elsewhere.
  have hkeepO : ∀ {d d' : Mem 64} {R : BitVec 64 → Prop}, SameOutside d d' R →
      (∀ q, R q → ¬ NativeRustcVm.InRange o 752 q) →
      ∀ q, NativeRustcVm.InRange o 752 q → d'.get? q = d.get? q :=
    fun hs hR q hq ↦ hs q fun h ↦ hR q h hq
  have hxsz' : xs.toList.length = L := by simp [hxsz]
  have hewsLen : (xs.toList.flatMap NativeRustcVm.ewBytes).length = 24 * L := by
    rw [NativeRustcVm.length_ewsBytes, hxsz']
  have hews5 : NativeRustcVm.EWsAt st5.data.dmem (off o 8) xs.toList := hxs
  -- `b2`: `bl read_scalar` into the frame.
  have hm5 : Match (frameEnv m0 st5.data 96 []) callS st5.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), trivial⟩
      (by rw [hf5.sp]; exact (eval_ptr rfl).symm) trivial trivial trivial trivial
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 (hfr hf5)
    (hpc5.trans (by rw [Nat.add_assoc, NativeRustcVmArm.Vm.ReadOod.b1_next])) hm5 fun st6 hm6 hpc6 => ?_
  have hb2 := ok_b2
  rw [Layout.after_eq run_b2] at hb2
  obtain ⟨hmid6, hmem6, hx0₆, hx1₆⟩ := hb2
  have hf6 : Frame m0 96 slots st6.data := Frame.of_block hf5 (hfr hf5) hm6 hmid6 slots_le
  have hd6 : st6.data.dmem = st5.data.dmem := hm6.dmem_eq (hfr hf5) hmem6
  have hso6 : SameOutside m0.dmem st6.data.dmem (Out m0) := by rw [hd6]; exact hso5
  have hX0₆ : st6.data.regs.X0.toBitVec = off fb 8 := by
    show (st6.data.regs.getXReg .X0).toBitVec = _; rw [hm6.regs .X0 _ hx0₆]; rfl
  have hX1₆ : st6.data.regs.X1.toBitVec = t := by
    show (st6.data.regs.getXReg .X1).toBitVec = _; rw [hm6.regs .X1 _ hx1₆]
    show st5.data.regs.X20.toBitVec = _; rw [h20₅]
  have h19₆ : st6.data.regs.X19 = m0.regs.X2 :=
    (UInt64.toBitVec_inj.mp (hm6.regs .X19 _ rfl)).trans h19₅
  have hprs : ReadScalarPre a s2 st6.data := by
    show StackOk _ _ ∧ RcAt _ _ ∧ TStateAt _ st6.data.regs.X1.toBitVec a s2 ∧
      TStateOk _ st6.data.regs.X1.toBitVec a _ ∧
      OutOk _ st6.data.regs.X1.toBitVec a st6.data.regs.X0.toBitVec 32 _
    rw [hX0₆, hX1₆]
    exact ⟨stackOk_callee hst hf6.kept hf6.sp (by native_decide) (by native_decide) (by native_decide),
      RcAt.callee hrc (rc_keep hso6 hrcOut) hn (by native_decide) (hsp' hf6) (by native_decide),
      by rw [hd6]; exact hts5, TStateOk.callee htok hf6.sp hn (by native_decide) (by native_decide),
      OutOk.frame hst (by native_decide) (by native_decide) hf6.sp hf6.kept (by native_decide) htok hrc⟩
  refine call_then hpc6 (hrs a s2) hprs fun st7 hpc7 ⟨hopt, hnext7, hs7, hsv7⟩ => ?_
  rw [hX0₆] at hopt hs7
  rw [hX1₆] at hnext7 hs7
  have hslot : ∀ p ∈ slots, ∀ i < 8, NativeRustcVm.InRange fb 96 (off fb (p.1 + i)) :=
    fun p hp i hi ↦ inRange_off_self (by have := slots_le p hp; omega) (by omega)
  have hf7 : Frame m0 96 slots st7.data := by
    refine Frame.call_slots hf6 hsv7 hs7 fun p hp i hi h ↦ ?_
    rcases h with h | h | h
    · exact not_slot_out hfnw (by native_decide) slots_le (by native_decide) p hp i hi h
    · exact not_inRange_of_apart hTF hTn hfnw h (hslot p hp i hi)
    · exact (hcalOut hf6.sp (by native_decide) _ h).2 (hslot p hp i hi)
  have hR7 : ∀ q, (NativeRustcVm.InRange (off fb 8) 32 q ∨ NativeRustcVm.InRange t tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow st6.data readScalarStack) readScalarStack q) →
      Out m0 q ∧ ¬ NativeRustcVm.InRange o 752 q := by
    rintro q (h | h | h)
    · have hf := inRange_of_off hfnw (by native_decide) h
      exact ⟨hframeOut q hf, fun ho ↦ not_inRange_of_apart hOF hOn hfnw ho hf⟩
    · exact ⟨.inr (.inl h), fun ho ↦ not_inRange_of_apart hOT hOn hTn ho h⟩
    · obtain ⟨h1, -⟩ := inRange_callee hf6.sp hn (by native_decide) (n' := readScalarStack) (by native_decide) h
      exact ⟨.inr (.inr h1),
        fun ho ↦ not_inRange_of_apart hOS hOn hsnw ho h1⟩
  have hso7 : SameOutside m0.dmem st7.data.dmem (Out m0) := fun q hq ↦ by
    rw [hs7 q fun h ↦ hq (hR7 q h).1]; exact hso6 q hq
  have hk7 := hkeepO hs7 fun q h ↦ (hR7 q h).2
  have hlen7 : NativeRustcVm.WordAt st7.data.dmem o m0.regs.X1 := by
    rw [off_zero] at hlen5
    refine bytesAt_congr (hd6 ▸ hlen5) fun i hi ↦ hk7 _ (inRange_off_self (b := o) (j := i)
      (by simp [NativeRustcVm.length_wordBytes] at hi; omega) (by omega))
  have hews7 : NativeRustcVm.EWsAt st7.data.dmem (off o 8) xs.toList := by
    refine bytesAt_congr (hd6 ▸ hews5) fun i hi ↦ hk7 _ ?_
    rw [hewsLen] at hi
    rw [show off o 8 + BitVec.ofNat 64 i = off o (8 + i) from off_off o 8 i]
    exact inRange_off_self (by omega) (by omega)
  have h19₇ : st7.data.regs.X19 = m0.regs.X2 := (hsv7.1 .X19 rfl).trans h19₆
  -- `b3`: the tag.
  have hm7 : Match (frameEnv m0 st7.data 96 [(o, 752)]) retS st7.data :=
    match_ofMachine (m := st7.data) (regions := [(fb, 96), (o, 752)])
      (sregions := [(96, true), (752, false)])
      ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, trivial⟩
      (by rw [hf7.sp]; exact (eval_ptr rfl).symm)
      ⟨known_ptr rfl (by show st7.data.regs.X19.toBitVec = _; rw [h19₇]), trivial⟩ trivial trivial
      trivial
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 (hfrO hf7.kept)
    (hpc7.trans (by rw [Nat.add_assoc, NativeRustcVmArm.Vm.ReadOod.b2_next])) hm7 fun st8 hm8 hpc8 => ?_
  simp only [PcOk] at hpc8
  sym_simp at hpc8
  cases hr3 : readScalar.run s2 with
  | none =>
    rw [hr3] at hopt
    have h0 : NativeRustcVm.WordAt st7.data.dmem (off fb 8) 0 := hopt
    rw [load_ofMachine (o := 8) rfl h0] at hpc8
    simp (config := { decide := true }) only [↓reduceIte] at hpc8
    have hnone : (readOod L).run s = none := by simp [run_eq, hr2, hr3]
    have hret := Transcript.exec_after run_b3 run_b6
    have hb6 := ok_b6
    rw [Layout.after_eq run_b3, Layout.after_eq hret] at hb6
    refine Eventually.mono (finish_fail hp hret hb6
      (hpc8.trans (hp.label (j := NativeRustcVmArm.Vm.ReadOod.b6Offset)
        NativeRustcVmArm.Vm.ReadOod.label_4_at)) hf7 (hfrO hf7.kept) hm8)
      fun st' ⟨hpc', hx0', hd', hsv'⟩ ↦ ⟨hpc', ?_, ?_, ?_, hsv'⟩
    · rw [hnone, hx0']; rfl
    · intro u s' h; rw [hnone] at h; cases h
    · intro q hq; rw [hd']; exact hso7 q hq
  | some p =>
  obtain ⟨v, s3⟩ := p
  rw [hr3] at hopt
  obtain ⟨ht3, hel3⟩ := (hopt : OptEWAt st7.data.dmem (off fb 8) (some v))
  simp only [ewAt_iff, off_off] at hel3
  rw [load_ofMachine (o := 8) rfl ht3] at hpc8
  simp (config := { decide := true }) only [↓reduceIte] at hpc8
  have hsome : (readOod L).run s = some (⟨.eq xs, v⟩, s3) := by simp [run_eq, hr2, hr3]
  have hret := Transcript.exec_after run_b3 run_b4
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) hret
    (hfrO hf7.kept)
    (hpc8.trans (by rw [Nat.add_assoc, NativeRustcVmArm.Vm.ReadOod.b3_next])) hm8 fun st9 hm9 hpc9 ↦ ?_
  have hb4 := ok_b4
  rw [Layout.after_eq run_b3, Layout.after_eq hret] at hb4
  obtain ⟨oke, hx0₉, hw728, hw736, hw744, hws9⟩ := hb4
  have hwf7 := hfrO hf7.kept
  obtain ⟨hs9v, hsl9⟩ := Frame.epilogue hf7 hwf7 hm9 oke
  have hx30 : st9.data.regs.X30 = m0.regs.X30 := hsl9 (64, .X30) (List.mem_cons_self ..)
  have hs9 := Layout.Match.sameOutside_regions hm9 hwf7 hws9
  have hsame9 := Layout.Match.same_untouched hm9 (r := 1) (o := 0) (len := 728) rfl (by native_decide)
    (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at hsame9
  have w728 := Transcript.wordAt_write hm9 (r := 1) (o := 728)
    (b := o) (sz := 752) rfl (by native_decide) (v := .load 0 16 8) hw728
  have w736 := Transcript.wordAt_write hm9 (r := 1) (o := 736)
    (b := o) (sz := 752) rfl (by native_decide) (v := .load 0 24 8) hw736
  have w744 := Transcript.wordAt_write hm9 (r := 1) (o := 744)
    (b := o) (sz := 752) rfl (by native_decide) (v := .load 0 32 8) hw744
  rw [show UInt64.ofBitVec ((Sym.load 0 16 8).eval (frameEnv m0 st7.data 96 [(o, 752)])) = v.c0
    from UInt64.toBitVec_inj.mp (load_ofMachine (o := 16) rfl hel3.1)] at w728
  rw [show UInt64.ofBitVec ((Sym.load 0 24 8).eval (frameEnv m0 st7.data 96 [(o, 752)])) = v.c1
    from UInt64.toBitVec_inj.mp (load_ofMachine (o := 24) rfl hel3.2.1)] at w736
  rw [show UInt64.ofBitVec ((Sym.load 0 32 8).eval (frameEnv m0 st7.data 96 [(o, 752)])) = v.c2
    from UInt64.toBitVec_inj.mp (load_ofMachine (o := 32) rfl hel3.2.2)] at w744
  simp only [PcOk] at hpc9
  refine .done _ ⟨by rw [hpc9]; simp only [retOf, hx30], ?_, ?_, ?_, hs9v⟩
  · rw [hsome]; exact UInt64.toBitVec_inj.mp (hm9.regs .X0 _ hx0₉)
  · intro c s' h
    rw [hsome] at h
    cases h
    refine ⟨⟨xs, rfl, ⟨by rw [hxsz']; exact hL, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [hxsz']
      refine NativeRustcVm.Layout.WordAt.of_same ?_ hsame9 (by native_decide)
      rw [hLdef, show m0.regs.X1.toNat.toUInt64 = m0.regs.X1 from UInt64.toNat.inj (by simp)]
      exact hlen7
    · exact NativeRustcVm.Layout.BytesAt.of_same hews7 (hsame9.sub (o := 8) (k := 720) (by native_decide))
        (by rw [hewsLen]; omega)
    · exact ewAt_iff.mpr ⟨w728, by rw [off_off]; exact w736, by rw [off_off]; exact w744⟩
    · exact (hnext7 v s3 hr3).frame (hm9.kept hwf7)
        (fun q h ↦ (frame_or_output h).elim (hRF q) (hRO q)) hs9
  · intro q hq
    rw [hs9 q fun h ↦ hq ((frame_or_output h).elim (hframeOut q) Or.inl)]
    exact hso7 q hq

end

end NativeRustcVmArm.Layout.ReadOod
