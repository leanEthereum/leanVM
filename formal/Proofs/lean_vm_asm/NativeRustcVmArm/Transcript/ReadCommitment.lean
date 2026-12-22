module

public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadCommitment.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadDigest.Names
public import NativeRustcVmArm.Transcript.Callee
public import NativeRustcVmArm.Transcript.ReadCommitment.Exec
public import NativeVm.Equiv.Transcript
public meta import NativeRustcVmArm.Transcript.ReadCommitment.Exec
/-!
# `TState::read_commitment` on AArch64

Read one digest into the caller frame. On success, append its four words and the tree shape to
`TState.roots`; the digest reader has already advanced the cursor and observed its two halves.
-/

namespace NativeRustcVmArm.Transcript.ReadCommitment

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateReadCommitment
open NativeRustcVm.Transcript NativeVm.Model NativeRustcArm

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 128 := by native_decide


private theorem readDigest_roots {s s' : TState} {d : LeanVM.Protocol.Digest256}
    (h : readDigest.run s = some (d, s')) : s'.roots = s.roots := by
  rw [NativeVm.Equiv.readDigest_run] at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h

theorem ofInt_neg384 : (BitVec.ofInt 64 (-384)).toNat = 2 ^ 64 - 384 := by
  rw [BitVec.toNat_ofInt]; rfl

theorem ofInt_neg720 : (BitVec.ofInt 64 (-720)).toNat = 2 ^ 64 - 720 := by
  rw [BitVec.toNat_ofInt]; rfl

theorem toUInt64_succ {n : Nat} (h : n + 1 < 2 ^ 64) :
    UInt64.ofBitVec (n.toUInt64.toBitVec + BitVec.ofNat 64 1) = (n + 1).toUInt64 := by
  apply UInt64.toNat_inj.mp
  have e : ∀ m, m < 2 ^ 64 → m.toUInt64.toNat = m := fun m hm ↦ by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hm
  rw [e _ h]
  show (n.toUInt64.toBitVec + BitVec.ofNat 64 1).toNat = _
  rw [BitVec.toNat_add, UInt64.toNat_toBitVec, e _ (by omega), BitVec.toNat_ofNat]
  omega

theorem toUInt64_toNat (x : UInt64) : x.toNat.toUInt64 = x :=
  UInt64.toNat_inj.mp (by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt x.toNat_lt)

/-- An interval of the `TState` is at its offsets. -/
theorem touch_sub {t q : BitVec 64} {o n : Nat} (hT : NativeRustcVm.NoWrap t 728) (hle : o + n ≤ 728)
    (h : NativeRustcVm.InRange (off t o) n q) {W : Nat → Prop} (hW : ∀ j, o ≤ j → j < o + n → W j) :
    Touch t 728 W q := by
  obtain ⟨j, hj, ⟨h1, h2⟩, rfl⟩ := touch_of_inRange hT hle h
  exact ⟨j, hj, hW j h1 h2, rfl⟩

variable [Host] {k : Nat}

/-- What the transcript function may change: the `TState` and its stack. -/
abbrev Out (m0 : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange m0.regs.X0.toBitVec tstateBytes q ∨
    NativeRustcVm.InRange (stackBelow m0 readCommitmentStack) readCommitmentStack q

/-- **A call of `read_digest`** from the frame, its output at `fb + 8`. -/
theorem call_read
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadDigest.entryLabel) (ReadDigestPre a s) (ReadDigestPost a s))
    {a : NativeRustcVm.Region} {m0 : MachineData} (hst : StackOk m0 readCommitmentStack)
    (hrc : RcAt m0 readCommitmentStack) (htok : TStateOk m0 m0.regs.X0.toBitVec a readCommitmentStack)
    {s' : TState} {st : MachineState} {env : Env} {next : Int64}
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.TStateReadDigest.entryLabel) next st) (hf : Frame m0 128 slots st.data)
    (hX0 : st.data.regs.X0.toBitVec = off (frameBase m0 128) 8)
    (hX1 : st.data.regs.X1.toBitVec = m0.regs.X0.toBitVec)
    (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s')
    (hso : SameOutside m0.dmem st.data.dmem (Out m0)) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = next → Frame m0 128 slots st'.data →
      OptDigestAt st'.data.dmem (off (frameBase m0 128) 8) ((readDigest.run s').map (·.1)) →
      NextAt st'.data.dmem m0.regs.X0.toBitVec a (readDigest.run s') →
      SameOutside m0.dmem st'.data.dmem (Out m0) → Saved st.data st'.data →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  set t := m0.regs.X0.toBitVec
  set fb := frameBase m0 128
  have hn : readCommitmentStack ≤ m0.regs.SP.toNat := hst.2.1
  have hfnw : fb.toNat + 128 ≤ 2 ^ 64 :=
    frame_noWrap (m := m0) (F := 128) (by exact Nat.le_trans (by native_decide) hn)
  have hTn := hts.footprint.1.2
  have hTF : NativeRustcVm.Apart t 728 fb 128 := apart_frame htok.1 hn (by native_decide)
  have hslot : ∀ p ∈ slots, ∀ i < 8, NativeRustcVm.InRange fb 128 (off fb (p.1 + i)) :=
    fun p hp i hi ↦ inRange_off_self (by have := slots_le p hp; omega) (by omega)
  have hsnw : NativeRustcVm.NoWrap (stackBelow m0 readCommitmentStack) readCommitmentStack := by
    show _ + readCommitmentStack ≤ _
    rw [toNat_stackBelow hn]; have := m0.regs.SP.toNat_lt; omega
  have hrcOut : ∀ q, Out m0 q → ¬ NativeRustcVm.InRange rcAddr 192 q := by
    rintro q (hq | hq) h
    · exact not_inRange_of_apart (Apart.symm' htok.2.2) hrc.2.1 hTn h hq
    · exact not_inRange_of_apart hrc.2.2 hrc.2.1 hsnw h hq
  have hsp : st.data.regs.SP.toNat = m0.regs.SP.toNat - 128 := by
    rw [← UInt64.toNat_toBitVec, hf.sp, frameBase_toNat hn (by native_decide)]
  have hpre : ReadDigestPre a s' st.data := by
    unfold ReadDigestPre
    rw [hX1, hX0]
    exact ⟨stackOk_callee hst hf.kept hf.sp (by native_decide) (by native_decide) (by native_decide),
      RcAt.callee hrc (rc_keep hso hrcOut) hn (by native_decide) hsp (by native_decide), hts,
      TStateOk.callee htok hf.sp hn (by native_decide) (by native_decide),
      OutOk.frame hst (by native_decide) (by native_decide) hf.sp hf.kept (by native_decide) htok hrc⟩
  refine call_then hpc (hrs a s') hpre fun st' hpc' ⟨hout, hnext, hs, hsv⟩ => ?_
  rw [hX0] at hout
  rw [hX1] at hnext
  rw [hX0, hX1] at hs
  have hcal : ∀ q, NativeRustcVm.InRange (stackBelow st.data readDigestStack) readDigestStack q →
      NativeRustcVm.InRange (stackBelow m0 readCommitmentStack) readCommitmentStack q ∧
        ¬ NativeRustcVm.InRange fb 128 q :=
    fun q hq ↦ inRange_callee hf.sp hn (by native_decide) (by native_decide) hq
  have hf' : Frame m0 128 slots st'.data := by
    refine Frame.call_slots hf hsv hs fun p hp i hi h ↦ ?_
    rcases h with h | h | h
    · exact not_slot_out hfnw (by native_decide) slots_le (by native_decide) p hp i hi h
    · exact not_inRange_of_apart hTF hTn hfnw h (hslot p hp i hi)
    · exact (hcal _ h).2 (hslot p hp i hi)
  refine cont st' hpc' hf' hout hnext (fun q hq ↦ ?_) hsv
  simp only [Out, not_or] at hq
  have hqf : ¬ NativeRustcVm.InRange fb 128 q :=
    fun h ↦ hq.2 (inRange_frame_stack hn (by native_decide) h)
  rw [hs q (by
    rintro (h | h | h)
    · exact hqf (inRange_of_off hfnw (by native_decide) h)
    · exact hq.1 h
    · exact hq.2 (hcal q h).1)]
  exact hso q (by simp only [Out, not_or]; exact hq)

/-- `b4`: `0`, the epilogue. -/
theorem finish_fail (hp : Placed code k) {m0 : MachineData} (hst : StackOk m0 readCommitmentStack)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.TStateReadCommitment.b4Offset)) (hf : Frame m0 128 slots st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ st'.data.regs.X0 = 0 ∧
      st'.data.dmem = st.data.dmem ∧ Saved m0 st'.data) st := by
  have hfnw := frame_noWrap (m := m0) (F := 128) (by
    have := hst.2.1; have : readCommitmentStack = 672 := rfl; omega)
  have hwf : (frameEnv m0 st.data 128 []).WF :=
    Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 128) hst (by native_decide)) hf.kept, hfnw⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm : Match (frameEnv m0 st.data 128 []) failS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), trivial⟩
      (by rw [hf.sp]; exact (eval_ptr rfl).symm) trivial trivial trivial trivial
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf hpc hm fun st1 hm1 hpc1 => ?_
  obtain ⟨hepi, hmem, hx0⟩ := after_eq run_b4 ▸ ok_b4
  obtain ⟨hsv, hsl⟩ := Frame.epilogue hf hwf hm1 hepi
  have hx30 : st1.data.regs.X30 = m0.regs.X30 := hsl (80, .X30) (List.mem_cons_self ..)
  exact .done _ ⟨by simp only [PcOk] at hpc1; rw [hpc1]; simp only [retOf, hx30],
    UInt64.toBitVec_inj.mp (hm1.regs .X0 _ hx0), hm1.dmem_eq hwf hmem, hsv⟩


/-- **`TState::read_commitment` meets its contract.** -/
theorem readCommitment_spec (hp : Placed code k)
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadDigest.entryLabel) (ReadDigestPre a s) (ReadDigestPost a s))
    (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmArm.Vm.TStateReadCommitment.entryLabel) (ReadCommitmentPre a s) (ReadCommitmentPost a s) := by
  rintro m0 ⟨hst, hrc, hts, htok, hroots⟩
  set t := m0.regs.X0.toBitVec with htdef
  set fb := frameBase m0 128 with hfb
  have hC : readCommitmentStack = 672 := rfl
  have hn : readCommitmentStack ≤ m0.regs.SP.toNat := hst.2.1
  have hfnw : fb.toNat + 128 ≤ 2 ^ 64 := frame_noWrap (m := m0) (F := 128) (by omega)
  obtain ⟨⟨hTm, hTn⟩, ⟨hAm, hAn⟩, -⟩ := hts.footprint
  have hTn' : t.toNat + 728 ≤ 2 ^ 64 := hTn
  have hTF : NativeRustcVm.Apart t 728 fb 128 := apart_frame htok.1 hn (by native_decide)
  have hAF : NativeRustcVm.Apart a.addr (a.size) fb 128 := apart_frame htok.2.1 hn (by native_decide)
  have hRF : ∀ q, NativeRustcVm.InRange fb 128 q →
      ¬ NativeRustcVm.InRange t tstateBytes q ∧ ¬ NativeRustcVm.InRange a.addr (a.size) q :=
    fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart hTF hTn hfnw h hq,
      fun h ↦ not_inRange_of_apart hAF hAn hfnw h hq⟩
  have hfr : ∀ {d : MachineData}, Frame m0 128 slots d → (frameEnv m0 d 128 []).WF := fun hf ↦
    Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 128) hst (by native_decide)) hf.kept, hfnw⟩, trivial⟩
      (List.pairwise_singleton _ _)
  -- `b0`: the prologue, `bl read_digest`.
  have hm0 : Match (frameEnv m0 m0 128 []) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), trivial⟩
      frameBase_add.symm trivial trivial trivial trivial
  have hwf0 : (frameEnv m0 m0 128 []).WF :=
    Env.wf_of ⟨⟨frame_mapped (F := 128) hst (by native_decide), hfnw⟩, trivial⟩
      (List.pairwise_singleton _ _)
  unfold NativeRustcVmArm.Vm.TStateReadCommitment.entryLabel
  rw [hp.label (j := NativeRustcVmArm.Vm.TStateReadCommitment.entryOffset) NativeRustcVmArm.Vm.TStateReadCommitment.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf0 hm0 fun st1 hm1 hpc1 => ?_
  obtain ⟨hpro, hws1, hx0, hx1, hx20, hx22, hx21, hx19⟩ := after_eq run_b0 ▸ ok_b0
  have hf1 : Frame m0 128 slots st1.data := Frame.of_prologue hwf0 hm1 hpro slots_le
  have hs1 : SameOutside m0.dmem st1.data.dmem (NativeRustcVm.InRange fb 128) :=
    sameOutside_region hwf0 hm1 rfl hws1
  have hso1 : SameOutside m0.dmem st1.data.dmem (Out m0) :=
    SameOutside.mono hs1 fun q hq ↦ Or.inr (inRange_frame_stack hn (by native_decide) hq)
  have hX20 : st1.data.regs.X20 = m0.regs.X0 := UInt64.toBitVec_inj.mp (hm1.regs .X20 _ hx20)
  have hX22 : st1.data.regs.X22 = m0.regs.X1 := UInt64.toBitVec_inj.mp (hm1.regs .X22 _ hx22)
  have hX21 : st1.data.regs.X21 = m0.regs.X2 := UInt64.toBitVec_inj.mp (hm1.regs .X21 _ hx21)
  have hX19 : st1.data.regs.X19 = m0.regs.X3 := UInt64.toBitVec_inj.mp (hm1.regs .X19 _ hx19)
  refine call_read hrs hst hrc htok hpc1 hf1 (by
      show (st1.data.regs.getXReg .X0).toBitVec = _; rw [hm1.regs .X0 _ hx0]; rfl)
    (by show (st1.data.regs.getXReg .X1).toBitVec = _; rw [hm1.regs .X1 _ hx1]; rfl)
    (hts.frame hf1.kept hRF hs1) hso1 fun st2 hpc2 hf2 hout2 hnext2 hso2 hsv2 => ?_
  have h20₂ : st2.data.regs.X20 = m0.regs.X0 := (hsv2.1 .X20 rfl).trans hX20
  have h22₂ : st2.data.regs.X22 = m0.regs.X1 := (hsv2.1 .X22 rfl).trans hX22
  have h21₂ : st2.data.regs.X21 = m0.regs.X2 := (hsv2.1 .X21 rfl).trans hX21
  have h19₂ : st2.data.regs.X19 = m0.regs.X3 := (hsv2.1 .X19 rfl).trans hX19
  -- `b1`: the first tag.
  have hm2 : Match (frameEnv m0 st2.data 128 []) tagS st2.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), trivial⟩
      (by rw [hf2.sp]; exact (eval_ptr rfl).symm) trivial trivial trivial trivial
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 (hfr hf2)
    (hpc2.trans (by change Host.addrOf (k + NativeRustcVmArm.Vm.TStateReadCommitment.b0Offset + NativeRustcVmArm.Vm.TStateReadCommitment.b0.length) = Host.addrOf (k + NativeRustcVmArm.Vm.TStateReadCommitment.b1Offset); rw [Nat.add_assoc, NativeRustcVmArm.Vm.TStateReadCommitment.b0_next])) hm2 fun st3 hm3 hpc3 => ?_
  obtain ⟨hmid3, hmem3, hcs3⟩ := after_eq run_b1 ▸ ok_b1
  have hf3 : Frame m0 128 slots st3.data := Frame.of_block hf2 (hfr hf2) hm3 hmid3 slots_le
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq (hfr hf2) hmem3
  have hk3 : ∀ r, calleeSaved r = true → st3.data.regs.getXReg r = st2.data.regs.getXReg r :=
    fun r hr ↦ Match.reg_eq hm2 hm3 (by cases r <;> rfl) (hcs3 r hr)
  have hso3 : SameOutside m0.dmem st3.data.dmem (Out m0) := by rw [hd3]; exact hso2
  simp only [PcOk] at hpc3
  sym_simp at hpc3
  cases hr1 : readDigest.run s with
  | none =>
    rw [hr1] at hout2
    have h0 : NativeRustcVm.WordAt st2.data.dmem (off fb 8) 0 := hout2
    rw [load_ofMachine (o := 8) rfl h0] at hpc3
    simp (config := { decide := true }) only [↓reduceIte] at hpc3
    have hnone : (readCommitment m0.regs.X1.toNat m0.regs.X2.toNat m0.regs.X3.toNat).run s =
        none := by
      rw [NativeVm.Equiv.readCommitment_run, hr1]; rfl
    refine Eventually.mono (finish_fail hp hst (hpc3.trans (hp.label (j := NativeRustcVmArm.Vm.TStateReadCommitment.b4Offset) NativeRustcVmArm.Vm.TStateReadCommitment.label_3_at)) hf3)
      fun st' ⟨hpc', hx0', hd', hsv'⟩ ↦ ⟨hpc', ?_, ?_, ?_, hsv'⟩
    · rw [hnone, hx0']; rfl
    · intro u s' h; rw [hnone] at h; cases h
    · intro q hq; rw [hd']; exact hso3 q hq
  | some p =>
  obtain ⟨d, s1⟩ := p
  rw [hr1] at hout2
  obtain ⟨htag, hdigest⟩ := (hout2 : OptDigestAt st2.data.dmem (off fb 8) (some d))
  have hts2 : TStateAt st2.data.dmem t a s1 := hnext2 d s1 hr1
  have hw := wordsAt_iff.mp hdigest
  have hts3 : TStateAt st3.data.dmem t a s1 := hd3 ▸ hts2
  rw [load_ofMachine (o := 8) rfl htag] at hpc3
  simp (config := { decide := true }) only [↓reduceIte] at hpc3
  let nr := s1.roots.size
  have hnr : nr < 6 := by
    change s1.roots.size < maxRoots
    rw [readDigest_roots hr1]
    exact hroots
  have hwf3 : (frameEnv m0 st3.data 128 [(t, 728)]).WF :=
    Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 128) hst (by native_decide)) hf3.kept, hfnw⟩,
      ⟨Mapped.keeps hTm hf3.kept, hTn⟩, trivial⟩ (List.pairwise_pair.mpr (Apart.symm' hTF))
  have hm3' : Match (frameEnv m0 st3.data 128 [(t, 728)]) countS st3.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, trivial⟩
      (by rw [hf3.sp]; exact (eval_ptr rfl).symm)
      ⟨known_ptr rfl (by
        show st3.data.regs.X20.toBitVec = t
        rw [show st3.data.regs.X20 = st2.data.regs.X20 from hk3 .X20 rfl, h20₂]), trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf3
    (hpc3.trans (by rw [Nat.add_assoc, b1_next])) hm3' fun st7 hm7 hpc7 => ?_
  obtain ⟨hmid7, hx8₇, hx20₇, hw0₇, hw1₇, hw2₇, hw3₇, hws7, hcs7⟩ := after_eq run_b2 ▸ ok_b2
  have hf7 := Frame.of_block hf3 hwf3 hm7 hmid7 slots_le
  have hs7 : SameOutside st3.data.dmem st7.data.dmem (NativeRustcVm.InRange fb 128) :=
    sameOutside_region hwf3 hm7 (r := 0) rfl hws7
  have hts7 := hts3.frame (hm7.kept hwf3) hRF hs7
  have hso7 : SameOutside m0.dmem st7.data.dmem (Out m0) := fun q hq ↦ by
    rw [hs7 q (fun h ↦ hq (Or.inr (inRange_frame_stack hn (by native_decide) h))), hso3 q hq]
  have hreg7 (r : XReg) (hr : r ∈ [.X19, .X21, .X22]) (hcal : calleeSaved r = true) :
      st7.data.regs.getXReg r = st2.data.regs.getXReg r :=
    (UInt64.toBitVec_inj.mp (hm7.regs r _ (hcs7 r hr))).trans (hk3 r hcal)
  have hcnt : (frameEnv m0 st3.data 128 [(t, 728)]).load 1 720 8 = nr.toUInt64.toBitVec :=
    load_ofMachine (o := 720) rfl hts3.n_roots
  have hnr64 : nr.toUInt64.toBitVec.toNat = nr := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_toBitVec, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  simp only [PcOk] at hpc7
  sym_simp at hpc7
  rw [hcnt] at hpc7
  have hc7 : (!nr.toUInt64.toBitVec.ult (BitVec.ofNat 64 6)) = false := by
    simp only [BitVec.ult, hnr64, BitVec.toNat_ofNat]
    simp [show nr < 6 from hnr]
  rw [hc7] at hpc7
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc7
  -- `b5`: the root stored, the count advanced.
  have hX8₇ : (st7.data.regs.getXReg .X8).toBitVec.toNat = nr := by
    rw [hm7.regs .X8 _ hx8₇, Sym.eval, hcnt, hnr64]
  have hX20₇ : (st7.data.regs.getXReg .X20).toBitVec = t := by
    rw [hm7.regs .X20 _ hx20₇]; exact eval_ptr rfl
  set rb := off t (384 + 56 * nr) with hrbdef
  set cw := off t 720 with hcwdef
  have hrb : rb.toNat = t.toNat + (384 + 56 * nr) := toNat_off (by omega)
  have hcw : cw.toNat = t.toNat + 720 := toNat_off (by omega)
  have hTF' : t.toNat + 728 ≤ fb.toNat ∨ fb.toNat + 128 ≤ t.toNat := hTF
  have hwf7 : (frameEnv m0 st7.data 128 [(rb, 56), (cw, 8)]).WF := by
    refine Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 128) hst (by native_decide)) hf7.kept, hfnw⟩,
      ⟨Mapped.keeps (mapped_off hTm (by show 384 + 56 * nr + 56 ≤ 728; omega)) hf7.kept,
        by show rb.toNat + 56 ≤ 2 ^ 64; omega⟩,
      ⟨Mapped.keeps (mapped_off hTm (by show 720 + 8 ≤ 728; omega)) hf7.kept,
        by show cw.toNat + 8 ≤ 2 ^ 64; omega⟩, trivial⟩ (pairwise3 ?_ ?_ ?_)
    · show fb.toNat + 128 ≤ rb.toNat ∨ rb.toNat + 56 ≤ fb.toNat; omega
    · show fb.toNat + 128 ≤ cw.toNat ∨ cw.toNat + 8 ≤ fb.toNat; omega
    · show rb.toNat + 56 ≤ cw.toNat ∨ cw.toNat + 8 ≤ rb.toNat; omega
  have hm7' : Match (frameEnv m0 st7.data 128 [(rb, 56), (cw, 8)]) pushS st7.data := by
    refine match_ofMachine
      ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, rfl, nofun, trivial⟩
      (by rw [hf7.sp]; exact (eval_ptr rfl).symm) trivial trivial trivial ⟨?_, ?_, trivial⟩
    · show Sym.eval _ rootSym = rb + BitVec.ofInt 64 (-384)
      simp only [rootSym]
      sym_simp
      rw [Env.ofMachine_regs, Env.ofMachine_regs, hX20₇]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_mul, hX8₇, BitVec.toNat_add, hrb, ofInt_neg384,
        BitVec.toNat_ofNat]
      simp only [MemWidth.bits]
      omega
    · show (st7.data.regs.getXReg .X20).toBitVec = cw + BitVec.ofInt 64 (-720)
      rw [hX20₇]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hcw, ofInt_neg720]
      omega
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf7
    (hpc7.trans (by rw [Nat.add_assoc, NativeRustcVmArm.Vm.TStateReadCommitment.b2_next])) hm7' fun st8 hm8 hpc8 => ?_
  obtain ⟨hepi, hx0₈, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hwc, hws8⟩ := after_eq run_b3 ▸ ok_b3
  obtain ⟨hsv8, hsl8⟩ := Frame.epilogue hf7 hwf7 hm8 hepi
  have hx30 : st8.data.regs.X30 = m0.regs.X30 := hsl8 (80, .X30) (List.mem_cons_self ..)
  let env7 := frameEnv m0 st7.data 128 [(rb, 56), (cw, 8)]
  have hword (i : Nat) (hi : i < 4) : env7.load 0 (48 + 8 * i) 8 = (d.toList[i]'(by simpa using hi)).toBitVec := by
    have hl := hw i (by simpa using hi)
    simp only [off_off] at hl
    interval_cases i
    · have h := wordAt_write hm7 (r := 0) (o := 48) rfl (by native_decide) hw0₇
      rw [show (Sym.load 0 16 8).eval (frameEnv m0 st3.data 128 [(t, 728)]) = _ from
        load_ofMachine (o := 16) rfl (hd3 ▸ hl)] at h
      exact load_ofMachine (o := 48) rfl h
    · have h := wordAt_write hm7 (r := 0) (o := 56) rfl (by native_decide) hw1₇
      rw [show (Sym.load 0 24 8).eval (frameEnv m0 st3.data 128 [(t, 728)]) = _ from
        load_ofMachine (o := 24) rfl (hd3 ▸ hl)] at h
      exact load_ofMachine (o := 56) rfl h
    · have h := wordAt_write hm7 (r := 0) (o := 64) rfl (by native_decide) hw2₇
      rw [show (Sym.load 0 32 8).eval (frameEnv m0 st3.data 128 [(t, 728)]) = _ from
        load_ofMachine (o := 32) rfl (hd3 ▸ hl)] at h
      exact load_ofMachine (o := 64) rfl h
    · have h := wordAt_write hm7 (r := 0) (o := 72) rfl (by native_decide) hw3₇
      rw [show (Sym.load 0 40 8).eval (frameEnv m0 st3.data 128 [(t, 728)]) = _ from
        load_ofMachine (o := 40) rfl (hd3 ▸ hl)] at h
      exact load_ofMachine (o := 72) rfl h
  have hroot : RootAt st8.data.dmem rb ⟨d, m0.regs.X1.toNat, m0.regs.X2.toNat, m0.regs.X3.toNat⟩ := by
    refine ⟨m0.regs.X1.toNat_lt, m0.regs.X2.toNat_lt, m0.regs.X3.toNat_lt, ?_, ?_, ?_, ?_⟩
    · refine wordsAt_iff.mpr fun i hi ↦ ?_
      have hi4 : i < 4 := by simpa using hi
      interval_cases i
      · have h := wordAt_write hm8 (r := 1) (o := 0) rfl (by native_decide) hw0
        have he : env7.load 0 48 8 = (d.toList[0]'(by simp)).toBitVec := hword 0 (by native_decide)
        change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (env7.load 0 48 8)) at h
        rw [off_zero, he] at h
        simpa only [Nat.mul_zero, off_zero] using h
      · have h := wordAt_write hm8 (r := 1) (o := 8) rfl (by native_decide) hw1
        rwa [Sym.eval, hword 1 (by native_decide)] at h
      · have h := wordAt_write hm8 (r := 1) (o := 16) rfl (by native_decide) hw2
        rwa [Sym.eval, hword 2 (by native_decide)] at h
      · have h := wordAt_write hm8 (r := 1) (o := 24) rfl (by native_decide) hw3
        rwa [Sym.eval, hword 3 (by native_decide)] at h
    · have h := wordAt_write hm8 (r := 1) (o := 32) rfl (by native_decide) hw4
      have e : st7.data.regs.getXReg .X22 = m0.regs.X1 := (hreg7 .X22 (by simp) rfl).trans h22₂
      rw [toUInt64_toNat]
      simpa only [Sym.eval, Env.ofMachine_regs, e] using h
    · have h := wordAt_write hm8 (r := 1) (o := 40) rfl (by native_decide) hw5
      have e : st7.data.regs.getXReg .X21 = m0.regs.X2 := (hreg7 .X21 (by simp) rfl).trans h21₂
      rw [toUInt64_toNat]
      simpa only [Sym.eval, Env.ofMachine_regs, e] using h
    · have h := wordAt_write hm8 (r := 1) (o := 48) rfl (by native_decide) hw6
      have e : st7.data.regs.getXReg .X19 = m0.regs.X3 := (hreg7 .X19 (by simp) rfl).trans h19₂
      rw [toUInt64_toNat]
      simpa only [Sym.eval, Env.ofMachine_regs, e] using h
  have hvc := wordAt_write hm8 (r := 2) (o := 0) (b := cw) (sz := 8) rfl (by native_decide) hwc
  rw [off_zero] at hvc
  have hlc : env7.load 2 0 8 = nr.toUInt64.toBitVec :=
    load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hts7.n_roots)
  rw [show UInt64.ofBitVec ((Sym.bin .add .W64 (.load 2 0 8) (.lit 1)).eval env7) =
      (nr + 1).toUInt64 from by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hlc]; exact toUInt64_succ (by omega)] at hvc
  have hs8 : SameOutside st7.data.dmem st8.data.dmem (fun q ↦ Touch t tstateBytes (fun j ↦
      (384 + 56 * nr ≤ j ∧ j < 440 + 56 * nr) ∨ 720 ≤ j) q ∨ False) := by
    intro q hq
    refine hm8.get?_mem0 hwf7 fun hW ↦ hq (Or.inl ?_)
    rcases touch_of_written2 hwf7 (r := 1) (r' := 2) rfl rfl (by native_decide) hws8 hW with h | h
    · exact touch_sub hTn (by omega) (inRange_of_touch (by show rb.toNat + 56 ≤ 2 ^ 64; omega) h)
        fun j h1 h2 ↦ Or.inl ⟨by omega, by omega⟩
    · exact touch_sub hTn (by omega) h fun j h1 _ ↦ Or.inr h1
  have hts8 := hts7.with_root (hm8.kept hwf7) (fun _ h ↦ h.elim) hs8 hnr hroot hvc
  have hrun := NativeVm.Equiv.readCommitment_run m0.regs.X1.toNat m0.regs.X2.toNat m0.regs.X3.toNat s
  rw [hr1] at hrun
  refine .done _ ⟨by simp only [PcOk] at hpc8; rw [hpc8]; simp only [retOf, hx30], ?_, ?_, ?_, hsv8⟩
  · rw [hrun]
    exact UInt64.toBitVec_inj.mp (hm8.regs .X0 _ hx0₈)
  · intro u s' h
    rw [hrun] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact hts8
  · intro q hq
    rw [hs8 q (by
      rintro (⟨j, hj, -, rfl⟩ | h)
      · exact hq (Or.inl (inRange_off_self hj (by simp only [tstateBytes]; omega)))
      · exact h)]
    exact hso7 q hq

end
end NativeRustcVmArm.Transcript.ReadCommitment
