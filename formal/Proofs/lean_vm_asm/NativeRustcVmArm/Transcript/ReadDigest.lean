module

public import NativeRustcVmArm.Transcript.Callee
public import NativeRustcVmArm.Transcript.NextScalar
public import NativeRustcVmArm.Transcript.ReadDigest.Exec
public import NativeVm.Equiv.Transcript
public meta import NativeRustcVmArm.Transcript.ReadDigest.Exec

namespace NativeRustcVmArm.Transcript.ReadDigest

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateReadDigest
open NativeRustcVm.Transcript NativeVm.Model NativeRustcArm

public section

private theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 96 := by native_decide

private theorem fin_cases4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

variable [Host] {k : Nat}

private abbrev Changes (m : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange m.regs.X1.toBitVec 728 q ∨
    NativeRustcVm.InRange (stackBelow m readDigestStack) readDigestStack q

private abbrev AbsorbSpec := ∀ sp x, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWAbsorb.entryLabel)
  (AbsorbPre sp x) (AbsorbPost sp x)

/-- Both halves use the same local input; only the sponge and the lower stack change. -/
private theorem absorb_half (habs : AbsorbSpec) {m : MachineData} {st : MachineState}
    {a : NativeRustcVm.Region} {s : TState} {x : EW} {env : Env} {next : Int64}
    (hst : StackOk m readDigestStack) (hrc : RcAt m readDigestStack)
    (hok : TStateOk m m.regs.X1.toBitVec a readDigestStack)
    (hf : Frame m 96 slots st.data) (hts : TStateAt st.data.dmem m.regs.X1.toBitVec a s)
    (hs : SameOutside m.dmem st.data.dmem (Changes m))
    (hx0 : st.data.regs.X0.toBitVec = m.regs.X1.toBitVec)
    (hx1 : st.data.regs.X1.toBitVec = off (frameBase m 96) 8) (hx2 : st.data.regs.X2 = 1)
    (hx : NativeRustcVm.EWAt st.data.dmem (off (frameBase m 96) 8) x)
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.SpongeWAbsorb.entryLabel) next st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = next ∧ Frame m 96 slots st'.data ∧
      TStateAt st'.data.dmem m.regs.X1.toBitVec a { s with sponge := s.sponge.absorb x 1 } ∧
      SameOutside m.dmem st'.data.dmem (Changes m) ∧ Saved st.data st'.data) st := by
  let t := m.regs.X1.toBitVec
  let fb := frameBase m 96
  have hn := hst.2.1
  have hfnw : NoWrap fb 96 := frame_noWrap (m := m) (F := 96) (Nat.le_trans (by native_decide) hn)
  have hsnw : NativeRustcVm.NoWrap (stackBelow m readDigestStack) readDigestStack := by
    show _ + readDigestStack ≤ _
    rw [toNat_stackBelow hn]; have := m.regs.SP.toNat_lt; omega
  obtain ⟨⟨hTm, hTn⟩, ⟨_, hAn⟩, _⟩ := hts.footprint
  have hTn' : t.toNat + 728 ≤ 2 ^ 64 := hTn
  have hTF : Apart t 728 fb 96 := apart_frame hok.1 hn (by native_decide)
  have hspn : NoWrap t 368 := by show t.toNat + 368 ≤ _; omega
  have hS : Apart t 368 (stackBelow m readDigestStack) readDigestStack := by
    have h : Apart t 728 (stackBelow m readDigestStack) readDigestStack := hok.1
    unfold Apart at h ⊢
    omega
  have hR : Apart t 368 rcAddr 192 := by
    have h : Apart t 728 rcAddr 192 := hok.2.2
    unfold Apart at h ⊢
    omega
  have hrcOut : ∀ q, Changes m q → ¬ NativeRustcVm.InRange rcAddr 192 q := by
    rintro q (hq | hq) h
    · exact not_inRange_of_apart hok.2.2 hTn hrc.2.1 hq h
    · exact not_inRange_of_apart hrc.2.2 hrc.2.1 hsnw h hq
  have hdsp : st.data.regs.SP.toNat = m.regs.SP.toNat - 96 := by
    rw [← UInt64.toNat_toBitVec, hf.sp, frameBase_toNat hn (by native_decide)]
  have hout : OutOk st.data t a (off fb 8) 24 absorbStack :=
    OutOk.frame hst (by native_decide) (by native_decide) hf.sp hf.kept (by native_decide) hok hrc
  have hpre : AbsorbPre s.sponge x st.data := by
    unfold AbsorbPre
    rw [hx0, hx1]
    refine ⟨stackOk_callee hst hf.kept hf.sp (by native_decide) (by native_decide) (by native_decide),
      RcAt.callee hrc (rc_keep hs hrcOut) hn (by native_decide) hdsp (by native_decide),
      ⟨fun i hi ↦ hTm i (by show i < 728; unfold spongeBytes at hi; omega), hspn,
        apart_callee hS hf.sp hn (by native_decide) (by native_decide), hR⟩,
      hts.sponge, hx, hout.2.1,
      ?_,
      hout.2.2.2.2.1⟩
    have hb : Apart (off fb 8) 24 t 728 := hout.2.2.1
    change Apart (off fb 8) 24 t 368
    unfold Apart at hb ⊢
    omega
  refine call_then hpc (habs s.sponge x) hpre fun st' hpc' ⟨hsp, hs', hsv⟩ => ?_
  rw [hx0, hx2] at hsp
  rw [hx0] at hs'
  have hcal : ∀ q, NativeRustcVm.InRange (stackBelow st.data absorbStack) absorbStack q →
      NativeRustcVm.InRange (stackBelow m readDigestStack) readDigestStack q ∧
        ¬ NativeRustcVm.InRange fb 96 q := fun q hq ↦ inRange_callee hf.sp hn (by native_decide) (by native_decide) hq
  have hf' : Frame m 96 slots st'.data := by
    refine Frame.call hf hsv hs' (fun q hq ↦ ?_) hfnw slots_le
    rcases hq with hq | hq
    · exact not_inRange_of_apart hTF hTn hfnw (inRange_mono hq (by native_decide))
    · exact (hcal q hq).2
  refine .done _ ⟨hpc', hf', ?_, ?_, hsv⟩
  · refine hts.with_sponge (R := NativeRustcVm.InRange (stackBelow st.data absorbStack) absorbStack)
      hsv.2.2 (fun q hq ↦ ?_) (SameOutside.mono hs' fun q hq ↦ ?_) hsp
    · have hq' := (hcal q hq).1
      exact ⟨fun h ↦ not_inRange_of_apart hok.1 hTn hsnw h hq',
        fun h ↦ not_inRange_of_apart hok.2.1 hAn hsnw h hq'⟩
    · rcases hq with h | h
      · have ht := touch_of_inRange (b := t) (o := 0) (n := 368) (N := 728) hTn (by native_decide)
          (by rwa [off_zero])
        obtain ⟨j, hj, hw, hq⟩ := ht
        exact Or.inl ⟨j, hj, hw.2, hq⟩
      · exact Or.inr h
  · intro q hq
    rw [hs' q (fun h ↦ ?_), hs q hq]
    rcases h with h | h
    · exact hq (Or.inl (inRange_mono h (by native_decide)))
    · exact hq (Or.inr (hcal q h).1)

private theorem finish_none (hp : Placed code k) {m : MachineData} {st : MachineState}
    {a : NativeRustcVm.Region} {s : TState}
    (hst : StackOk m readDigestStack) (ho : OutOk m m.regs.X1.toBitVec a m.regs.X0.toBitVec 40 readDigestStack)
    (hf : Frame m 96 slots st.data) (hx0 : st.data.regs.X0.toBitVec = m.regs.X0.toBitVec)
    (hs : SameOutside m.dmem st.data.dmem (Changes m)) (hr : readDigest.run s = none)
    (hpc : st.pc = Host.addrOf (k + b5Offset)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ ReadDigestPost a s m st'.data) st := by
  let o := m.regs.X0.toBitVec
  have hn := hst.2.1
  have hfnw := frame_noWrap (m := m) (F := 96) (Nat.le_trans (by native_decide) hn)
  have hoF := apart_frame ho.2.2.2.2.1 hn (F := 96) (by native_decide)
  have hwf : (frameEnv m st.data 96 [(o, 40)]).WF :=
    Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 96) hst (by native_decide)) hf.kept, hfnw⟩,
      ⟨Mapped.keeps ho.1 hf.kept, ho.2.1⟩, trivial⟩ (List.pairwise_pair.mpr (Apart.symm' hoF))
  have hm : Match (frameEnv m st.data 96 [(o, 40)]) noneS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, trivial⟩
      (by rw [hf.sp]; exact (eval_ptr rfl).symm) ⟨known_ptr rfl hx0, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) run_b5 hwf hpc hm fun st1 hm1 hpc1 => ?_
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) (exec_after run_b5 run_b6_none) hwf hpc1 hm1
    fun st2 hm2 hpc2 => ?_
  obtain ⟨hepi, hwt, hws⟩ := ok_none
  rw [after_eq run_b6_none] at hepi hwt hws
  obtain ⟨hsv, hsl⟩ := Frame.epilogue hf hwf hm2 hepi
  have hx30 : st2.data.regs.X30 = m.regs.X30 := hsl (32, .X30) (List.mem_cons_self ..)
  have hw := wordAt_write hm2 (r := 1) (o := 0) (b := o) (sz := 40) rfl (by native_decide)
    (by simpa only [Nat.zero_add] using hwt)
  have hs2 := sameOutside_region hwf hm2 (r := 1) rfl hws
  refine .done _ ⟨by simp only [PcOk] at hpc2; rw [hpc2]; simp only [retOf, hx30], ?_⟩
  unfold ReadDigestPost
  rw [hr]
  refine ⟨?_, ?_, ?_, hsv⟩
  · rwa [off_zero] at hw
  · intro x s' h
    cases h
  · intro q hq
    rw [hs2 q fun h ↦ hq (Or.inl h)]
    exact hs q fun h ↦ hq (Or.inr h)

/-- The two absorb calls observe the words of one front token, without registering a root. -/
theorem readDigest_spec (hp : Placed code k)
    (habs : ∀ sp x, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWAbsorb.entryLabel)
      (AbsorbPre sp x) (AbsorbPost sp x)) (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label entryLabel) (ReadDigestPre a s) (ReadDigestPost a s) := by
  rintro m ⟨hst, hrc, hts, hok, ho⟩
  let t := m.regs.X1.toBitVec
  let o := m.regs.X0.toBitVec
  let fb := frameBase m 96
  have hn := hst.2.1
  have hfnw := frame_noWrap (m := m) (F := 96) (Nat.le_trans (by native_decide) hn)
  obtain ⟨⟨hTm, hTn⟩, ⟨_, hAn⟩, hTA⟩ := hts.footprint
  have hTF : Apart t 728 fb 96 := apart_frame hok.1 hn (by native_decide)
  have hAF : Apart a.addr a.size fb 96 := apart_frame hok.2.1 hn (by native_decide)
  have hoF : Apart o 40 fb 96 := apart_frame ho.2.2.2.2.1 hn (by native_decide)
  have hkeepF : ∀ q, NativeRustcVm.InRange fb 96 q →
      ¬ NativeRustcVm.InRange t tstateBytes q ∧ ¬ NativeRustcVm.InRange a.addr a.size q :=
    fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart hTF hTn hfnw h hq,
      fun h ↦ not_inRange_of_apart hAF hAn hfnw h hq⟩
  have wfFrame {d : MachineData} (hk : Kept m.dmem d.dmem) : (frameEnv m d 96 [(t, 728)]).WF :=
    Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 96) hst (by native_decide)) hk, hfnw⟩,
      ⟨Mapped.keeps hTm hk, hTn⟩, trivial⟩ (List.pairwise_pair.mpr (Apart.symm' hTF))
  have hwf0 := wfFrame (d := m) (fun _ h ↦ h)
  have hm0 : Match (frameEnv m m 96 [(t, 728)]) entryS m :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, trivial⟩
      frameBase_add.symm ⟨known_ptr rfl rfl, trivial⟩ trivial trivial trivial
  unfold entryLabel
  rw [hp.label NativeRustcVmArm.Vm.TStateReadDigest.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf0 hm0 fun st1 hm1 hpc1 => ?_
  obtain ⟨hpro, hx0, hx1, hws⟩ := after_eq run_b0 ▸ ok_b0
  have hf1 := Frame.of_prologue hwf0 hm1 hpro slots_le
  have hs1 : SameOutside m.dmem st1.data.dmem (NativeRustcVm.InRange fb 96) :=
    sameOutside_region hwf0 hm1 rfl hws
  have hso1 : SameOutside m.dmem st1.data.dmem (Changes m) :=
    SameOutside.mono hs1 fun q h ↦ Or.inr (inRange_frame_stack hn (by native_decide) h)
  have hX0 : st1.data.regs.X0.toBitVec = o := hm1.regs .X0 _ hx0
  have hX1 : st1.data.regs.X1.toBitVec = t := (hm1.regs .X1 _ hx1).trans (eval_ptr rfl)
  have hts1 := hts.frame hf1.kept hkeepF hs1
  have hgr := hts.sponge.ground
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  cases hg : s.sponge.ground with
  | some c =>
    rw [hg] at hgr
    have hl : (frameEnv m m 96 [(t, 728)]).load 1 336 8 = (1 : UInt64).toBitVec :=
      load_ofMachine (o := 336) rfl hgr.1
    rw [hl] at hpc1
    simp (config := { decide := true }) only [↓reduceIte] at hpc1
    exact finish_none hp hst ho hf1 hX0 hso1 (by simp [NativeVm.Equiv.readDigest_run, hg])
      (hpc1.trans (hp.label (j := b5Offset) label_3_at))
  | none =>
    rw [hg] at hgr
    have hl : (frameEnv m m 96 [(t, 728)]).load 1 336 8 = (0 : UInt64).toBitVec :=
      load_ofMachine (o := 336) rfl hgr
    rw [hl] at hpc1
    simp (config := { decide := true }) only [↓reduceIte] at hpc1
    let env1 := frameEnv m st1.data 96 [(t, 728)]
    have hwf1 := wfFrame hf1.kept
    have hm1' : Match env1 lenS st1.data :=
      match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, trivial⟩
        (by rw [hf1.sp]; exact (eval_ptr rfl).symm) ⟨known_ptr rfl hX1, trivial⟩ trivial trivial trivial
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf1
      (hpc1.trans (by change Host.addrOf (k + (b0Offset + b0.length)) = _; rw [b0_next])) hm1'
      fun st2 hm2 hpc2 => ?_
    obtain ⟨hm2ok, hm2mem, hx0', hx1', hx8'⟩ := after_eq run_b1 ▸ ok_b1
    have hf2 := Frame.of_block hf1 hwf1 hm2 hm2ok slots_le
    have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq hwf1 hm2mem
    have hX0' : st2.data.regs.X0.toBitVec = o := (hm2.regs .X0 _ hx0').trans hX0
    have hX1' : st2.data.regs.X1.toBitVec = t := (hm2.regs .X1 _ hx1').trans (eval_ptr rfl)
    have hts2 : TStateAt st2.data.dmem t a s := hd2 ▸ hts1
    have hso2 : SameOutside m.dmem st2.data.dmem (Changes m) := hd2 ▸ hso1
    obtain ⟨q, _, hqw, hlw, hb, hqa⟩ := hts2.proof
    rw [off_off] at hlw
    have hlen : s.proof.length < 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos s.proof.length with h | h
      · omega
      · have := hqa h; have := q.isLt; have := hts2.proof_end; omega
    have hlenW : env1.load 1 376 8 = s.proof.length.toUInt64.toBitVec :=
      load_ofMachine (o := 376) rfl (hd2 ▸ hlw)
    have hX8 : st2.data.regs.X8.toBitVec = s.proof.length.toUInt64.toBitVec :=
      (hm2.regs .X8 _ hx8').trans hlenW
    simp only [PcOk] at hpc2
    sym_simp at hpc2
    rw [hlenW] at hpc2
    have h31 : (s.proof.length.toUInt64.toBitVec == 31#64) = decide (s.proof.length = 31) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      constructor
      · intro h
        have e := congrArg BitVec.toNat h
        rwa [UInt64.toNat_toBitVec, NextScalar.toNat_toUInt64 hlen] at e
      · intro h; rw [h]; rfl
    have hlt : s.proof.length.toUInt64.toBitVec.ult 31#64 = decide (s.proof.length < 31) := by
      simp only [BitVec.ult, UInt64.toNat_toBitVec, NextScalar.toNat_toUInt64 hlen]
      rfl
    rw [h31, hlt] at hpc2
    by_cases h32 : 32 ≤ s.proof.length
    swap
    · have hcond : (decide (s.proof.length < 31) || decide (s.proof.length = 31)) = true := by
        by_cases h : s.proof.length < 31
        · simp [h]
        · simp [show s.proof.length = 31 by omega]
      simp only [hcond, ↓reduceIte] at hpc2
      exact finish_none hp hst ho hf2 hX0' hso2 (by simp [NativeVm.Equiv.readDigest_run, hg, h32])
        (hpc2.trans (hp.label (j := b5Offset) label_3_at))
    simp only [show ¬ s.proof.length < 31 by omega, show s.proof.length ≠ 31 by omega,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hpc2
    obtain ⟨haq1, haq2⟩ := hqa (by omega)
    have hq32 : q.toNat + 32 < 2 ^ 64 := by have := hts2.proof_end; omega
    let env2 := frameEnv m st2.data 96 [(t, 728), (q, 32)]
    have hwf2 : env2.WF := by
      refine Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 96) hst (by native_decide)) hf2.kept, hfnw⟩,
        ⟨Mapped.keeps hTm hf2.kept, hTn⟩, ⟨fun i hi ↦ ?_, le_of_lt hq32⟩, trivial⟩ ?_
      · show (st2.data.dmem.get? _).isSome
        rw [hb i (by omega)]; rfl
      · refine List.Pairwise.cons (fun e he ↦ ?_) (List.pairwise_pair.mpr ?_)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact Apart.symm' hTF
          · have h : NativeRustcVm.Apart a.addr a.size fb 96 := hAF
            unfold NativeRustcVm.Apart at h
            show fb.toNat + 96 ≤ q.toNat ∨ q.toNat + 32 ≤ fb.toNat
            omega
        · have h : NativeRustcVm.Apart t 728 a.addr a.size := hTA
          unfold NativeRustcVm.Apart at h
          show t.toNat + 728 ≤ q.toNat ∨ q.toNat + 32 ≤ t.toNat
          omega
    have hlq : env2.load 1 368 8 = q := load_ofMachine (o := 368) rfl hqw
    have hm2' : Match env2 firstS st2.data :=
      match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, rfl, nofun, trivial⟩
        (by rw [hf2.sp]; exact (eval_ptr rfl).symm) ⟨known_ptr rfl hX1', trivial⟩ trivial trivial
        ⟨by change env2.load 1 368 8 = q + BitVec.ofInt 64 0; rw [hlq, ofInt_zero64, BitVec.add_zero], trivial⟩
    refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf2
      (hpc2.trans (by rw [Nat.add_assoc, b1_next])) hm2' fun st3 hm3 hpc3 => ?_
    obtain ⟨hm3ok, hx0₃, hx1₃, hx2₃, hx19₃, hx20₃, hx21₃, hregs, hw0, hw1, hw2, hpw, hlw', hws3⟩ :=
      after_eq run_b2 ▸ ok_b2
    have hf3 := Frame.of_block hf2 hwf2 hm3 hm3ok slots_le
    have hs3 : SameOutside st2.data.dmem st3.data.dmem (fun q' ↦
        Touch t tstateBytes (fun j ↦ 368 ≤ j ∧ j < 384) q' ∨ NativeRustcVm.InRange fb 96 q') :=
      fun q' hq ↦ hm3.get?_mem0 hwf2 fun hw ↦ hq (by
        have hws' (w : Write) (hw : w ∈ _) := hws3 w hw
        apply touch_of_written2 hwf2 (r := 1) (r' := 0) rfl rfl (by native_decide) _ hw
        intro w h
        rcases hws' w h with ⟨hr, -, hhi⟩ | h
        · exact Or.inr ⟨hr, hhi⟩
        · exact Or.inl h)
    have hbound : ∀ q', (Touch t tstateBytes (fun j ↦ 368 ≤ j ∧ j < 384) q' ∨
        NativeRustcVm.InRange fb 96 q') → Changes m q' := fun q' hq ↦
      hq.elim (fun h ↦ Or.inl (inRange_of_touch hTn h))
        (fun h ↦ Or.inr (inRange_frame_stack hn (by native_decide) h))
    have hso3 : SameOutside m.dmem st3.data.dmem (Changes m) :=
      fun q' hq ↦ by rw [hs3 q' (fun h ↦ hq (hbound q' h)), hso2 q' hq]
    have hX0₃ : st3.data.regs.X0.toBitVec = t := (hm3.regs .X0 _ hx0₃).trans (eval_ptr rfl)
    have hX1₃ : st3.data.regs.X1.toBitVec = off fb 8 := hm3.regs .X1 _ hx1₃
    have hX2₃ : st3.data.regs.X2 = 1 := UInt64.toBitVec_inj.mp (hm3.regs .X2 _ hx2₃)
    have hX19₃ : st3.data.regs.X19.toBitVec = t := (hm3.regs .X19 _ hx19₃).trans (eval_ptr rfl)
    have hX20₃ : st3.data.regs.X20 = 1 := UInt64.toBitVec_inj.mp (hm3.regs .X20 _ hx20₃)
    have hX21₃ : st3.data.regs.X21.toBitVec = o := (hm3.regs .X21 _ hx21₃).trans hX0'
    let d := digestWords s.proof
    have hwords (i : Fin 4) : (le8 2 (8 * i.val)).eval env2 = d[i].toBitVec := by
      have hw : NativeRustcVm.WordAt st2.data.dmem (off q (8 * i.val)) (wordAt s.proof (8 * i.val)) :=
        wordAt_of_bytesAt hb (by have := i.isLt; omega)
      rw [show d[i] = wordAt s.proof (8 * i.val) by
        rcases fin_cases4 i with rfl | rfl | rfl | rfl <;> rfl]
      exact le8_ofMachine rfl hw
    have hD₃ (i : Fin 4) : (st3.data.regs.getXReg (digestReg i)).toBitVec = d[i].toBitVec :=
      (hm3.regs _ _ (hregs i)).trans (hwords i)
    let low : EW := ⟨d[0], d[1], 0⟩
    let high : EW := ⟨d[2], d[3], 0⟩
    have hlo : NativeRustcVm.EWAt st3.data.dmem (off fb 8) low := by
      refine ewAt_iff.mpr ⟨?_, ?_, ?_⟩
      · have h := wordAt_write hm3 (r := 0) (o := 8) rfl (by native_decide) hw0
        have e : (le8 2 0).eval env2 = d[0].toBitVec := hwords 0
        rwa [e] at h
      · have h := wordAt_write hm3 (r := 0) (o := 16) rfl (by native_decide) hw1
        rw [show 8 = 8 * (1 : Fin 4).val from rfl, hwords (1 : Fin 4)] at h
        rwa [off_off]
      · have h := wordAt_write hm3 (r := 0) (o := 24) rfl (by native_decide) hw2
        rwa [off_off]
    have hpw' : NativeRustcVm.WordAt st3.data.dmem (off t 368) (UInt64.ofBitVec (off q 32)) := by
      have h := wordAt_write hm3 (r := 1) (o := 368) rfl (by native_decide) hpw
      simpa only [Sym.eval, BinOp.apply, low_W64, ext_W64, hlq] using h
    have hlw'' : NativeRustcVm.WordAt st3.data.dmem (off (off t 368) 8) (s.proof.drop 32).length.toUInt64 := by
      have h := wordAt_write hm3 (r := 1) (o := 376) rfl (by native_decide) hlw'
      have he : env2.regs .X8 - 32#64 = BitVec.ofNat 64 (s.proof.drop 32).length := by
        change st2.data.regs.X8.toBitVec - 32#64 = _
        rw [hX8, List.length_drop]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, UInt64.toNat_toBitVec,
          NextScalar.toNat_toUInt64 hlen]
        omega
      rw [off_off]
      change NativeRustcVm.WordAt st3.data.dmem (off t 376) (UInt64.ofBitVec (BitVec.ofNat 64 (s.proof.drop 32).length))
      simpa only [Sym.eval, BinOp.apply, low_W64, ext_W64, he] using h
    have hq' : (off q 32).toNat = q.toNat + 32 := toNat_off hq32
    have hslice : SliceAt st3.data.dmem (off t 368) a (s.proof.drop 32) := by
      refine ⟨off q 32, fun h ↦ by rw [h] at hq'; simp at hq', hpw', hlw'', ?_, fun h ↦ ?_⟩
      · have hbytes := bytesAt_drop hb 32
        refine bytesAt_congr hbytes fun i hi ↦ hs3 _ fun h ↦ ?_
        rw [List.length_drop] at hi
        have hin : NativeRustcVm.InRange a.addr a.size (off q 32 + BitVec.ofNat 64 i) := by
          rw [off_add, inRange_iff' hAn, toNat_off (by have := hts2.proof_end; omega)]
          omega
        rcases h with h | h
        · exact not_inRange_of_apart hTA hTn hAn (inRange_of_touch hTn h) hin
        · exact (hkeepF _ h).2 hin
      · rw [List.length_drop] at h ⊢
        rw [hq']; omega
    have hts3 := hts2.with_proof (hm3.kept hwf2) hkeepF hs3 hslice
    refine (absorb_half habs hst hrc hok hf3 hts3 hso3 hX0₃ hX1₃ hX2₃ hlo hpc3).bind
      (fun st4 ⟨hpc4, hf4, hts4, hso4, hsv4⟩ ↦ ?_)
    have hwf4 : (frameEnv m st4.data 96 []).WF :=
      Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 96) hst (by native_decide)) hf4.kept, hfnw⟩, trivial⟩
        (List.pairwise_singleton _ _)
    have hm4 : Match (frameEnv m st4.data 96 []) secondS st4.data :=
      match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), trivial⟩
        (by rw [hf4.sp]; exact (eval_ptr rfl).symm) trivial trivial trivial trivial
    have hreg4 (r : XReg) (hr : calleeSaved r = true) :
        st4.data.regs.getXReg r = st3.data.regs.getXReg r := hsv4.1 r hr
    refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf4
      (hpc4.trans (by rw [Nat.add_assoc, b2_next])) hm4 fun st5 hm5 hpc5 => ?_
    obtain ⟨hm5ok, hx0₅, hx1₅, hx2₅, hpres5, hw0', hw1', hw2', hws5⟩ := after_eq run_b3 ▸ ok_b3
    have hf5 := Frame.of_block hf4 hwf4 hm5 hm5ok slots_le
    have hs5 : SameOutside st4.data.dmem st5.data.dmem (NativeRustcVm.InRange fb 96) :=
      sameOutside_region hwf4 hm5 rfl hws5
    have hso5 : SameOutside m.dmem st5.data.dmem (Changes m) := fun q' hq ↦ by
      rw [hs5 q' (fun h ↦ hq (Or.inr (inRange_frame_stack hn (by native_decide) h))), hso4 q' hq]
    have hts5 := hts4.frame (hm5.kept hwf4) hkeepF hs5
    have hX0₅ : st5.data.regs.X0.toBitVec = t := by
      show (st5.data.regs.getXReg .X0).toBitVec = t
      rw [hm5.regs .X0 _ hx0₅]
      change st4.data.regs.X19.toBitVec = _
      exact (congrArg UInt64.toBitVec (hreg4 .X19 rfl)).trans hX19₃
    have hX1₅ : st5.data.regs.X1.toBitVec = off fb 8 := hm5.regs .X1 _ hx1₅
    have hX2₅ : st5.data.regs.X2 = 1 := UInt64.toBitVec_inj.mp (hm5.regs .X2 _ hx2₅)
    have hR5 (r : XReg) (hr : r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25])
        (hcal : calleeSaved r = true) : st5.data.regs.getXReg r = st3.data.regs.getXReg r :=
      (UInt64.toBitVec_inj.mp (hm5.regs r _ (hpres5 r hr))).trans (hreg4 r hcal)
    have h24 : (frameEnv m st4.data 96 []).regs .X24 = d[2].toBitVec :=
      (congrArg UInt64.toBitVec (hreg4 .X24 rfl)).trans (hD₃ 2)
    have h25 : (frameEnv m st4.data 96 []).regs .X25 = d[3].toBitVec :=
      (congrArg UInt64.toBitVec (hreg4 .X25 rfl)).trans (hD₃ 3)
    have hhi : NativeRustcVm.EWAt st5.data.dmem (off fb 8) high := by
      refine ewAt_iff.mpr ⟨?_, ?_, ?_⟩
      · have h := wordAt_write hm5 (r := 0) (o := 8) rfl (by native_decide) hw0'
        rwa [Sym.eval, h24] at h
      · have h := wordAt_write hm5 (r := 0) (o := 16) rfl (by native_decide) hw1'
        rw [Sym.eval, h25] at h
        rwa [off_off]
      · have h := wordAt_write hm5 (r := 0) (o := 24) rfl (by native_decide) hw2'
        rwa [off_off]
    refine (absorb_half habs hst hrc hok hf5 hts5 hso5 hX0₅ hX1₅ hX2₅ hhi hpc5).bind
      (fun st6 ⟨hpc6, hf6, hts6, hso6, hsv6⟩ ↦ ?_)
    have hR6 (r : XReg) (hr : r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25])
        (hcal : calleeSaved r = true) : st6.data.regs.getXReg r = st3.data.regs.getXReg r :=
      (hsv6.1 r hcal).trans (hR5 r hr hcal)
    have hX21₆ : st6.data.regs.X21.toBitVec = o :=
      (congrArg UInt64.toBitVec (hR6 .X21 (by simp) rfl)).trans hX21₃
    have hwf6 : (frameEnv m st6.data 96 [(o, 40)]).WF :=
      Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 96) hst (by native_decide)) hf6.kept, hfnw⟩,
        ⟨Mapped.keeps ho.1 hf6.kept, ho.2.1⟩, trivial⟩ (List.pairwise_pair.mpr (Apart.symm' hoF))
    have hm6 : Match (frameEnv m st6.data 96 [(o, 40)]) outS st6.data :=
      match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, trivial⟩
        (by rw [hf6.sp]; exact (eval_ptr rfl).symm) ⟨known_ptr rfl hX21₆, trivial⟩ trivial trivial trivial
    refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf6
      (hpc6.trans (by rw [Nat.add_assoc, b3_next])) hm6 fun st7 hm7 hpc7 => ?_
    refine exec_at (infix_of b6_in_code (by simp [b6]) hp) (exec_after run_b4 run_b6_some) hwf6
      ((show st7.pc = Labels.label label_4 from hpc7).trans (hp.label (j := b6Offset) label_4_at)) hm7
      fun st8 hm8 hpc8 => ?_
    obtain ⟨hepi, hwt, hdw, hws8⟩ := ok_some
    rw [after_eq run_b6_some] at hepi hwt hdw hws8
    obtain ⟨hsv8, hsl8⟩ := Frame.epilogue hf6 hwf6 hm8 hepi
    have hx30 : st8.data.regs.X30 = m.regs.X30 := hsl8 (32, .X30) (List.mem_cons_self ..)
    have hs8 : SameOutside st6.data.dmem st8.data.dmem (NativeRustcVm.InRange o 40) :=
      sameOutside_region hwf6 hm8 (r := 1) rfl hws8
    have hout : OptDigestAt st8.data.dmem o (some d) := by
      refine ⟨?_, wordsAt_iff.mpr (fun i hi ↦ ?_)⟩
      · have hw := wordAt_write hm8 (r := 1) (o := 0) (b := o) (sz := 40) rfl (by native_decide)
          (by simpa only [Nat.zero_add] using hwt)
        have ht : (frameEnv m st6.data 96 [(o, 40)]).regs .X20 = (1 : UInt64).toBitVec :=
          (congrArg UInt64.toBitVec (hR6 .X20 (by simp) rfl)).trans (congrArg UInt64.toBitVec hX20₃)
        rwa [off_zero, Sym.eval, ht] at hw
      · have hi4 : i < 4 := by simpa using hi
        let j : Fin 4 := ⟨i, hi4⟩
        have hw := wordAt_write hm8 (r := 1) (o := 8 + 8 * i) (b := o) (sz := 40) rfl (by omega) (hdw j)
        have hr := hR6 (digestReg j)
          (by rcases fin_cases4 j with h | h | h | h <;> simp [h, digestReg])
          (by rcases fin_cases4 j with h | h | h | h <;> rw [h] <;> native_decide)
        have hd : (frameEnv m st6.data 96 [(o, 40)]).regs (digestReg j) = d[j].toBitVec :=
          (congrArg UInt64.toBitVec hr).trans (hD₃ j)
        rw [Sym.eval, hd] at hw
        rw [off_off, Vector.getElem_toList]
        exact hw
    have hts8 := hts6.frame (hm8.kept hwf6) (fun q' h ↦ ⟨
      fun h' ↦ not_inRange_of_apart ho.2.2.1 ho.2.1 hTn h h',
      fun h' ↦ not_inRange_of_apart ho.2.2.2.1 ho.2.1 hAn h h'⟩) hs8
    refine .done _ ⟨by simp only [PcOk] at hpc8; rw [hpc8]; simp only [retOf, hx30], ?_⟩
    unfold ReadDigestPost
    rw [NativeVm.Equiv.readDigest_run]
    simp only [hg, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, h32, Option.map_some]
    refine ⟨hout, ?_, fun q' hq ↦ ?_, hsv8⟩
    · intro v s' h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact hts8
    · rw [hs8 q' (fun h ↦ hq (Or.inl h)), hso6 q' (fun h ↦ hq (Or.inr h))]

end
end NativeRustcVmArm.Transcript.ReadDigest
