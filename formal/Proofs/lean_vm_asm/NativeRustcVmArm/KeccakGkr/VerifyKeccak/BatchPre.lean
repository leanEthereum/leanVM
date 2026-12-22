module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.FrameV6
public meta import Bridge.NativeRustcVmArm.Code.Vm.VerifyKeccak
public meta import NativeRustcVmArm.KeccakGkr.VerifyKeccak.Exec
public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateSampleChallenges.Names
public import Bridge.Elf.Arm.Spec.Mem
public import NativeRustcVm.Transcript.Loop

/-! The entry guard and the word-batching challenge of `verify_keccak`. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVm (Region EWsAt InAny)
open NativeRustcVm.Transcript NativeVm.Model

@[expose] public section

/-- The seven arguments used again after calls. -/
structure BatchRegs (m0 m : MachineData) : Prop where
  x19 : m.regs.X19 = m0.regs.X6
  x20 : m.regs.X20 = m0.regs.X0
  x21 : m.regs.X21 = m0.regs.X3
  x22 : m.regs.X22 = m0.regs.X2
  x23 : m.regs.X23 = m0.regs.X4
  x24 : m.regs.X24 = m0.regs.X5
  x25 : m.regs.X25 = m0.regs.X7

end

sym_block runPrologue := exec b1 (match exec b0 entryS with
  | some (st, _) => st
  | none => entryS)

public section

variable {m0 m : MachineData} {a : Region} {s : TState} {inst values : Array EW}

theorem BatchRegs.kept (h : BatchRegs m0 m) {st : MachineData}
    (hr : ∀ r, calleeSaved r = true → st.regs.getXReg r = m.regs.getXReg r) : BatchRegs m0 st :=
  ⟨(hr .X19 rfl).trans h.x19, (hr .X20 rfl).trans h.x20, (hr .X21 rfl).trans h.x21,
    (hr .X22 rfl).trans h.x22, (hr .X23 rfl).trans h.x23, (hr .X24 rfl).trans h.x24,
    (hr .X25 rfl).trans h.x25⟩

/-- A byte of the frame lies in the entire stack. -/
theorem frame_in (hs : StackOk m0 verifyKeccakStack) {q : BitVec 64}
    (hq : InRange (base m0 3648) 3648 q) : InRange (base m0 verifyKeccakStack) verifyKeccakStack q := by
  have hn := hs.2.1
  have hF := frame_le
  have hf := hF.trans hn
  rw [Sym.inRange_iff (base_noWrap hf), base_toNat hf] at hq
  exact (Sym.inRange_iff (base_noWrap hn)).mpr (by rw [base_toNat hn]; omega)

section
variable [Labels]

/-- An operation on frame locals does not change the transcript or its proof bytes. -/
theorem frame_keeps_t (hpre : VerifyKeccakPre a s inst values m0) {d d' : Mem 64} {t : TState}
    (ht : TStateAt d (tA m0) a t) (hk : Kept d d') {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hR : ∀ q, R q → InRange (base m0 3648) 3648 q) :
    TStateAt d' (tA m0) a t := by
  have ha := mainAreas hpre
  have hn := hpre.1.2.1
  have hfn := base_noWrap (frame_le.trans hn)
  have iT : (⟨tA m0, tstateBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have iA : a ∈ inputs a inst values m0 := by simp [inputs]
  refine ht.frame hk (fun q hq ↦ ⟨?_, ?_⟩) hs
  · intro h
    exact NativeRustcVm.Apart.not_inRange (apart_frame hn frame_le (Areas.apart_stack ha iT))
      (Areas.ok ha (.inl iT)).2 hfn h (hR _ hq)
  · intro h
    exact NativeRustcVm.Apart.not_inRange (apart_frame hn frame_le (Areas.stack_rs ha iA).symm)
      (Areas.ok ha (.inr iA)).2 hfn h (hR _ hq)

/-- A local output is apart from the transcript, its input proof, and the round constants. -/
theorem local_out (hpre : VerifyKeccakPre a s inst values m0) (hb : Body m0 m) {o n N : Nat}
    (ho : o + n ≤ 3648) (hN : 3648 + N ≤ verifyKeccakStack) :
    OutOk m (tA m0) a (loc m0 o) n N := by
  have ha := mainAreas hpre
  have hs := hpre.1
  have hn := hs.2.1
  have hf := frame_le.trans hn
  have hl := loc_toNat hs (by omega : o ≤ 3648)
  have hbase := base_toNat hf
  have iT : (⟨tA m0, tstateBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have iA : a ∈ inputs a inst values m0 := by simp [inputs]
  have iR : rcRegion ∈ inputs a inst values m0 := by simp [inputs]
  have get {p : BitVec 64} {k : Nat} (h : Apart p k (base m0 3648) 3648) : Apart (loc m0 o) n p k :=
    NativeRustcVm.Apart.mono h.symm (by rw [hl, hbase]; omega) (by rw [hl, hbase]; omega) le_rfl le_rfl
  exact ⟨(loc_ok hs hb ho).1, (loc_ok hs hb ho).2,
    get (apart_frame hn frame_le (Areas.apart_stack ha iT)),
    get (apart_frame hn frame_le (Areas.stack_rs ha iA).symm),
    loc_offStack hs hb (by omega) hN,
    get (apart_frame hn frame_le (Areas.stack_rs ha iR).symm)⟩

/-- Round constants for a transcript call from the verifier frame. -/
theorem callRc (hpre : VerifyKeccakPre a s inst values m0) (hb : Body m0 m) {N : Nat}
    (hle : 3648 + N ≤ verifyKeccakStack) : RcAt m N := by
  have hr : rcRegion ∈ inputs a inst values m0 := by simp [inputs]
  have he := body_read hpre.1 (mainAreas hpre) hb hr
  exact ⟨NativeRustcVm.Tables.WordsAt.of_same hpre.2.1.1 he (by change _ ≤ 192; native_decide),
    hpre.2.1.2.1, hb.apart hpre.1.2.1 hpre.2.1.2.2 hle⟩

/-- The transcript's footprint for a call from the verifier frame. -/
theorem callT (hpre : VerifyKeccakPre a s inst values m0) (hb : Body m0 m) {N : Nat}
    (hle : 3648 + N ≤ verifyKeccakStack) : TStateOk m (tA m0) a N := by
  have ha := mainAreas hpre
  have hn := hpre.1.2.1
  have it : (⟨tA m0, tstateBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have ia : a ∈ inputs a inst values m0 := by simp [inputs]
  have ir : rcRegion ∈ inputs a inst values m0 := by simp [inputs]
  exact ⟨hb.apart hn (Areas.apart_stack ha it) hle,
    hb.apart hn (Areas.stack_rs ha ia).symm hle, Areas.apart_rs ha it ir⟩

end

/-- The first `n` bytes of a local are inside the frame. -/
theorem local_in (hs : StackOk m0 verifyKeccakStack) {o n : Nat} (hle : o + n ≤ 3648)
    {q : BitVec 64} (hq : InRange (loc m0 o) n q) : InRange (base m0 3648) 3648 q := by
  have hn := frame_le.trans hs.2.1
  have hw := base_noWrap hn
  rw [Sym.inRange_iff (NativeRustcVm.NoWrap.sub hw hle), loc_toNat hs (by omega)] at hq
  exact (Sym.inRange_iff hw).mpr (by rw [base_toNat hn]; omega)

variable [Host] {k : Nat}

/-- Execute one of the transcript sampling calls into a local buffer. -/
theorem sampleLocal (hpre : VerifyKeccakPre a s inst values m0)
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s)) {st : MachineState} {next : Int64}
    (hb : Body m0 st.data) (hr : BatchRegs m0 st.data) {t : TState} (ht : TStateAt st.data.dmem (tA m0) a t)
    {o n : Nat} (hle : o + 24 * n ≤ 3568)
    (e0 : st.data.regs.X0.toBitVec = tA m0) (e1 : st.data.regs.X1.toBitVec = loc m0 o)
    (e2 : st.data.regs.X2.toNat = n)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel ∧ retOf st.data = next)
    {R : MachineState → Prop}
    (cont : ∀ m xs t', Body m0 m → BatchRegs m0 m → (sampleChallenges n).run t = some (xs, t') →
      xs.size = n → EWsAt m.dmem (loc m0 o) xs.toList → TStateAt m.dmem (tA m0) a t' →
      Saved st.data m → SameOutside st.data.dmem m.dmem (fun q ↦ InRange (loc m0 o) (24 * n) q ∨
        InRange (tA m0) tstateBytes q ∨ InRange (stackBelow st.data sampleChallengesStack) sampleChallengesStack q) →
      Eventually (step1 Host.exe) R ⟨m, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hs := hpre.1
  have hn : 3648 + sampleChallengesStack ≤ verifyKeccakStack := by native_decide
  have ha := mainAreas hpre
  refine hb.leafIn hs.2.1 hn (by omega) keep_cs
    (fun p hp ↦ ⟨slots_fit p hp, .inr (hle.trans (slots_lower p hp))⟩)
    (fun _ q ↦ body_outside hs ha q) (hsc a t) hpc ?_ (fun _ q ↦ ⟨?_, q.2.2⟩) ?_
  · unfold SampleChallengesPre
    rw [e0, e1, e2]
    exact ⟨body_stack hs hb hn, callRc hpre hb hn, ht, callT hpre hb hn, local_out hpre hb (by omega) hn⟩
  · apply NativeRustcVm.SameOutside.mono q.2.1
    intro p hp
    rcases hp with hp | hp | hp
    · exact .inr (.inl (by rwa [e1, e2] at hp))
    · exact .inr (.inr ⟨⟨tA m0, tstateBytes⟩, by simp [outputs], by rwa [e0] at hp⟩)
    · exact .inl hp
  · intro m hf ⟨⟨xs, t', hrun, hxs, ht'⟩, hsame, hsv⟩ hcs
    rw [e2] at hrun hsame
    rw [e1] at hxs hsame
    rw [e0] at ht' hsame
    have hsz := hrun
    rw [sampleChallenges_eq] at hsz
    exact cont m xs t' hf (hr.kept hcs) hrun (pushes_size hsz) hxs ht' hsv hsame

/-- Enter the frame and squeeze the word-batching challenge into the local at 8. -/
theorem sampleWord (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel)
      (SqueezePre sp) (SqueezePost sp)) {R : MachineState → Prop}
    (cont : ∀ m x sj, Body m0 m → BatchRegs m0 m → sampleChallenge.run s = some (x, sj) →
      NativeRustcVm.EWAt m.dmem (loc m0 8) x → TStateAt m.dmem (tA m0) a sj →
      Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have ha := mainAreas hpre
  have hpre' := hpre
  obtain ⟨hs, _, _, _, _, _, _, hts, h3, h1, hmin, _, _, _, _, _, _⟩ := hpre'
  have hn := hs.2.1
  have hsp := frame_le.trans hn
  have hcond : m0.regs.X3 = m0.regs.X1 := UInt64.toNat_inj.mp (h3.symm.trans h1)
  let e := bodyEnv m0 m0
  have hwf : e.WF :=
    Env.wf_of ⟨⟨frame_mapped hs frame_le, base_noWrap hsp⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match e entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hs frame_le (by native_decide), trivial⟩
      (by simp [Sym.eval, base_add_eq]) trivial trivial trivial trivial
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) e0 hwf hm0 fun st hm hpc ↦ ?_
  have hpc1 : st.pc = Host.addrOf (k + b1Offset) := by
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply] at hpc
    have hb : (m0.regs.X1.toBitVec).ult (BitVec.ofNat 64 4) = false := by
      rw [BitVec.ult, UInt64.toNat_toBitVec, BitVec.toNat_ofNat]
      exact decide_eq_false (by omega)
    have he : e.regs .X3 = e.regs .X1 := congrArg UInt64.toBitVec hcond
    have hu : (e.regs .X1).ult 4#64 = false := hb
    simpa [he, hu, Nat.add_assoc, b0_next] using hpc
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) runPrologue hwf hpc1 hm fun st1 hm1 hpc1 ↦ ?_
  have hf : Body m0 st1.data := Fr.ofPrologue hn frame_le hm1 hwf rfl (by native_decide) slots_fit (by native_decide) (by native_decide)
  have ht : TStateAt st1.data.dmem (tA m0) a s := by
    apply frame_keeps_t hpre hts (hm1.kept hwf) (hm1.sameOutside hwf)
    intro q hq
    have writes {S : SState} (_ : Match e S st1.data) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 3648) := hw
    obtain ⟨w, hw, b, _, hb, h1, h2⟩ := hq
    obtain ⟨hr, hle⟩ := writes hm1 (by native_decide) w hw
    rw [hr] at hb
    cases hb
    exact (Sym.inRange_iff (base_noWrap hsp)).mpr (by omega)
  have hr : BatchRegs m0 st1.data := ⟨UInt64.toBitVec_inj.mp (hm1.regs .X19 _ rfl),
    UInt64.toBitVec_inj.mp (hm1.regs .X20 _ rfl), UInt64.toBitVec_inj.mp (hm1.regs .X21 _ rfl),
    UInt64.toBitVec_inj.mp (hm1.regs .X22 _ rfl), UInt64.toBitVec_inj.mp (hm1.regs .X23 _ rfl),
    UInt64.toBitVec_inj.mp (hm1.regs .X24 _ rfl), UInt64.toBitVec_inj.mp (hm1.regs .X25 _ rfl)⟩
  have e0 : st1.data.regs.X0.toBitVec = loc m0 8 := hm1.regs .X0 (.ptr 0 8) rfl
  have e1 : st1.data.regs.X1.toBitVec = tA m0 := hm1.regs .X1 (.reg .X0) rfl
  have hpc' : st1.pc = Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel ∧
      retOf st1.data = Host.addrOf (k + b2Offset) := by
    simpa only [PcOk, Nat.add_assoc, b1_next] using hpc1
  have hN : 3648 + squeezeStack ≤ verifyKeccakStack := by native_decide
  have ho := local_out hpre hf (o := 8) (n := 24) (by native_decide) hN
  have hto := callT hpre hf hN
  have hsl : spongeBytes ≤ tstateBytes := by native_decide
  have htn := ht.footprint.1.2
  have hsn := base_noWrap (body_stack hs hf hN).2.1
  refine hf.leafIn hn hN (lo := 8) (n := 24) (by native_decide) keep_cs
    (fun p hp ↦ ⟨slots_fit p hp, .inr ((by decide : 8 + 24 ≤ 3568).trans (slots_lower p hp))⟩)
    (fun _ q ↦ body_outside hs ha q) (hsq s.sponge) hpc' ?_ (fun _ q ↦ ⟨?_, q.2.2.2⟩) ?_
  · unfold SqueezePre
    rw [e0, e1]
    exact ⟨body_stack hs hf hN, callRc hpre hf hN,
      ⟨fun i hi ↦ ht.footprint.1.1 i (Nat.lt_of_lt_of_le hi hsl), NativeRustcVm.NoWrap.mono htn hsl,
        NativeRustcVm.Apart.mono hto.1 le_rfl (by omega) le_rfl le_rfl,
        NativeRustcVm.Apart.mono hto.2.2 le_rfl (by omega) le_rfl le_rfl⟩,
      ht.sponge, ho.1, ho.2.1, NativeRustcVm.Apart.mono_right ho.2.2.1 le_rfl (by omega),
      ho.2.2.2.2.1, ho.2.2.2.2.2⟩
  · have hm := q.2.2.1
    rw [e0, e1] at hm
    refine NativeRustcVm.SameOutside.mono hm fun p hp ↦ ?_
    rcases hp with hp | hp | hp
    · exact .inr (.inl hp)
    · exact .inr (.inr ⟨⟨tA m0, tstateBytes⟩, by simp [outputs], NativeRustcVm.InRange.mono hp
        (NativeRustcVm.NoWrap.mono htn hsl) htn (Nat.le_refl _) (by dsimp only; omega)⟩)
    · exact .inl hp
  · intro m hf' ⟨hx, hsp, hsame, hsv⟩ hcs
    rw [e0] at hx hsame
    rw [e1] at hsp hsame
    have ht' : TStateAt m.dmem (tA m0) a { s with sponge := s.sponge.squeeze.2 } := by
      refine ht.with_sponge (R := fun q ↦ InRange (loc m0 8) 24 q ∨
        InRange (stackBelow st1.data squeezeStack) squeezeStack q) hsv.2.2 ?_ ?_ hsp
      · rintro q (hq | hq)
        · exact ⟨NativeRustcVm.Apart.not_inRange ho.2.2.1 ho.2.1 htn hq,
            NativeRustcVm.Apart.not_inRange ho.2.2.2.1 ho.2.1 ht.footprint.2.1.2 hq⟩
        · exact ⟨NativeRustcVm.Apart.not_inRange hto.1.symm hsn htn hq,
            NativeRustcVm.Apart.not_inRange hto.2.1.symm hsn ht.footprint.2.1.2 hq⟩
      · refine NativeRustcVm.SameOutside.mono hsame fun q hq ↦ ?_
        rcases hq with hq | hq | hq
        · exact .inr (.inl hq)
        · obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists hq
          exact .inl ⟨i, Nat.lt_of_lt_of_le hi hsl, hi, rfl⟩
        · exact .inr (.inr hq)
    exact cont m _ _ hf' (hr.kept hcs) rfl hx ht'

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak
