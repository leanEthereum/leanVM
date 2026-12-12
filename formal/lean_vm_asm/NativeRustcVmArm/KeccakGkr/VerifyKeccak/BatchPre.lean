module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.FrameV6
public meta import NativeRustcVmArm.Code.Vm.VerifyKeccak
public meta import NativeRustcVmArm.KeccakGkr.VerifyKeccak.Exec
public import NativeRustcVmArm.Code.Vm.TStateSampleChallenges.Names
public import NativeRustcVm.Transcript.Loop

/-! The entry guard and the seven word-index challenges of `verify_keccak`. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVm (Region EWsAt InAny)
open NativeRustcVm.Transcript NativeVm.Model

@[expose] public section

structure BatchRegs (m0 m : MachineData) : Prop where
  x19 : m.regs.X19 = m0.regs.X6
  x20 : m.regs.X20 = m0.regs.X3
  x21 : m.regs.X21 = m0.regs.X2
  x22 : m.regs.X22 = m0.regs.X0
  x23 : m.regs.X23 = m0.regs.X7
  x24 : m.regs.X24 = m0.regs.X4
  x25 : m.regs.X25 = m0.regs.X5

end

public section
sym_block runGuard := exec b0 entryS

sym_block runPrologue := exec b1 (match exec b0 entryS with
  | some (st, _) => st
  | none => entryS)


variable {m0 m : MachineData} {a : Region} {s : TState} {inst values : Array EW}

theorem BatchRegs.kept (h : BatchRegs m0 m) {st : MachineData}
    (hr : ∀ r, calleeSaved r = true → st.regs.getXReg r = m.regs.getXReg r) : BatchRegs m0 st :=
  ⟨(hr .X19 rfl).trans h.x19, (hr .X20 rfl).trans h.x20, (hr .X21 rfl).trans h.x21,
    (hr .X22 rfl).trans h.x22, (hr .X23 rfl).trans h.x23, (hr .X24 rfl).trans h.x24,
    (hr .X25 rfl).trans h.x25⟩

private theorem loc_le (hs : StackOk m0 verifyKeccakStack) {o n : Nat} (h : o + n ≤ 2576) :
    (base m0 2576).toNat ≤ (loc m0 o).toNat ∧
      (loc m0 o).toNat + n ≤ (base m0 2576).toNat + 2576 := by
  have hn := base_noWrap (m0 := m0) (F := 2576) (by have := hs.2.1; rw [stack_eq] at this; omega)
  change (base m0 2576).toNat + 2576 ≤ 2 ^ 64 at hn
  have hsp := m0.regs.SP.toNat_lt
  have hb := base_toNat (m0 := m0) (F := 2576) (by have := hs.2.1; rw [stack_eq] at this; omega)
  have he : (loc m0 o).toNat = (base m0 2576).toNat + o :=
    NativeRustcVm.toNat_add_ofNat (by rw [hb]; omega)
  rw [he]
  omega

variable [Host] {k : Nat}

theorem sampleOut (hs : StackOk m0 verifyKeccakStack)
    (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0)) (hb : Body m0 m) :
    OutOk m (tA m0) a (loc m0 40) 112 sampleChallengesStack := by
  have hle := loc_le hs (o := 40) (n := 112) (by decide)
  have hfn : 2576 ≤ verifyKeccakStack := by decide
  have hn := hs.2.1
  have hsp : 2576 ≤ m0.regs.SP.toNat := Nat.le_trans hfn hn
  have hf := base_noWrap (m0 := m0) (F := 2576) hsp
  have frame := frame_mapped hs hfn
  have iT : (⟨tA m0, tstateBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have iA : a ∈ inputs a inst values m0 := by simp [inputs]
  have iR : rcRegion ∈ inputs a inst values m0 := by simp [inputs]
  have get {p : BitVec 64} {n : Nat} (h : Apart p n (base m0 2576) 2576) :
      Apart (loc m0 40) 112 p n := NativeRustcVm.Apart.mono h.symm hle.1 hle.2 le_rfl le_rfl
  refine ⟨?_, ?_, get (apart_frame hn hfn (KeccakGkr.Areas.apart_stack ha iT)),
    get (apart_frame hn hfn (KeccakGkr.Areas.stack_rs ha iA).symm), ?_,
    get (apart_frame hn hfn (KeccakGkr.Areas.stack_rs ha iR).symm)⟩
  · exact (NativeRustcVm.Mapped.sub (fun i hi ↦ hb.kept _ (frame i hi)) (by decide : 40 + 112 ≤ 2576))
  · change (loc m0 40).toNat + 112 ≤ 2 ^ 64
    exact le_trans hle.2 hf
  · have hsmall : 2576 + sampleChallengesStack ≤ m0.regs.SP.toNat := by
      exact Nat.le_trans (by decide : 2576 + sampleChallengesStack ≤ verifyKeccakStack) hn
    unfold Apart
    rw [stackBelow_eq hb.sp hsmall, base_toNat hsmall]
    rw [base_toNat hsp] at hle
    exact .inr (by omega)

theorem sampleRc (hs : StackOk m0 verifyKeccakStack)
    (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0))
    (hrc : RcAt m0 verifyKeccakStack) (hb : Body m0 m) : RcAt m sampleChallengesStack := by
  have hr : rcRegion ∈ inputs a inst values m0 := by simp [inputs]
  have he := body_read hs ha hb hr
  refine ⟨NativeRustcVm.Tables.WordsAt.of_same hrc.1 he (by change _ ≤ 192; decide), hrc.2.1,
    hb.apart hs.2.1 hrc.2.2 (by decide)⟩

theorem sampleT (hs : StackOk m0 verifyKeccakStack)
    (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0))
    (hb : Body m0 m) : TStateOk m (tA m0) a sampleChallengesStack := by
  have it : (⟨tA m0, tstateBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have ia : a ∈ inputs a inst values m0 := by simp [inputs]
  have ir : rcRegion ∈ inputs a inst values m0 := by simp [inputs]
  exact ⟨hb.apart hs.2.1 (KeccakGkr.Areas.apart_stack ha it) (by decide),
    hb.apart hs.2.1 (KeccakGkr.Areas.stack_rs ha ia).symm (by decide), KeccakGkr.Areas.apart_rs ha it ir⟩

/-- The prologue's call samples the word point after the in-bounds entry guard. -/
theorem sampleWords (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0)
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s)) {R : MachineState → Prop}
    (cont : ∀ m xs sj, Body m0 m → BatchRegs m0 m →
      (sampleChallenges 7).run s = some (xs, sj) → xs.size = 7 →
      EWsAt m.dmem (loc m0 40) xs.toList → TStateAt m.dmem (tA m0) a sj →
      Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have ha := mainAreas hpre
  obtain ⟨hs, hrc, _, _, _, _, hts, h3, h1, hmin, hmax, _, _, _, _, _⟩ := hpre
  have hF : 2576 ≤ verifyKeccakStack := by decide
  have hn := hs.2.1
  have hsp := Nat.le_trans hF hn
  have hcond : m0.regs.X3 = m0.regs.X1 := UInt64.toNat_inj.mp (h3.symm.trans h1)
  let e := Env.ofMachine m0 [(base m0 2576, 2576)]
  have hwf : e.WF := NativeRustcVmArm.Arrays.wf_one (frame_mapped hs hF) (base_noWrap hsp)
  have hm0 : Match e entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hs hF (by decide), trivial⟩
      (by simp [Sym.eval, base_add_eq]) trivial trivial trivial trivial
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) runGuard hwf hm0 fun st hm hpc ↦ ?_
  have hpc1 : st.pc = Host.addrOf (k + b1Offset) := by
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply] at hpc
    have hb : (m0.regs.X1.toBitVec).ult (BitVec.ofNat 64 4) = false := by
      rw [BitVec.ult, UInt64.toNat_toBitVec, BitVec.toNat_ofNat]
      exact decide_eq_false (by omega)
    have he : e.regs .X3 = e.regs .X1 := congrArg UInt64.toBitVec hcond
    have hu : (e.regs .X1).ult 4#64 = false := hb
    simpa [he, hu, Nat.add_assoc, b0_next] using hpc
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) runPrologue hwf hpc1 hm fun st1 hm1 hpc1 ↦ ?_
  have hf : Body m0 st1.data := Fr.ofPrologue hn hF hm1 hwf rfl (by decide) slots_fit (by decide) (by simp)
  have hregs : BatchRegs m0 st1.data := ⟨UInt64.toBitVec_inj.mp (hm1.regs .X19 _ rfl),
    UInt64.toBitVec_inj.mp (hm1.regs .X20 _ rfl), UInt64.toBitVec_inj.mp (hm1.regs .X21 _ rfl),
    UInt64.toBitVec_inj.mp (hm1.regs .X22 _ rfl), UInt64.toBitVec_inj.mp (hm1.regs .X23 _ rfl),
    UInt64.toBitVec_inj.mp (hm1.regs .X24 _ rfl), UInt64.toBitVec_inj.mp (hm1.regs .X25 _ rfl)⟩
  have h0 : st1.data.regs.X0 = m0.regs.X0 := UInt64.toBitVec_inj.mp (hm1.regs .X0 _ rfl)
  have ho : st1.data.regs.X1.toBitVec = loc m0 40 := hm1.regs .X1 _ rfl
  have h2 : st1.data.regs.X2 = 7 := UInt64.toBitVec_inj.mp (hm1.regs .X2 _ rfl)
  simp only [PcOk, Nat.add_assoc, b1_next] at hpc1
  refine hf.leafIn hn (by decide) (by decide) (by simp) (by decide)
    (lo := 40) (n := 112) (N' := sampleChallengesStack)
    (fun _ h ↦ body_outside hs ha h) (hsc a s) hpc1 ?_ ?_ ?_
  · unfold SampleChallengesPre
    rw [h0, ho, h2]
    have ht : TStateAt st1.data.dmem (tA m0) a s := by
      refine hts.frame (hm1.kept hwf) ?_ (hm1.sameOutside hwf)
      intro q ⟨w, hw, b, n, hb, hq1, hq2⟩
      have hwr : w.r = 0 ∧ w.off + w.n ≤ 2576 := by
        have hcheck {S} {x} (he : exec b1 (match exec b0 entryS with
            | some (st, _) => st
            | none => entryS) = some (S, x)) : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 2576 := by
          rw [runPrologue] at he
          cases he
          decide
        exact hcheck runPrologue w hw
      rw [hwr.1] at hb
      change some (base m0 2576, 2576) = some (b, n) at hb
      cases hb
      have hq : InRange (base m0 2576) 2576 q :=
        (Sym.inRange_iff (base_noWrap hsp)).mpr ⟨by omega, by have := hwr.2; omega⟩
      have htR : (⟨tA m0, tstateBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
      have haR : a ∈ inputs a inst values m0 := by simp [inputs]
      exact ⟨fun h ↦ NativeRustcVm.Apart.not_inRange
          (apart_frame hn hF (KeccakGkr.Areas.apart_stack ha htR))
          (KeccakGkr.Areas.ok ha (.inl htR)).2 (base_noWrap hsp) h hq,
        fun h ↦ NativeRustcVm.Apart.not_inRange
          (apart_frame hn hF (KeccakGkr.Areas.stack_rs ha haR).symm)
          (KeccakGkr.Areas.ok ha (.inr haR)).2 (base_noWrap hsp) h hq⟩
    exact ⟨body_stack hs hf (by decide), sampleRc hs ha hrc hf, ht, sampleT hs ha hf, sampleOut hs ha hf⟩
  · intro st' ⟨_, hw, hsv⟩
    rw [h0, ho, h2] at hw
    exact ⟨NativeRustcVm.SameOutside.mono hw fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inr (.inl hq)
      · exact .inr (.inr ⟨⟨tA m0, tstateBytes⟩, by simp [outputs], hq⟩)
      · exact .inl hq, hsv⟩
  · intro st2 hf2 ⟨⟨xs, sj, hr, hxs, hts⟩, _, _⟩ hsaved
    rw [h0] at hts
    rw [ho] at hxs
    rw [h2] at hr
    exact cont st2 xs sj hf2 (hregs.kept hsaved) hr (pushes_size hr) hxs hts

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak
