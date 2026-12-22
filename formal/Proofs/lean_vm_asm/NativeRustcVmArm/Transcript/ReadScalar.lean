module

public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWAbsorb.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateNextScalar.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalar.Names
public import NativeRustcVmArm.Transcript.Callee
public import NativeRustcVmArm.Transcript.ReadScalar.Exec
public import NativeVm.Equiv.Transcript
public meta import NativeRustcVmArm.Transcript.ReadScalar.Exec

/-!
# `TState::read_scalar` on AArch64

**`readScalar_spec`**: the `Option<EW>` at X0 becomes `readScalar`'s element and the `TState` at X1
its state, given the contracts of `next_scalar` and `absorb`. `b0` saves X30, X20 and X19 and calls
`next_scalar` with its output in the frame; `b1` tests its tag: `0`, `b4` stores it; `1`, `b2`
absorbs the element with the tag `1` (`dsObserve`) and `b3` copies it to the output.
-/

namespace NativeRustcVmArm.Transcript.ReadScalar

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateReadScalar
open NativeRustcVm.Transcript NativeVm.Model NativeRustcArm

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 96 := by native_decide

theorem run_none {s : TState} (h : nextScalar.run s = none) : readScalar.run s = none := by
  rw [NativeVm.Equiv.readScalar_run, h]; rfl

theorem run_some {s s1 : TState} {x : EW} (h : nextScalar.run s = some (x, s1)) :
    readScalar.run s = some (x, { s1 with sponge := s1.sponge.absorb x 1 }) := by
  rw [NativeVm.Equiv.readScalar_run, h]; rfl

variable [Host] {k : Nat}

/-- **`TState::read_scalar` meets its contract.** -/
theorem readScalar_spec (hp : Placed code k)
    (hns : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateNextScalar.entryLabel) (NextScalarPre a s) (NextScalarPost a s))
    (habs : ∀ sp x, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWAbsorb.entryLabel) (AbsorbPre sp x) (AbsorbPost sp x))
    (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s) := by
  rintro m0 ⟨hst, hrc, hts, htok, ⟨hom, hon, hoT, hoA, hoS, -⟩⟩
  set t := m0.regs.X1.toBitVec with htdef
  set o := m0.regs.X0.toBitVec with hodef
  set fb := frameBase m0 96 with hfb
  have hN : readScalarStack = 544 := rfl
  have hn : readScalarStack ≤ m0.regs.SP.toNat := hst.2.1
  have hfnw : fb.toNat + 96 ≤ 2 ^ 64 := frame_noWrap (m := m0) (F := 96) (by omega)
  obtain ⟨⟨hTm, hTn⟩, ⟨hAm, hAn⟩, -⟩ := hts.footprint
  have hTn' : t.toNat + 728 ≤ 2 ^ 64 := hTn
  have hon' : o.toNat + 32 ≤ 2 ^ 64 := hon
  have hTF : NativeRustcVm.Apart t 728 fb 96 := apart_frame htok.1 hn (by native_decide)
  have hAF : NativeRustcVm.Apart a.addr (a.size) fb 96 := apart_frame htok.2.1 hn (by native_decide)
  have hoF : NativeRustcVm.Apart o 32 fb 96 := apart_frame hoS hn (by native_decide)
  have hRF : ∀ q, NativeRustcVm.InRange fb 96 q →
      ¬ NativeRustcVm.InRange t tstateBytes q ∧ ¬ NativeRustcVm.InRange a.addr (a.size) q :=
    fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart hTF hTn hfnw h hq,
      fun h ↦ not_inRange_of_apart hAF hAn hfnw h hq⟩
  have hslot : ∀ p ∈ slots, ∀ i < 8, NativeRustcVm.InRange fb 96 (off fb (p.1 + i)) :=
    fun p hp i hi ↦ inRange_off_self (by have := slots_le p hp; omega) (by omega)
  -- The stack apart from the `TState` and the area.
  have hRS : ∀ q, NativeRustcVm.InRange (stackBelow m0 readScalarStack) readScalarStack q →
      ¬ NativeRustcVm.InRange t tstateBytes q ∧ ¬ NativeRustcVm.InRange a.addr (a.size) q := by
    have hsnw : NativeRustcVm.NoWrap (stackBelow m0 readScalarStack) readScalarStack := by
      show _ + readScalarStack ≤ _
      rw [toNat_stackBelow hn]; have := m0.regs.SP.toNat_lt; omega
    exact fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart htok.1 hTn hsnw h hq,
      fun h ↦ not_inRange_of_apart htok.2.1 hAn hsnw h hq⟩
  -- `b0`: the prologue, `bl next_scalar`.
  have hwf0 : (frameEnv m0 m0 96 []).WF :=
    Env.wf_of ⟨⟨frame_mapped (F := 96) hst (by native_decide), hfnw⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm0 : Match (frameEnv m0 m0 96 []) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), trivial⟩
      frameBase_add.symm trivial trivial trivial trivial
  unfold NativeRustcVmArm.Vm.TStateReadScalar.entryLabel
  rw [hp.label (j := NativeRustcVmArm.Vm.TStateReadScalar.entryOffset) NativeRustcVmArm.Vm.TStateReadScalar.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf0 hm0 fun st1 hm1 hpc1 => ?_
  obtain ⟨hpro, hws1, hx0, hx1, hx19, hx20⟩ := after_eq run_b0 ▸ ok_b0
  have hf1 : Frame m0 96 slots st1.data := Frame.of_prologue hwf0 hm1 hpro slots_le
  have hs1 : SameOutside m0.dmem st1.data.dmem (NativeRustcVm.InRange fb 96) :=
    sameOutside_region hwf0 hm1 rfl hws1
  have hX0 : st1.data.regs.X0.toBitVec = off fb 8 := by
    show (st1.data.regs.getXReg .X0).toBitVec = _
    rw [hm1.regs .X0 _ hx0]; rfl
  have hX1 : st1.data.regs.X1.toBitVec = t := by
    show (st1.data.regs.getXReg .X1).toBitVec = _
    rw [hm1.regs .X1 _ hx1]; rfl
  have hX19 : st1.data.regs.X19 = m0.regs.X0 := UInt64.toBitVec_inj.mp (hm1.regs .X19 _ hx19)
  have hX20 : st1.data.regs.X20 = m0.regs.X1 := UInt64.toBitVec_inj.mp (hm1.regs .X20 _ hx20)
  have hts1 : TStateAt st1.data.dmem t a s := hts.frame hf1.kept hRF hs1
  -- `next_scalar`, its output at `fb + 8`.
  have hpre1 : NextScalarPre a s st1.data := by
    unfold NextScalarPre
    rw [hX1, hX0]
    exact ⟨stackOk_callee hst hf1.kept hf1.sp (by native_decide) (by native_decide) (by native_decide), hts1,
      TStateOk.callee htok hf1.sp hn (by native_decide) (by native_decide),
      OutOk.frame hst (by native_decide) (by native_decide) hf1.sp hf1.kept (by native_decide) htok hrc⟩
  refine call_then hpc1 (hns a s) hpre1 fun st2 hpc2 ⟨hout2, hnext2, hs2, hsv2⟩ => ?_
  rw [hX0] at hout2
  rw [hX0, hX1] at hs2
  rw [hX1] at hnext2
  have hcal2 : ∀ q, NativeRustcVm.InRange (stackBelow st1.data nextScalarStack) nextScalarStack q →
      NativeRustcVm.InRange (stackBelow m0 readScalarStack) readScalarStack q ∧
        ¬ NativeRustcVm.InRange fb 96 q :=
    fun q hq ↦ inRange_callee hf1.sp hn (by native_decide) (by native_decide) hq
  have hf2 : Frame m0 96 slots st2.data := by
    refine Frame.call_slots hf1 hsv2 hs2 fun p hp i hi h ↦ ?_
    rcases h with h | h | h
    · exact not_slot_out hfnw (by native_decide) slots_le (by native_decide) p hp i hi h
    · exact not_inRange_of_apart hTF hTn hfnw h (hslot p hp i hi)
    · exact (hcal2 _ h).2 (hslot p hp i hi)
  have hso2 : SameOutside m0.dmem st2.data.dmem (fun q ↦ NativeRustcVm.InRange t 728 q ∨
      NativeRustcVm.InRange (stackBelow m0 readScalarStack) readScalarStack q) := fun q hq ↦ by
    simp only [not_or] at hq
    have hqf : ¬ NativeRustcVm.InRange fb 96 q :=
      fun h ↦ hq.2 (inRange_frame_stack hn (by native_decide) h)
    rw [hs2 q (by
      rintro (h | h | h)
      · exact hqf (inRange_of_off hfnw (by native_decide) h)
      · exact hq.1 h
      · exact hq.2 (hcal2 q h).1)]
    exact hs1 q hqf
  have hX19₂ : st2.data.regs.X19 = m0.regs.X0 := (hsv2.1 .X19 rfl).trans hX19
  have hX20₂ : st2.data.regs.X20 = m0.regs.X1 := (hsv2.1 .X20 rfl).trans hX20
  -- `b1`: the tag.
  have hwf2 : (frameEnv m0 st2.data 96 []).WF :=
    Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 96) hst (by native_decide)) hf2.kept, hfnw⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm2 : Match (frameEnv m0 st2.data 96 []) tagS st2.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), trivial⟩
      (by rw [hf2.sp]; exact (eval_ptr rfl).symm) trivial trivial trivial trivial
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf2
    (hpc2.trans (by change Host.addrOf (k + NativeRustcVmArm.Vm.TStateReadScalar.b0Offset + NativeRustcVmArm.Vm.TStateReadScalar.b0.length) = Host.addrOf (k + NativeRustcVmArm.Vm.TStateReadScalar.b1Offset); rw [Nat.add_assoc, NativeRustcVmArm.Vm.TStateReadScalar.b0_next])) hm2 fun st3 hm3 hpc3 => ?_
  obtain ⟨hmid3, hmem3, hx19₃, hx20₃⟩ := after_eq run_b1 ▸ ok_b1
  have hf3 : Frame m0 96 slots st3.data := Frame.of_block hf2 hwf2 hm3 hmid3 slots_le
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 hmem3
  have hX19₃ : st3.data.regs.X19 = m0.regs.X0 :=
    (Match.reg_eq (r := .X19) hm2 hm3 rfl hx19₃).trans hX19₂
  have hX20₃ : st3.data.regs.X20 = m0.regs.X1 :=
    (Match.reg_eq (r := .X20) hm2 hm3 rfl hx20₃).trans hX20₂
  simp only [PcOk] at hpc3
  sym_simp at hpc3
  cases hns2 : nextScalar.run s with
  | none =>
    -- `None`: the tag `0` stored.
    rw [hns2] at hout2
    have h0 : NativeRustcVm.WordAt st2.data.dmem (off fb 8) 0 := hout2
    have ht0 : (frameEnv m0 st2.data 96 []).load 0 8 8 = (0 : UInt64).toBitVec :=
      load_ofMachine (o := 8) rfl h0
    rw [ht0] at hpc3
    simp (config := { decide := true }) only [↓reduceIte] at hpc3
    have hwf3 : (frameEnv m0 st3.data 96 [(o, 32)]).WF :=
      Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 96) hst (by native_decide)) hf3.kept, hfnw⟩,
        ⟨Mapped.keeps hom hf3.kept, hon⟩, trivial⟩ (List.pairwise_pair.mpr (Apart.symm' hoF))
    have hm3' : Match (frameEnv m0 st3.data 96 [(o, 32)]) noneS st3.data :=
      match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, trivial⟩
        (by rw [hf3.sp]; exact (eval_ptr rfl).symm)
        ⟨known_ptr rfl (by show st3.data.regs.X19.toBitVec = _; rw [hX19₃]), trivial⟩ trivial
        trivial trivial
    refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf3
      (hpc3.trans (hp.label (j := NativeRustcVmArm.Vm.TStateReadScalar.b4Offset) NativeRustcVmArm.Vm.TStateReadScalar.label_2_at)) hm3' fun st4 hm4 hpc4 => ?_
    obtain ⟨hepi, hw0, hws4⟩ := after_eq run_b4 ▸ ok_b4
    obtain ⟨hsv4, hsl4⟩ := Frame.epilogue hf3 hwf3 hm4 hepi
    have hx30 : st4.data.regs.X30 = m0.regs.X30 := hsl4 (64, .X30) (List.mem_cons_self ..)
    have ht := wordAt_write hm4 (r := 1) (o := 0) (b := o) (sz := 32) rfl (by native_decide) hw0
    rw [off_zero, show UInt64.ofBitVec ((Sym.lit 0).eval (frameEnv m0 st3.data 96 [(o, 32)])) = 0
      from rfl] at ht
    have hs4 := sameOutside_region hwf3 hm4 (r := 1) rfl hws4
    refine .done _ ⟨by simp only [PcOk] at hpc4; rw [hpc4]; simp only [retOf, hx30], ?_, ?_, ?_,
      hsv4⟩
    · rw [run_none hns2]; exact ht
    · rw [run_none hns2]; intro x s' h; cases h
    · intro q hq
      simp only [not_or] at hq
      rw [hs4 q hq.1]
      show st3.data.dmem.get? q = _
      rw [hd3]
      exact hso2 q (by simp only [not_or]; exact hq.2)
  | some p =>
  obtain ⟨x, s1⟩ := p
  rw [hns2] at hout2
  obtain ⟨ht1, hel⟩ := (hout2 : OptEWAt st2.data.dmem (off fb 8) (some x))
  have ⟨hl0, hl1, hl2⟩ := ewAt_iff.mp hel
  simp only [off_off] at hl0 hl1 hl2
  have hts2 : TStateAt st2.data.dmem t a s1 := hnext2 x s1 hns2
  have ht1' : (frameEnv m0 st2.data 96 []).load 0 8 8 = (1 : UInt64).toBitVec :=
    load_ofMachine (o := 8) rfl ht1
  rw [ht1'] at hpc3
  simp (config := { decide := true }) only [↓reduceIte] at hpc3
  -- `b2`: `bl absorb`.
  have hwf3 : (frameEnv m0 st3.data 96 []).WF :=
    Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 96) hst (by native_decide)) hf3.kept, hfnw⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm3' : Match (frameEnv m0 st3.data 96 []) callS st3.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), trivial⟩
      (by rw [hf3.sp]; exact (eval_ptr rfl).symm) trivial trivial trivial trivial
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf3
    (hpc3.trans (by rw [Nat.add_assoc, NativeRustcVmArm.Vm.TStateReadScalar.b1_next])) hm3' fun st4 hm4 hpc4 => ?_
  obtain ⟨hmid4, hws4, hx0₄, hx1₄, hx2₄, hx19₄, hx20₄, hw0₄, hw1₄, hw2₄⟩ :=
    after_eq run_b2 ▸ ok_b2
  have hf4 : Frame m0 96 slots st4.data := Frame.of_block hf3 hwf3 hm4 hmid4 slots_le
  have hs4 : SameOutside st3.data.dmem st4.data.dmem (NativeRustcVm.InRange fb 96) :=
    sameOutside_region hwf3 hm4 (r := 0) rfl hws4
  have hc0 : (frameEnv m0 st3.data 96 []).load 0 16 8 = x.c0.toBitVec :=
    load_ofMachine (o := 16) rfl (hd3 ▸ hl0)
  have hc1 : (frameEnv m0 st3.data 96 []).load 0 24 8 = x.c1.toBitVec :=
    load_ofMachine (o := 24) rfl (hd3 ▸ hl1)
  have hc2 : (frameEnv m0 st3.data 96 []).load 0 32 8 = x.c2.toBitVec :=
    load_ofMachine (o := 32) rfl (hd3 ▸ hl2)
  have hX0₄ : st4.data.regs.X0.toBitVec = t := by
    show (st4.data.regs.getXReg .X0).toBitVec = _
    rw [hm4.regs .X0 _ hx0₄]
    show st3.data.regs.X20.toBitVec = _
    rw [hX20₃]
  have hX1₄ : st4.data.regs.X1.toBitVec = off fb 40 := hm4.regs .X1 _ hx1₄
  have hX2₄ : st4.data.regs.X2 = 1 := UInt64.toBitVec_inj.mp (hm4.regs .X2 _ hx2₄)
  have hX19₄ : st4.data.regs.X19 = m0.regs.X0 :=
    (Match.reg_eq (r := .X19) hm3' hm4 rfl hx19₄).trans hX19₃
  have hX20₄ : st4.data.regs.X20 = 1 := UInt64.toBitVec_inj.mp (hm4.regs .X20 _ hx20₄)
  have hew4 : NativeRustcVm.EWAt st4.data.dmem (off fb 40) x := by
    refine ewAt_iff.mpr ⟨?_, ?_, ?_⟩
    · have h := wordAt_write hm4 (r := 0) (o := 40) rfl (by native_decide) hw0₄
      change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec ((frameEnv m0 st3.data 96 []).load 0 16 8)) at h
      rwa [hc0] at h
    · have h := wordAt_write hm4 (r := 0) (o := 48) rfl (by native_decide) hw1₄
      change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec ((frameEnv m0 st3.data 96 []).load 0 24 8)) at h
      rw [hc1] at h
      rwa [off_off]
    · have h := wordAt_write hm4 (r := 0) (o := 56) rfl (by native_decide) hw2₄
      change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec ((frameEnv m0 st3.data 96 []).load 0 32 8)) at h
      rw [hc2] at h
      rwa [off_off]
  -- `absorb`.
  have h4sp : st4.data.regs.SP.toNat = m0.regs.SP.toNat - 96 := by
    rw [← UInt64.toNat_toBitVec, hf4.sp, frameBase_toNat hn (by native_decide)]
  have hrcOut : ∀ q, (NativeRustcVm.InRange t 728 q ∨
      NativeRustcVm.InRange (stackBelow m0 readScalarStack) readScalarStack q) →
      ¬ NativeRustcVm.InRange rcAddr 192 q := by
    have hsnw : NativeRustcVm.NoWrap (stackBelow m0 readScalarStack) readScalarStack := by
      show _ + readScalarStack ≤ _
      rw [toNat_stackBelow hn]; have := m0.regs.SP.toNat_lt; omega
    rintro q (hq | hq) h
    · exact not_inRange_of_apart (Apart.symm' htok.2.2) hrc.2.1 hTn h hq
    · exact not_inRange_of_apart hrc.2.2 hrc.2.1 hsnw h hq
  have hso4 : SameOutside m0.dmem st4.data.dmem (fun q ↦ NativeRustcVm.InRange t 728 q ∨
      NativeRustcVm.InRange (stackBelow m0 readScalarStack) readScalarStack q) := by
    intro q hq
    have hqf : ¬ NativeRustcVm.InRange fb 96 q :=
      fun h ↦ hq (Or.inr (inRange_frame_stack hn (by native_decide) h))
    rw [hs4 q hqf, hd3]; exact hso2 q hq
  have hts4 : TStateAt st4.data.dmem t a s1 :=
    hts2.frame (hd3 ▸ hm4.kept hwf3) (fun q h ↦ hRF q h) (fun q h ↦ by rw [hs4 q h, hd3])
  have hxok : OutOk st4.data t a (off fb 40) 24 absorbStack :=
    OutOk.frame hst (by native_decide) (by native_decide) hf4.sp hf4.kept (by native_decide) htok hrc
  have hpre4 : AbsorbPre s1.sponge x st4.data := by
    unfold AbsorbPre
    rw [hX0₄, hX1₄]
    have h1 : t.toNat + 728 ≤ (stackBelow m0 readScalarStack).toNat ∨
        (stackBelow m0 readScalarStack).toNat + readScalarStack ≤ t.toNat := htok.1
    have h2 : t.toNat + 728 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ t.toNat := htok.2.2
    refine ⟨stackOk_callee hst hf4.kept hf4.sp (by native_decide) (by native_decide) (by native_decide),
      RcAt.callee hrc (rc_keep hso4 hrcOut) hn (by native_decide) h4sp (by native_decide),
      ⟨fun i hi ↦ hts4.footprint.1.1 i (by simp only [spongeBytes] at hi; show i < 728; omega), ?_,
        apart_callee (n := readScalarStack) (F := 96) ?_ hf4.sp hn (by native_decide) (by native_decide), ?_⟩,
      hts4.sponge, hew4, hxok.2.1, ?_, hxok.2.2.2.2.1⟩
    · show t.toNat + 368 ≤ 2 ^ 64; omega
    · show t.toNat + 368 ≤ _ ∨ _ ≤ t.toNat; omega
    · show t.toNat + 368 ≤ _ ∨ _ ≤ t.toNat; omega
    · exact Apart.sub hxok.2.2.1 (le_refl _) (by simp only [spongeBytes, tstateBytes]; omega)
  refine call_then hpc4 (habs s1.sponge x) hpre4 fun st5 hpc5 ⟨hsp5, hs5, hsv5⟩ => ?_
  rw [hX0₄, hX2₄] at hsp5
  rw [hX0₄] at hs5
  have hcal5 : ∀ q, NativeRustcVm.InRange (stackBelow st4.data absorbStack) absorbStack q →
      NativeRustcVm.InRange (stackBelow m0 readScalarStack) readScalarStack q ∧
        ¬ NativeRustcVm.InRange fb 96 q :=
    fun q hq ↦ inRange_callee hf4.sp hn (by native_decide) (by native_decide) hq
  have hf5 : Frame m0 96 slots st5.data := by
    refine Frame.call hf4 hsv5 hs5 (fun q hq ↦ ?_) hfnw slots_le
    rcases hq with hq | hq
    · exact not_inRange_of_apart hTF hTn hfnw
        (inRange_sub hTn (le_refl _) (by simp only [spongeBytes]; omega) hq)
    · exact (hcal5 q hq).2
  have hts5 : TStateAt st5.data.dmem t a { s1 with sponge := s1.sponge.absorb x 1 } := by
    refine hts4.with_sponge hsv5.2.2 (fun q hq ↦ hRS q (hcal5 q hq).1) (fun q hq ↦ hs5 q ?_) hsp5
    rintro (h | h)
    · obtain ⟨j, hj, hw, hq'⟩ := touch_of_inRange (o := 0) (n := 368)
        (hTn' : NativeRustcVm.NoWrap t 728) (by native_decide) (by rwa [off_zero])
      exact hq (Or.inl ⟨j, hj, hw.2, hq'⟩)
    · exact hq (Or.inr h)
  have hso5 : SameOutside m0.dmem st5.data.dmem (fun q ↦ NativeRustcVm.InRange t 728 q ∨
      NativeRustcVm.InRange (stackBelow m0 readScalarStack) readScalarStack q) := fun q hq ↦ by
    simp only [not_or] at hq
    rw [hs5 q (by
      rintro (h | h)
      · exact hq.1 (inRange_sub hTn (le_refl _) (by simp only [spongeBytes]; omega) h)
      · exact hq.2 (hcal5 q h).1)]
    exact hso4 q (by simp only [not_or]; exact hq)
  have hew5 : NativeRustcVm.EWAt st5.data.dmem (off fb 40) x := by
    refine ewAt_frame hew4 hxok.2.1 hs5 ?_
    intro q hq hxq
    have hqf := inRange_of_off hfnw (by decide : 40 + 24 ≤ 96) hxq
    rcases hq with h | h
    · exact not_inRange_of_apart hTF hTn hfnw
        (inRange_sub hTn (le_refl _) (by simp only [spongeBytes]; omega) h) hqf
    · exact (hcal5 q h).2 hqf
  have hX19₅ : st5.data.regs.X19 = m0.regs.X0 := (hsv5.1 .X19 rfl).trans hX19₄
  have hwf5 : (frameEnv m0 st5.data 96 [(o, 32)]).WF :=
    Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 96) hst (by native_decide)) hf5.kept, hfnw⟩,
      ⟨Mapped.keeps hom hf5.kept, hon⟩, trivial⟩ (List.pairwise_pair.mpr (Apart.symm' hoF))
  have hm5 : Match (frameEnv m0 st5.data 96 [(o, 32)]) storeS st5.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, trivial⟩
      (by rw [hf5.sp]; exact (eval_ptr rfl).symm)
      ⟨known_ptr rfl (by show st5.data.regs.X19.toBitVec = _; rw [hX19₅]), trivial⟩ trivial
      trivial trivial
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf5
    (hpc5.trans (by rw [Nat.add_assoc, NativeRustcVmArm.Vm.TStateReadScalar.b2_next])) hm5 fun st6 hm6 hpc6 => ?_
  obtain ⟨hepi, hw0, hw1, hw2, hw3, hws6⟩ := after_eq run_b3 ▸ ok_b3
  obtain ⟨hsv6, hsl6⟩ := Frame.epilogue hf5 hwf5 hm6 hepi
  have hx30 : st6.data.regs.X30 = m0.regs.X30 := hsl6 (64, .X30) (List.mem_cons_self ..)
  have hs6 := sameOutside_region hwf5 hm6 (r := 1) rfl hws6
  have h20 : st5.data.regs.X20 = 1 := (hsv5.1 .X20 rfl).trans hX20₄
  obtain ⟨hl0, hl1, hl2⟩ := ewAt_iff.mp hew5
  rw [off_off] at hl1 hl2
  have ht := wordAt_write hm6 (r := 1) (o := 0) (b := o) (sz := 32) rfl (by native_decide) hw0
  rw [off_zero, show UInt64.ofBitVec ((Sym.reg .X20).eval (frameEnv m0 st5.data 96 [(o, 32)])) = 1
    from by show UInt64.ofBitVec st5.data.regs.X20.toBitVec = 1; rw [h20]]
    at ht
  have hw0' := wordAt_write hm6 (r := 1) (o := 8) (b := o) (sz := 32) rfl (by native_decide) hw1
  rw [show UInt64.ofBitVec ((Sym.load 0 40 8).eval (frameEnv m0 st5.data 96 [(o, 32)])) = x.c0
    from congrArg UInt64.ofBitVec (load_ofMachine (o := 40) rfl hl0)]
    at hw0'
  have hw1' := wordAt_write hm6 (r := 1) (o := 16) (b := o) (sz := 32) rfl (by native_decide) hw2
  rw [show UInt64.ofBitVec ((Sym.load 0 48 8).eval (frameEnv m0 st5.data 96 [(o, 32)])) = x.c1
    from congrArg UInt64.ofBitVec (load_ofMachine (o := 48) rfl hl1)]
    at hw1'
  have hw2' := wordAt_write hm6 (r := 1) (o := 24) (b := o) (sz := 32) rfl (by native_decide) hw3
  rw [show UInt64.ofBitVec ((Sym.load 0 56 8).eval (frameEnv m0 st5.data 96 [(o, 32)])) = x.c2
    from congrArg UInt64.ofBitVec (load_ofMachine (o := 56) rfl hl2)] at hw2'
  refine .done _ ⟨by simp only [PcOk] at hpc6; rw [hpc6]; simp only [retOf, hx30], ?_, ?_, ?_,
    hsv6⟩
  · rw [run_some hns2]
    exact ⟨ht, ewAt_iff.mpr ⟨hw0', by rwa [off_off], by rwa [off_off]⟩⟩
  · rw [run_some hns2]
    intro x' s' h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact hts5.frame (hm6.kept hwf5) (fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart hoT hon hTn hq h,
      fun h ↦ not_inRange_of_apart hoA hon hAn hq h⟩) hs6
  · intro q hq
    simp only [not_or] at hq
    rw [hs6 q hq.1]
    exact hso5 q (by simp only [not_or]; exact hq.2)

end

end NativeRustcVmArm.Transcript.ReadScalar
