module

public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWAbsorbNonce.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateGrind.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateNextScalar.Names
public import NativeRustcVmArm.Transcript.Callee
public import NativeRustcVmArm.Transcript.Grind.Exec
public import NativeVm.Equiv.Transcript
public meta import NativeRustcVmArm.Transcript.Grind.Exec

/-!
# `TState::grind` on AArch64

The sole emitted specialization reads a cubic nonce, absorbs it, and checks the low
17 bits of the returned lane. The successful state includes the next ground challenge.
-/

namespace NativeRustcVmArm.Transcript.Grind

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateGrind
open NativeRustcVm.Transcript NativeVm.Model NativeRustcArm

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 80 := by native_decide

private theorem okSym_eval [Labels] {env : Env} {pow : UInt64}
    (hx : env.regs .X0 = pow.toBitVec) :
    okSym.eval env = (okWord (powOkW 17 pow)).toBitVec := by
  simp only [okSym, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hx]
  have heq : (pow.toBitVec &&& 131071#64 == 0#64) = powOkW 17 pow := by
    change (pow.toBitVec &&& 131071#64 == 0#64) = ((pow &&& 131071) == 0)
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toBitVec_inj]
    rfl
  rw [heq]
  cases powOkW 17 pow <;> rfl

variable [Host] {k : Nat}

/-- **`TState::grind` meets its contract.** -/
theorem grind_spec (hp : Placed code k)
    (hns : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateNextScalar.entryLabel) (NextScalarPre a s) (NextScalarPost a s))
    (han : ∀ sp nonce, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWAbsorbNonce.entryLabel) (AbsorbNoncePre sp nonce) (AbsorbNoncePost sp nonce))
    (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmArm.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s) := by
  rintro m0 ⟨hst, hrc, hts, htok⟩
  set t := m0.regs.X0.toBitVec with htdef
  set fb := frameBase m0 80 with hfb
  have hG : grindStack = 544 := rfl
  have hn : grindStack ≤ m0.regs.SP.toNat := hst.2.1
  have hfnw : fb.toNat + 80 ≤ 2 ^ 64 := frame_noWrap (m := m0) (F := 80) (by omega)
  obtain ⟨⟨hTm, hTn⟩, ⟨hAm, hAn⟩, -⟩ := hts.footprint
  have hTn' : t.toNat + 728 ≤ 2 ^ 64 := hTn
  have hTF : NativeRustcVm.Apart t 728 fb 80 := apart_frame htok.1 hn (by native_decide)
  have hAF : NativeRustcVm.Apart a.addr (a.size) fb 80 := apart_frame htok.2.1 hn (by native_decide)
  have hRF : ∀ q, NativeRustcVm.InRange fb 80 q →
      ¬ NativeRustcVm.InRange t tstateBytes q ∧ ¬ NativeRustcVm.InRange a.addr (a.size) q :=
    fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart hTF hTn hfnw h hq,
      fun h ↦ not_inRange_of_apart hAF hAn hfnw h hq⟩
  have hslot : ∀ p ∈ slots, ∀ i < 8, NativeRustcVm.InRange fb 80 (off fb (p.1 + i)) :=
    fun p hp i hi ↦ inRange_off_self (by have := slots_le p hp; omega) (by omega)
  have hsnw : NativeRustcVm.NoWrap (stackBelow m0 grindStack) grindStack := by
    show _ + grindStack ≤ _
    rw [toNat_stackBelow hn]; have := m0.regs.SP.toNat_lt; omega
  have hRS : ∀ q, NativeRustcVm.InRange (stackBelow m0 grindStack) grindStack q →
      ¬ NativeRustcVm.InRange t tstateBytes q ∧ ¬ NativeRustcVm.InRange a.addr (a.size) q :=
    fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart htok.1 hTn hsnw h hq,
      fun h ↦ not_inRange_of_apart htok.2.1 hAn hsnw h hq⟩
  unfold NativeRustcVmArm.Vm.TStateGrind.entryLabel
  rw [hp.label (j := NativeRustcVmArm.Vm.TStateGrind.entryOffset) NativeRustcVmArm.Vm.TStateGrind.entry_at]
  have hwf0 : (frameEnv m0 m0 80 []).WF :=
    Env.wf_of ⟨⟨frame_mapped hst (by native_decide), hfnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match (frameEnv m0 m0 80 []) proS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), trivial⟩
      frameBase_add.symm trivial trivial trivial trivial
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf0 hm0 fun st2 hm2 hpc2 => ?_
  obtain ⟨hpro, hws2, hx0, hx1, hx19⟩ := after_eq run_b0 ▸ ok_b0
  have hf2 : Frame m0 80 slots st2.data := Frame.of_prologue hwf0 hm2 hpro slots_le
  have hs2 : SameOutside m0.dmem st2.data.dmem (NativeRustcVm.InRange fb 80) :=
    sameOutside_region hwf0 hm2 rfl hws2
  have hX0₂ : st2.data.regs.X0.toBitVec = off fb 8 := by
    show (st2.data.regs.getXReg .X0).toBitVec = _
    rw [hm2.regs .X0 _ hx0]; rfl
  have hX1₂ : st2.data.regs.X1.toBitVec = t := hm2.regs .X1 _ hx1
  have hX19₂ : st2.data.regs.X19.toBitVec = t := hm2.regs .X19 _ hx19
  have hts2 : TStateAt st2.data.dmem t a s := hts.frame hf2.kept hRF hs2
  -- `next_scalar`, its output at `fb + 8`.
  have hpre2 : NextScalarPre a s st2.data := by
    unfold NextScalarPre
    rw [hX1₂, hX0₂]
    exact ⟨stackOk_callee hst hf2.kept hf2.sp (by native_decide) (by native_decide) (by native_decide), hts2,
      TStateOk.callee htok hf2.sp hn (by native_decide) (by native_decide),
      OutOk.frame hst (by native_decide) (by native_decide) hf2.sp hf2.kept (by native_decide) htok hrc⟩
  refine call_then hpc2 (hns a s) hpre2 fun st3 hpc3 ⟨hout3, hnext3, hs3, hsv3⟩ => ?_
  rw [hX0₂] at hout3
  rw [hX1₂] at hnext3
  rw [hX0₂, hX1₂] at hs3
  have hcal3 : ∀ q, NativeRustcVm.InRange (stackBelow st2.data nextScalarStack) nextScalarStack q →
      NativeRustcVm.InRange (stackBelow m0 grindStack) grindStack q ∧
        ¬ NativeRustcVm.InRange fb 80 q :=
    fun q hq ↦ inRange_callee hf2.sp hn (by native_decide) (by native_decide) hq
  have hf3 : Frame m0 80 slots st3.data := by
    refine Frame.call_slots hf2 hsv3 hs3 fun p hp i hi h ↦ ?_
    rcases h with h | h | h
    · exact not_slot_out hfnw (by native_decide) slots_le (by native_decide) p hp i hi h
    · exact not_inRange_of_apart hTF hTn hfnw h (hslot p hp i hi)
    · exact (hcal3 _ h).2 (hslot p hp i hi)
  have hso3 : SameOutside m0.dmem st3.data.dmem (fun q ↦ NativeRustcVm.InRange t tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow m0 grindStack) grindStack q) := fun q hq ↦ by
    simp only [not_or] at hq
    have hqf : ¬ NativeRustcVm.InRange fb 80 q :=
      fun h ↦ hq.2 (inRange_frame_stack hn (by native_decide) h)
    rw [hs3 q (by
      rintro (h | h | h)
      · exact hqf (inRange_of_off hfnw (by native_decide) h)
      · exact hq.1 h
      · exact hq.2 (hcal3 q h).1)]
    exact hs2 q hqf
  have hX19₃ : st3.data.regs.X19.toBitVec = t := by
    rw [show st3.data.regs.X19 = st2.data.regs.X19 from hsv3.1 .X19 rfl]; exact hX19₂
  -- `b1`: the tag's bit `0`.
  have hwf3 : (frameEnv m0 st3.data 80 []).WF :=
    Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 80) hst (by native_decide)) hf3.kept, hfnw⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm3 : Match (frameEnv m0 st3.data 80 []) tagS st3.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), trivial⟩
      (by rw [hf3.sp]; exact (eval_ptr rfl).symm) trivial trivial trivial trivial
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf3
    hpc3 hm3 fun st4 hm4 hpc4 => ?_
  obtain ⟨hmid4, hmem4, hx19₄⟩ := after_eq run_b1 ▸ ok_b1
  have hf4 : Frame m0 80 slots st4.data := Frame.of_block hf3 hwf3 hm4 hmid4 slots_le
  have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq hwf3 hmem4
  have hX19₄ : st4.data.regs.X19.toBitVec = t := by
    rw [show st4.data.regs.X19 = st3.data.regs.X19 from Match.reg_eq hm3 hm4 rfl hx19₄]
    exact hX19₃
  simp only [PcOk] at hpc4
  sym_simp at hpc4
  cases hns2 : nextScalar.run s with
  | none =>
    -- `None`: `0`.
    rw [hns2] at hout3
    have h0 : NativeRustcVm.WordAt st3.data.dmem (off fb 8) 0 := hout3
    rw [load4_of_tag (Or.inl rfl) h0] at hpc4
    simp (config := { decide := true }) only [↓reduceIte] at hpc4
    have hnone : (grind 17).run s = none := by
      rw [NativeVm.Equiv.grind_run (by decide : 17 ≠ 0), hns2]; rfl
    have hwf4 : (frameEnv m0 st4.data 80 []).WF :=
      Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 80) hst (by native_decide)) hf4.kept, hfnw⟩, trivial⟩
        (List.pairwise_singleton _ _)
    have hm4' : Match (frameEnv m0 st4.data 80 []) failS st4.data :=
      match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), trivial⟩
        (by rw [hf4.sp]; exact (eval_ptr rfl).symm) trivial trivial trivial trivial
    refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf4
      (hpc4.trans (hp.label (j := NativeRustcVmArm.Vm.TStateGrind.b4Offset) NativeRustcVmArm.Vm.TStateGrind.label_2_at)) hm4' fun st5 hm5 hpc5 => ?_
    obtain ⟨hepi, hmem5, hx0'⟩ := after_eq run_b4 ▸ ok_b4
    obtain ⟨hsv5, hsl5⟩ := Frame.epilogue hf4 hwf4 hm5 hepi
    have hx30 : st5.data.regs.X30 = m0.regs.X30 := hsl5 (64, .X30) (List.mem_cons_self ..)
    have hd5 : st5.data.dmem = st4.data.dmem := hm5.dmem_eq hwf4 hmem5
    refine .done _ ⟨by simp only [PcOk] at hpc5; rw [hpc5]; simp only [retOf, hx30], ?_, ?_, ?_,
      hsv5⟩
    · show st5.data.regs.X0 = okWord ((grind 17).run s).isSome
      rw [hnone]
      exact UInt64.toBitVec_inj.mp (hm5.regs .X0 _ hx0')
    · intro x s' h; rw [hnone] at h; cases h
    · intro q hq; rw [hd5, hd4]; exact hso3 q hq
  | some p =>
  obtain ⟨x, s1⟩ := p
  rw [hns2] at hout3
  obtain ⟨ht1, hel⟩ := (hout3 : OptEWAt st3.data.dmem (off fb 8) (some x))
  rw [ewAt_iff, off_off, off_off, off_off] at hel
  have hts3 : TStateAt st3.data.dmem t a s1 := hnext3 x s1 hns2
  rw [load4_of_tag (Or.inr rfl) ht1] at hpc4
  simp (config := { decide := true }) only [↓reduceIte] at hpc4
  -- `b2`: `bl absorb_nonce`.
  have hwf4 : (frameEnv m0 st4.data 80 []).WF :=
    Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 80) hst (by native_decide)) hf4.kept, hfnw⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm4' : Match (frameEnv m0 st4.data 80 []) callS st4.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), trivial⟩
      (by rw [hf4.sp]; exact (eval_ptr rfl).symm) trivial trivial trivial trivial
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf4
    (hpc4.trans (by rw [Nat.add_assoc, NativeRustcVmArm.Vm.TStateGrind.b1_next])) hm4' fun st5 hm5 hpc5 => ?_
  obtain ⟨hmid5, hw0, hw1, hw2, hws5, hx0₅, hx1₅⟩ := after_eq run_b2 ▸ ok_b2
  have hf5 : Frame m0 80 slots st5.data := Frame.of_block hf4 hwf4 hm5 hmid5 slots_le
  have hs5 : SameOutside st4.data.dmem st5.data.dmem (NativeRustcVm.InRange fb 80) :=
    sameOutside_region hwf4 hm5 rfl (fun w hw ↦ by
      obtain ⟨hr, hlo, hhi⟩ := hws5 w hw
      exact ⟨hr, by omega, by omega⟩)
  have hX0₅ : st5.data.regs.X0.toBitVec = t := (hm5.regs .X0 _ hx0₅).trans hX19₄
  have hX1₅ : st5.data.regs.X1.toBitVec = off fb 40 := hm5.regs .X1 _ hx1₅
  have hx5 : NativeRustcVm.EWAt st5.data.dmem (off fb 40) x := by
    rw [ewAt_iff, off_off, off_off]
    refine ⟨?_, ?_, ?_⟩
    · have h := wordAt_write hm5 (r := 0) (o := 40) (b := fb) (sz := 80) rfl (by native_decide) hw0
      rwa [show (Sym.load 0 16 8).eval (frameEnv m0 st4.data 80 []) = _ from
        load_ofMachine (o := 16) rfl (hd4 ▸ hel.1), UInt64.ofBitVec_toBitVec] at h
    · have h := wordAt_write hm5 (r := 0) (o := 48) (b := fb) (sz := 80) rfl (by native_decide) hw1
      rwa [show (Sym.load 0 24 8).eval (frameEnv m0 st4.data 80 []) = _ from
        load_ofMachine (o := 24) rfl (hd4 ▸ hel.2.1), UInt64.ofBitVec_toBitVec] at h
    · have h := wordAt_write hm5 (r := 0) (o := 56) (b := fb) (sz := 80) rfl (by native_decide) hw2
      rwa [show (Sym.load 0 32 8).eval (frameEnv m0 st4.data 80 []) = _ from
        load_ofMachine (o := 32) rfl (hd4 ▸ hel.2.2), UInt64.ofBitVec_toBitVec] at h
  -- `absorb_nonce`.
  have h5sp : st5.data.regs.SP.toNat = m0.regs.SP.toNat - 80 := by
    rw [← UInt64.toNat_toBitVec, hf5.sp, frameBase_toNat hn (by native_decide)]
  have hrcOut : ∀ q, (NativeRustcVm.InRange t tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow m0 grindStack) grindStack q) →
      ¬ NativeRustcVm.InRange rcAddr 192 q := by
    rintro q (hq | hq) h
    · exact not_inRange_of_apart (Apart.symm' htok.2.2) hrc.2.1 hTn h hq
    · exact not_inRange_of_apart hrc.2.2 hrc.2.1 hsnw h hq
  have hso5 : SameOutside m0.dmem st5.data.dmem (fun q ↦ NativeRustcVm.InRange t tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow m0 grindStack) grindStack q) := by
    intro q hq
    rw [hs5 q (fun h ↦ hq (Or.inr (inRange_frame_stack hn (by native_decide) h))), hd4]
    exact hso3 q hq
  have hts5 : TStateAt st5.data.dmem t a s1 := (hd4 ▸ hts3).frame (hm5.kept hwf4) hRF hs5
  have hpre5 : AbsorbNoncePre s1.sponge x st5.data := by
    unfold AbsorbNoncePre
    rw [hX0₅, hX1₅]
    have h1 : t.toNat + 728 ≤ (stackBelow m0 grindStack).toNat ∨
        (stackBelow m0 grindStack).toNat + grindStack ≤ t.toNat := htok.1
    have h2 : t.toNat + 728 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ t.toNat := htok.2.2
    obtain ⟨-, hxn, hxT, -, hxS, -⟩ := OutOk.frame (n' := absorbNonceStack) (ob := 40)
      (l := 24) hst (by native_decide) (by native_decide) hf5.sp hf5.kept (by native_decide) htok hrc
    refine ⟨stackOk_callee hst hf5.kept hf5.sp (by native_decide) (by native_decide) (by native_decide),
      RcAt.callee hrc (rc_keep hso5 hrcOut) hn (by native_decide) h5sp (by native_decide),
      ⟨fun j hj ↦ hts5.footprint.1.1 j (by simp only [spongeBytes] at hj; show j < 728; omega), ?_,
        apart_callee (n := grindStack) (F := 80) ?_ hf5.sp hn (by native_decide) (by native_decide), ?_⟩,
      hts5.sponge, hx5, hxn, ?_, hxS⟩
    · show t.toNat + 368 ≤ 2 ^ 64; omega
    · show t.toNat + 368 ≤ _ ∨ _ ≤ t.toNat; omega
    · show t.toNat + 368 ≤ _ ∨ _ ≤ t.toNat; omega
    · change (off fb 40).toNat + 24 ≤ t.toNat ∨ t.toNat + 368 ≤ (off fb 40).toNat
      change (off fb 40).toNat + 24 ≤ t.toNat ∨ t.toNat + 728 ≤ (off fb 40).toNat at hxT
      omega
  refine call_then hpc5 (han s1.sponge x) hpre5 fun st6 hpc6 ⟨hx0₆, hsp6, hs6, hsv6⟩ => ?_
  rw [hX0₅] at hsp6 hs6
  have hcal6 : ∀ q, NativeRustcVm.InRange (stackBelow st5.data absorbNonceStack) absorbNonceStack q →
      NativeRustcVm.InRange (stackBelow m0 grindStack) grindStack q ∧
        ¬ NativeRustcVm.InRange fb 80 q :=
    fun q hq ↦ inRange_callee hf5.sp hn (by native_decide) (by native_decide) hq
  have hT368 : ∀ q, NativeRustcVm.InRange t spongeBytes q → NativeRustcVm.InRange t 728 q :=
    fun q h ↦ inRange_sub hTn (le_refl _) (by simp only [spongeBytes]; omega) h
  have hf6 : Frame m0 80 slots st6.data := by
    refine Frame.call hf5 hsv6 hs6 (fun q hq ↦ ?_) hfnw slots_le
    rcases hq with hq | hq
    · exact not_inRange_of_apart hTF hTn hfnw (hT368 q hq)
    · exact (hcal6 q hq).2
  set r := s1.sponge.absorbNonce x with hrdef
  have hts6 : TStateAt st6.data.dmem t a { s1 with sponge := r.2 } := by
    refine hts5.with_sponge hsv6.2.2 (fun q hq ↦ hRS q (hcal6 q hq).1) (fun q hq ↦ hs6 q ?_) hsp6
    rintro (h | h)
    · obtain ⟨j, hj, hw, hq'⟩ := touch_of_inRange (o := 0) (n := 368)
        (hTn' : NativeRustcVm.NoWrap t 728) (by native_decide) (by rwa [off_zero])
      exact hq (Or.inl ⟨j, hj, hw.2, hq'⟩)
    · exact hq (Or.inr h)
  have hso6 : SameOutside m0.dmem st6.data.dmem (fun q ↦ NativeRustcVm.InRange t tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow m0 grindStack) grindStack q) := fun q hq ↦ by
    simp only [not_or] at hq
    rw [hs6 q (by
      rintro (h | h)
      · exact hq.1 (hT368 q h)
      · exact hq.2 (hcal6 q h).1)]
    exact hso5 q (by simp only [not_or]; exact hq)
  -- `b3`: the test, the epilogue.
  have hwf6 : (frameEnv m0 st6.data 80 []).WF :=
    Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 80) hst (by native_decide)) hf6.kept, hfnw⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm6 : Match (frameEnv m0 st6.data 80 []) maskS st6.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), trivial⟩
      (by rw [hf6.sp]; exact (eval_ptr rfl).symm) trivial trivial trivial trivial
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf6
    (hpc6.trans (by rw [Nat.add_assoc, NativeRustcVmArm.Vm.TStateGrind.b2_next])) hm6 fun st7 hm7 hpc7 => ?_
  obtain ⟨hepi, hmem7, hx0₇⟩ := after_eq run_b3 ▸ ok_b3
  obtain ⟨hsv7, hsl7⟩ := Frame.epilogue hf6 hwf6 hm7 hepi
  have hx30 : st7.data.regs.X30 = m0.regs.X30 := hsl7 (64, .X30) (List.mem_cons_self ..)
  have hd7 : st7.data.dmem = st6.data.dmem := hm7.dmem_eq hwf6 hmem7
  have hrun : (grind 17).run s = if powOkW 17 r.1 then some ((), { s1 with sponge := r.2 })
      else none := by
    rw [NativeVm.Equiv.grind_run (by decide : 17 ≠ 0), hns2]; rfl
  refine .done _ ⟨by simp only [PcOk] at hpc7; rw [hpc7]; simp only [retOf, hx30], ?_, ?_, ?_,
    hsv7⟩
  · show st7.data.regs.X0 = okWord ((grind 17).run s).isSome
    have hiso : ((grind 17).run s).isSome = powOkW 17 r.1 := by
      rw [hrun]; split <;> simp_all
    rw [hiso]
    exact UInt64.toBitVec_inj.mp ((hm7.regs .X0 _ hx0₇).trans
      (okSym_eval (by rw [Env.ofMachine_regs]; exact congrArg UInt64.toBitVec hx0₆)))
  · intro u s' h
    rw [hrun] at h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [hd7]; exact hts6
    · cases h
  · intro q hq; rw [hd7]; exact hso6 q hq

end

end NativeRustcVmArm.Transcript.Grind
