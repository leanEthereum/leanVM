module

public import Bridge.NativeRustcVmArm.Code.Vm.CommitStack.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Ladder.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadCommitment.Names
public import NativeRustcVmArm.Layout.CommitStack.Exec
public import NativeRustcVmArm.Layout.Ladder.Table
public import NativeRustcVmArm.Layout.Common
public import NativeRustcVmArm.Transcript.Callee
public import NativeRustcVm.Transcript.Update
public import NativeRustcVmArm.Sumcheck.Common

/-!
# `commit_stack`

`b0` saves X30, X21, X20, X19 and calls `ladder` on the frame. Outside the window the ladder is `None`:
`b1` branches to `b3`, which returns `0` (`commitStack` rejects, `run_none`). Inside, `b2` checks the
level count, and `b4` reads level `0`'s fold (`6`) and rate (`r`), restores the registers and
tail-calls `read_commitment` with the shape `(μ - 6 + r, 64)` and the lanes (`run_some`).
-/

namespace NativeRustcVmArm.Layout.CommitStack

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.CommitStack
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model LeanVM.Parameters
open NativeRustcVmArm.Layout.Ladder (nOf ladderW ladder_eq ladder_none admissible_iff nOf_le
  foldAt qAt)

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 224 := by decide

theorem stack_eq : commitStackStack = 672 := rfl

/-- `commitStack` in the window: the root at level `0`'s shape. -/
theorem run_some {μ lanes r : Nat} (h : Whir.Admissible μ r) (s : TState) :
    (commitStack μ lanes r).run s = (readCommitment (μ - 6 + r) 64 lanes).run s := by
  have hn := nOf_le μ
  obtain ⟨n, hn'⟩ : ∃ n, nOf μ = n + 1 := ⟨nOf μ - 1, by omega⟩
  simp only [commitStack, ladder_eq h, ladderW, hn', List.range_succ_eq_map, List.map_cons,
    liftOpt, pure_bind, levelShape, foldAt, ↓reduceIte]
  rfl

/-- `commitStack` outside the window: rejected. -/
theorem run_none {μ lanes r : Nat} (h : ¬Whir.Admissible μ r) (s : TState) :
    (commitStack μ lanes r).run s = none := by
  simp only [commitStack, ladder_none h, liftOpt, StateT.run_bind]
  rfl

/-- `ladder`'s count check in `b2`: the count is `1` to `7`. -/
theorem count_ok (n : Nat) (h1 : 1 ≤ n) (h7 : n ≤ 7) :
    CmpOp.apply .addC .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 7) = true := by
  interval_cases n <;> decide

/-- `b4`'s height: `μ - 6`, saturating, plus `r`. -/
theorem height_eq (μ r : Nat) (hμ : μ < 2 ^ 32) (hr : r < 2 ^ 32) :
    (BinOp.apply .add .W64 (if (BitVec.ofNat 64 μ).ult (BitVec.ofNat 64 6) then BitVec.ofNat 64 0
      else BinOp.apply .sub .W64 (BitVec.ofNat 64 μ) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 r)).toNat =
      μ - 6 + r := by
  simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64, BitVec.ult]
  split
  · rename_i h
    simp only [BitVec.toNat_ofNat, decide_eq_true_eq] at h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rename_i h
    simp only [BitVec.toNat_ofNat, decide_eq_true_eq] at h
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega

variable [Host] {k : Nat}

/-- **`commit_stack`'s contract.** -/
theorem commitStack_spec (hp : Placed code k)
    (hlad : Spec (Labels.label NativeRustcVmArm.Vm.Ladder.entryLabel) LadderPre LadderPost)
    (hrc : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadCommitment.entryLabel) (ReadCommitmentPre a s)
      (ReadCommitmentPost a s))
    (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmArm.Vm.CommitStack.entryLabel) (CommitStackPre a s) (CommitStackPost a s) := by
  intro m0 ⟨hst, hrcA, hro, hts, htok, hroots⟩
  rw [stack_eq] at hst hrcA hro htok
  set t := m0.regs.X0.toBitVec with ht
  set fb := frameBase m0 224 with hfb
  have hn : 672 ≤ m0.regs.SP.toNat := hst.2.1
  have hlt := m0.regs.SP.toNat_lt
  have hfbN : fb.toNat = m0.regs.SP.toNat - 224 := frameBase_toNat hn (by decide)
  have hsbN : (stackBelow m0 672).toNat = m0.regs.SP.toNat - 672 := toNat_stackBelow hn
  have hfnw : NativeRustcVm.NoWrap fb 224 := by unfold NativeRustcVm.NoWrap; omega
  have hsnw : NativeRustcVm.NoWrap (stackBelow m0 672) 672 := by
    unfold NativeRustcVm.NoWrap; omega
  have hfm : Mapped m0.dmem fb 224 := frame_mapped hst (by decide)
  -- Frame bytes are stack bytes, apart from the `TState`, its area, the constants, the data.
  have hfs : ∀ q, NativeRustcVm.InRange fb 224 q →
      NativeRustcVm.InRange (stackBelow m0 672) 672 q :=
    fun q h ↦ inRange_frame_stack hn (by decide) h
  have hTn := hts.footprint.1.2
  have hAn := hts.footprint.2.1.2
  have hfT : ∀ q, NativeRustcVm.InRange (stackBelow m0 672) 672 q →
      ¬NativeRustcVm.InRange t tstateBytes q ∧ ¬NativeRustcVm.InRange a.addr a.size q :=
    fun q h ↦ ⟨NativeRustcVm.Apart.not_inRange htok.1.symm hsnw hTn h,
      NativeRustcVm.Apart.not_inRange htok.2.1.symm hsnw hAn h⟩
  -- The prologue and the call of `ladder`.
  let env0 := frameEnv m0 m0 224 []
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hfm, hfnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env0 entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by decide) (by decide), trivial⟩
      (show _ = fb + BitVec.ofInt 64 ((224 : Nat) : Int) from frameBase_add.symm)
      trivial trivial trivial trivial
  rw [show Labels.label NativeRustcVmArm.Vm.CommitStack.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.CommitStack.b0Offset) from hp.label (j := NativeRustcVmArm.Vm.CommitStack.entryOffset) NativeRustcVmArm.Vm.CommitStack.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf0 hm0 fun st0 hm1 hpc1 ↦ ?_
  obtain ⟨okp, okw, ok0, ok1, ok2, ok19, ok20, ok21⟩ := ok_b0
  rw [← after_eq run_b0] at hm1
  have hf0 : Frame m0 224 slots st0.data := Frame.of_prologue hwf0 hm1 okp slots_le
  have hso0 : NativeRustcVm.SameOutside m0.dmem st0.data.dmem (NativeRustcVm.InRange fb 224) :=
    NativeRustcVm.SameOutside.mono (Layout.Match.sameOutside_regions hm1 hwf0 (by decide))
      fun q ⟨e, he, h⟩ ↦ by obtain rfl := List.mem_singleton.mp he; exact h
  have hX0 : st0.data.regs.X0.toBitVec = off fb 8 := (hm1.regs .X0 _ ok0).trans (by rfl)
  have hX0N : (off fb 8).toNat = fb.toNat + 8 := toNat_off (by omega)
  have hX1 : st0.data.regs.X1 = m0.regs.X1 := UInt64.toBitVec_inj.mp (hm1.regs .X1 _ ok1)
  have hX2 : st0.data.regs.X2 = m0.regs.X3 := UInt64.toBitVec_inj.mp (hm1.regs .X2 _ ok2)
  have hX19 : st0.data.regs.getXReg .X19 = m0.regs.X2 := UInt64.toBitVec_inj.mp (hm1.regs .X19 _ ok19)
  have hX20 : st0.data.regs.getXReg .X20 = m0.regs.X0 := UInt64.toBitVec_inj.mp (hm1.regs .X20 _ ok20)
  have hX21 : st0.data.regs.getXReg .X21 = m0.regs.X1 := UInt64.toBitVec_inj.mp (hm1.regs .X21 _ ok21)
  have hsp0 : st0.data.regs.SP.toNat = m0.regs.SP.toNat - 224 := by
    rw [← UInt64.toNat_toBitVec, hf0.sp, hfbN]
  have hpre : LadderPre st0.data := by
    refine ⟨stackOk_callee hst hf0.kept hf0.sp (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_⟩
    · refine RodataAt.mono hro (hso0.mono fun q h ↦ hfs q h) hsnw ?_ ?_
      · rw [show ladderStack = 16 from rfl, toNat_stackBelow (m := st0.data) (n := 16) (by omega), hsbN]
        omega
      · rw [show ladderStack = 16 from rfl, toNat_stackBelow (m := st0.data) (n := 16) (by omega), hsbN]
        omega
    · show Mapped _ st0.data.regs.X0.toBitVec 184 ∧ NativeRustcVm.NoWrap _ 184
      rw [hX0]
      exact ⟨Mapped.keeps (mapped_off hfm (by decide)) hf0.kept, by unfold NativeRustcVm.NoWrap; omega⟩
    · show NativeRustcVm.Apart st0.data.regs.X0.toBitVec 184 (stackBelow st0.data 16) 16
      rw [hX0]
      unfold NativeRustcVm.Apart
      rw [toNat_stackBelow (m := st0.data) (n := 16) (by omega), hX0N]
      omega
    · intro it
      show NativeRustcVm.Apart st0.data.regs.X0.toBitVec 184 _ _
      rw [hX0]
      have h := (hro.apart it).symm
      unfold NativeRustcVm.Apart at h ⊢
      rw [hsbN] at h
      omega
  refine call_then hpc1 hlad hpre fun st1 hpc2 ⟨hL, hch, hsv⟩ ↦ ?_
  rw [hX0, hX1, hX2] at hL
  have hch' : NativeRustcVm.SameOutside st0.data.dmem st1.data.dmem (fun q ↦
      NativeRustcVm.InRange (off fb 8) 184 q ∨ NativeRustcVm.InRange (stackBelow st0.data 16) 16 q) :=
    fun q hq ↦ hch q fun h ↦ hq (h.elim (fun h' ↦ .inl (by rw [hX0] at h'; exact h')) .inr)
  have hf1 : Frame m0 224 slots st1.data := by
    refine Frame.call_slots hf0 hsv hch' fun p hp i hi h ↦ ?_
    rcases h with h | h
    · exact not_slot_out (o := 8) (n := 184) hfnw (by decide) slots_le (by decide) p hp i hi h
    · have hs := slots_le p hp
      exact (inRange_callee hf0.sp hn (by decide) (n' := 16) (by decide) h).2
        (inRange_off_self (by omega) (by omega))
  have hso1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem
      (NativeRustcVm.InRange (stackBelow m0 672) 672) :=
    (hso0.trans hch').mono fun q h ↦ h.elim (hfs q) fun h' ↦ h'.elim
      (fun ho ↦ hfs q (inRange_of_off hfnw (by decide) ho))
      fun hc ↦ (inRange_callee hf0.sp hn (by decide) (n' := 16) (by decide) hc).1
  have hY19 : st1.data.regs.getXReg .X19 = m0.regs.X2 := (hsv.1 .X19 rfl).trans hX19
  have hY20 : st1.data.regs.getXReg .X20 = m0.regs.X0 := (hsv.1 .X20 rfl).trans hX20
  have hY21 : st1.data.regs.getXReg .X21 = m0.regs.X1 := (hsv.1 .X21 rfl).trans hX21
  -- From the return.
  let env1 := frameEnv m0 st1.data 224 []
  have hwf1 : env1.WF := Env.wf_of ⟨⟨fun i hi ↦ hf1.kept _ (hfm i hi), hfnw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm2 : Match env1 retS st1.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by decide) (by decide), trivial⟩
      ((congrArg id hf1.sp).trans (eval_ptr00 _ rfl).symm) trivial trivial trivial trivial
  have hpc2' : st1.pc = Host.addrOf (k + NativeRustcVmArm.Vm.CommitStack.b1Offset) := hpc2
  have hd1 : env1.mem0 = st1.data.dmem := rfl
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf1 hpc2' hm2
    fun st2 hm3 hpc3 ↦ ?_
  obtain ⟨okm1, okmem1, okr1⟩ := ok_b1
  rw [← after_eq run_b1] at hm3
  have hd2 : st2.data.dmem = st1.data.dmem := hm3.dmem_eq hwf1 okmem1
  have hf2 : Frame m0 224 slots st2.data := Frame.of_block hf1 hwf1 hm3 okm1 slots_le
  have hst4 : ∀ {st4 : MachineData}, Saved m0 st4 → st4.dmem = st1.data.dmem →
      StackOk st4 672 ∧ st4.regs.SP = m0.regs.SP := fun {st4} hs hd ↦ by
    refine ⟨⟨by rw [hs.2.1]; exact hst.1, by rw [hs.2.1]; exact hst.2.1, fun i hi ↦ ?_⟩, hs.2.1⟩
    rw [show st4.regs.SP = m0.regs.SP from hs.2.1]
    exact hs.2.2 _ (hst.2.2 i hi)
  -- The final memory: the frame changed.
  have hout : ∀ {d : Mem 64}, NativeRustcVm.SameOutside st1.data.dmem d (fun _ ↦ False) →
      NativeRustcVm.SameOutside m0.dmem d (fun q ↦ NativeRustcVm.InRange t tstateBytes q ∨
        NativeRustcVm.InRange (stackBelow m0 commitStackStack) commitStackStack q) :=
    fun hd ↦ (hso1.trans hd).mono fun q h ↦ h.elim (fun h' ↦ .inr (by rw [stack_eq]; exact h'))
      False.elim
  simp only [PcOk] at hpc3
  have hdone : ∀ {st5 : MachineData}, Saved m0 st5 → st5.dmem = st1.data.dmem →
      st5.regs.X30 = m0.regs.X30 → retOf st5 = retOf m0 ∧ NativeRustcVm.SameOutside m0.dmem
        st5.dmem (fun q ↦ NativeRustcVm.InRange t tstateBytes q ∨
          NativeRustcVm.InRange (stackBelow m0 commitStackStack) commitStackStack q) :=
    fun _ hd h30 ↦ ⟨by simp only [retOf, h30], by rw [hd]; exact hout fun _ _ ↦ rfl⟩
  by_cases hadm : Whir.Admissible m0.regs.X1.toNat m0.regs.X3.toNat
  · -- Inside the window: the count, level `0`, the tail call.
    have hb := admissible_iff.mp hadm
    rw [ladder_eq hadm] at hL
    obtain ⟨htag, -, hcnt, hlev⟩ := hL
    have hl0 : env1.load 0 8 8 = (1 : UInt64).toBitVec := Layout.load_word htag
    simp only [SBool.eval, Sym.eval, CmpOp.apply, Sym.low_W64, hl0] at hpc3
    simp only [show ((1 : UInt64).toBitVec == BitVec.ofNat 64 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at hpc3
    rw [NativeRustcVmArm.Vm.CommitStack.b1_length, NativeRustcVmArm.Vm.CommitStack.b1Length] at hpc3
    refine exec_at (infix_of b2_in_code (by simp [b2]) hp) (exec_after run_b1 run_b2) hwf1 hpc3 hm3
      fun st3 hm4 hpc4 ↦ ?_
    rw [← after_eq (exec_after run_b1 run_b2)] at hm4
    have hn3 := nOf_le m0.regs.X1.toNat
    have hlen : (ladderW m0.regs.X1.toNat m0.regs.X3.toNat).length = nOf m0.regs.X1.toNat :=
      Ladder.length_ladderW _ _
    rw [hlen] at hcnt
    rw [off_off] at hcnt
    have hlc : env1.load 0 184 8 = BitVec.ofNat 64 (nOf m0.regs.X1.toNat) :=
      Layout.load_word (off := 184) hcnt
    simp only [PcOk, SBool.eval, Sym.eval, hlc, count_ok _ (by omega) hn3.2, ↓reduceIte] at hpc4
    rw [hp.label (j := NativeRustcVmArm.Vm.CommitStack.b4Offset) NativeRustcVmArm.Vm.CommitStack.label_3_at] at hpc4
    refine exec_at (infix_of b4_in_code (by simp [b4]) hp)
      (exec_after (exec_after run_b1 run_b2) run_b4) hwf1 hpc4 hm4 fun st5 hm5 hpc5 ↦ ?_
    obtain ⟨oke, okmem, okx0, okx1, okx2, okx3⟩ := ok_b4
    rw [← after_eq (exec_after (exec_after run_b1 run_b2) run_b4)] at hm5
    obtain ⟨hs5, hsl5⟩ := Frame.epilogue hf1 hwf1 hm5 oke
    have hd5 : st5.data.dmem = st1.data.dmem := hm5.dmem_eq hwf1 okmem
    have h30 : st5.data.regs.X30 = m0.regs.X30 := hsl5 (192, .X30) (by simp [slots])
    simp only [PcOk] at hpc5
    -- Level `0`: fold `6`, rate `r`.
    have hz : 0 < (ladderW m0.regs.X1.toNat m0.regs.X3.toNat).length := by rw [hlen]; omega
    obtain ⟨-, -, -, hw⟩ := hlev 0 hz
    have hl0' : (ladderW m0.regs.X1.toNat m0.regs.X3.toNat)[0] =
        ⟨6, m0.regs.X3.toNat, qAt m0.regs.X1.toNat m0.regs.X3.toNat 0⟩ := by
      simp [ladderW, foldAt]
    rw [hl0'] at hw
    rw [NativeRustcVm.wordsAt_cons_iff, NativeRustcVm.wordsAt_cons_iff] at hw
    obtain ⟨hwf, hwr, -⟩ := hw
    have e8 : off (off (off fb 8) 8) (NativeRustcVm.Whir.levelBytes * 0) = fb + BitVec.ofNat 64 16 := by
      rw [Nat.mul_zero, off_zero, off_off]
    rw [e8] at hwf hwr
    rw [NativeRustcVm.addr_add_add] at hwr
    have hlf : env1.load 0 16 8 = BitVec.ofNat 64 6 :=
      Layout.load_word (env := env1) (r := 0) (off := 16) (v := (6 : Nat).toUInt64) hwf
    have hlr : env1.load 0 24 8 = BitVec.ofNat 64 m0.regs.X3.toNat :=
      Layout.load_word (env := env1) (r := 0) (off := 24) (v := m0.regs.X3.toNat.toUInt64) hwr
    have hy0 : st5.data.regs.X0 = m0.regs.X0 := by
      apply UInt64.toBitVec_inj.mp
      rw [show st5.data.regs.X0 = st5.data.regs.getXReg .X0 from rfl, hm5.regs _ _ okx0]
      exact congrArg UInt64.toBitVec hY20
    have hy1 : st5.data.regs.X1.toNat = m0.regs.X1.toNat - 6 + m0.regs.X3.toNat := by
      show (st5.data.regs.getXReg .X1).toBitVec.toNat = _
      rw [hm5.regs _ _ okx1]
      simp only [Sym.eval, SBool.eval, CmpOp.apply, Sym.low_W64, hlf, hlr]
      rw [show env1.regs .X21 = BitVec.ofNat 64 m0.regs.X1.toNat by
        show (st1.data.regs.getXReg .X21).toBitVec = _
        rw [hY21]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m0.regs.X1.toNat_lt]
        rfl]
      exact height_eq _ _ (by omega) (by omega)
    have hy2 : st5.data.regs.X2.toNat = 64 := by
      show (st5.data.regs.getXReg .X2).toBitVec.toNat = _
      rw [hm5.regs _ _ okx2]
      simp only [Sym.eval, hlf]
      decide
    have hy3 : st5.data.regs.X3 = m0.regs.X2 := by
      apply UInt64.toBitVec_inj.mp
      rw [show st5.data.regs.X3 = st5.data.regs.getXReg .X3 from rfl, hm5.regs _ _ okx3]
      exact congrArg UInt64.toBitVec hY19
    -- `read_commitment`'s precondition.
    obtain ⟨hst5, hsp5⟩ := hst4 hs5 hd5
    have hsb5 : stackBelow st5.data 672 = stackBelow m0 672 := by unfold stackBelow; rw [hsp5]
    have hso5 : NativeRustcVm.SameOutside m0.dmem st5.data.dmem
        (NativeRustcVm.InRange (stackBelow m0 672) 672) := by
      rw [hd5]; exact hso1
    have hpre5 : ReadCommitmentPre a s st5.data := by
      show StackOk _ _ ∧ RcAt _ _ ∧ TStateAt _ st5.data.regs.X0.toBitVec a s ∧
        TStateOk _ st5.data.regs.X0.toBitVec a _ ∧ _
      rw [hy0, show readCommitmentStack = 672 from rfl]
      refine ⟨hst5, ?_, TStateAt.frame hts hs5.2.2 hfT hso5, ?_, hroots⟩
      · refine Sumcheck.RcAt.sub hrcA (f := 0) (by rw [hsp5]; simp) (by omega) hn fun q hq ↦ ?_
        exact hso5 q fun hs ↦ NativeRustcVm.Apart.not_inRange hrcA.2.2 hrcA.2.1 hsnw hq hs
      · unfold TStateOk; rw [hsb5]; exact htok
    refine Eventually.mono (Spec.apply (hrc a s) hpc5 hpre5) fun st6 ⟨hpc6, hok, hnext, hso6, hsv6⟩ ↦
      ⟨?_, ?_, ?_, ?_, hs5.trans hsv6⟩
    · rw [hpc6]; simp only [retOf, h30]
    · rw [hok, hy1, hy2, hy3, run_some hadm]
    · rw [← hy0]; rw [hy1, hy2, hy3, ← run_some hadm] at hnext; exact hnext
    · intro q hq
      rw [hso6 q fun h ↦ hq (h.elim (fun h' ↦ .inl (by rw [hy0] at h'; exact h'))
        fun h' ↦ .inr (by rw [stack_eq, ← hsb5]; exact h'))]
      exact (hdone hs5 hd5 h30).2 q hq
  · -- Outside the window: `None`, `b3` returns `0`.
    rw [ladder_none hadm] at hL
    have hl0 : env1.load 0 8 8 = (0 : UInt64).toBitVec := Layout.load_word hL
    simp only [SBool.eval, Sym.eval, CmpOp.apply, Sym.low_W64, hl0] at hpc3
    simp only [show ((0 : UInt64).toBitVec == BitVec.ofNat 64 0) = true by decide,
      ↓reduceIte] at hpc3
    rw [hp.label (j := NativeRustcVmArm.Vm.CommitStack.b3Offset) NativeRustcVmArm.Vm.CommitStack.label_2_at] at hpc3
    refine exec_at (infix_of b3_in_code (by simp [b3]) hp) (exec_after run_b1 run_b3) hwf1 hpc3 hm3
      fun st5 hm5 hpc5 ↦ ?_
    obtain ⟨oke, okmem, okx0⟩ := ok_b3
    rw [← after_eq (exec_after run_b1 run_b3)] at hm5
    obtain ⟨hs5, hsl5⟩ := Frame.epilogue hf1 hwf1 hm5 oke
    have hd5 : st5.data.dmem = st1.data.dmem := hm5.dmem_eq hwf1 okmem
    have h30 : st5.data.regs.X30 = m0.regs.X30 := hsl5 (192, .X30) (by simp [slots])
    obtain ⟨hret, hso⟩ := hdone hs5 hd5 h30
    simp only [PcOk] at hpc5
    refine .done _ ⟨hpc5.trans hret, ?_, ?_, hso, hs5⟩
    · rw [run_none hadm]
      exact UInt64.toBitVec_inj.mp (hm5.regs .X0 _ okx0)
    · rw [run_none hadm]; intro _ _ h; cases h

end

end NativeRustcVmArm.Layout.CommitStack
