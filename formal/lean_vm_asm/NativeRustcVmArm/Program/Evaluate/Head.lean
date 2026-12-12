module

public import NativeRustcVmArm.Program.Evaluate.Exit
public import NativeRustcVmArm.Spec.Scaled

/-!
# `evaluate`: the checks, the low weights, into the loop (AArch64)

`b0` (the prologue) checks the point's length, `b1` the words' count, either going to `b12`
(`None`); `b2` spills `out`'s address and calls `eq_kernel_scaled`; `b3` checks its success; `b4`
sets up the loop: at `b5` with the loop's state before block `0` (`start5`).
-/

namespace NativeRustcVmArm.Program.Evaluate

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Whir
open NativeRustcVm.Program.Evaluate
open NativeRustcVmArm.Vm.ProgramEvaluate
open NativeRustcVm (Region wordOf ewsOf WordAt EWAt EWsAt)
open NativeRustcVm.Transcript (OptEWAt off)

public section

variable {m0 : MachineData} [Host] {k : Nat}

omit [Host] in
/-- `out` (`oS`'s regions with the frame). -/
theorem match_oS [Labels] (h : P m0) {st : MachineData} (hfr : Fr m0 st)
    (hx0 : st.regs.X0 = m0.regs.X0) :
    Match (Env.ofMachine st [(fb m0, 144), (oA m0, 24)]) oS st :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.st F_le rfl, rfl, nofun, trivial⟩
    (by rw [hfr.sp]; simp [Sym.eval])
    ⟨by show st.regs.X0.toBitVec = _; rw [hx0]; simp [Sym.eval], trivial⟩ trivial trivial trivial

/-- **`b12`**: `none` stored, to the epilogue. -/
theorem fail12 (hp : Placed code k) (h : P m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b12Offset)) (hfr : Fr m0 st.data)
    (hx0 : st.data.regs.X0 = m0.regs.X0) (hres : resE m0 = none) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  have hwf := wf_out h hfr
  have hm₀ := match_oS h hfr hx0
  have hk : b12.IsInfixAt Host.prog (k + b12Offset) := b12_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨-, -, -, -, -, hk12, hall12, hw12⟩ := f_b12
  refine exec_at hk run_b12 hwf hpc hm₀ fun st' hm hpc' ↦ ?_
  rw [← after_eq run_b12] at hm
  have hfr' := out_block h hfr hm₀ hm hwf rfl hk12 rfl (by decide) hall12
  refine exit14 hp h (hpc'.trans (by
    rw [show Labels.label label_10 = Host.addrOf (k + b14Offset) from
      hp.label (j := b14Offset) label_10_at])) hfr' ?_
  rw [hres]
  have := Match.wordAt_write hm (r := 1) (o := 0) rfl (by decide) (v := .lit 0)
    fun i hi ↦ by rw [Nat.zero_add]; exact hw12 i hi
  rw [NativeRustcVm.addr_add_zero] at this
  exact this

omit [Host] in
private theorem min14 [Labels] {env : Env} {n : Nat} (hx : (env.regs .X4).toNat = n) :
    (Sym.ite (.cmp .ult .W64 (.reg .X4) (.lit 14)) (.reg .X4) (.lit 14)).eval env =
      BitVec.ofNat 64 (min n 14) := by
  sym_simp
  rw [bv_ult_toNat]
  change (if decide ((env.regs .X4).toNat < 14) then env.regs .X4 else 14#64) = _
  rw [hx]
  by_cases h : n < 14
  · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left h.le]
    rw [← hx, BitVec.ofNat_toNat]
    simp
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right (by omega : 14 ≤ n)]

omit [Host] in
private theorem low_call_frame (h : P m0) {mc st : MachineData} (hfr : Fr m0 mc)
    (hle : 144 + eqKernelScaledStack ≤ NE)
    (hs : SameOutside mc.dmem st.dmem (fun p ↦ InRange (lA m0) nL p ∨ InRange (sA m0) nS p ∨
      InRange (stackBelow mc eqKernelScaledStack) eqKernelScaledStack p))
    (hsv : Saved mc st) : Fr m0 st := by
  refine hfr.change hs (fun p hp ↦ ?_) (fun q hq i hi hp ↦ ?_)
    (fun r hr _ ↦ hsv.1 r hr) hsv.2.1 hsv.2.2
  · rcases hp with hl | hsc | hs
    · exact .inl ⟨⟨lA m0, nL⟩, by simp [outs], hl⟩
    · exact .inl ⟨⟨sA m0, nS⟩, by simp [outs], hsc⟩
    · exact .inr (inRange_stack_sub hs hfr.sp hle h.st.2.1)
  · have hq' := slots_le q hq
    rw [NativeRustcVm.addr_add_add] at hp
    rcases hp with hl | hsc | hs
    · exact not_inRange_of_apart (NativeRustcVm.Apart.symm (in_frame h h.l.2)) (fb_ok h).2
        h.l.1.2 (by omega) hl
    · exact not_inRange_of_apart (NativeRustcVm.Apart.symm (in_frame h h.s.2)) (fb_ok h).2
        h.s.1.2 (by omega) hsc
    · exact fr_not_stack h hfr hle (by omega) hs

private theorem start4 (hp : Placed code k) (h : P m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b4Offset)) (hfr : Fr m0 st.data)
    (hx19 : st.data.regs.X19 = m0.regs.X5) (hx20 : st.data.regs.X20 = m0.regs.X2)
    (hx21 : st.data.regs.X21 = m0.regs.X1) (hx22 : st.data.regs.X1.toNat = 2 ^ lowN m0)
    (hx23 : st.data.regs.X23 = m0.regs.X3) (hx24 : st.data.regs.X24.toNat = lowN m0)
    (hx25 : st.data.regs.X25.toNat = pN m0)
    (hout : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 8) m0.regs.X0)
    (hlow : EWsAt st.data.dmem (lA m0) (lowW m0).toList) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b5Offset) ∧
      LS m0 0 (0, programHeader) s.data) st := by
  have hwf := wf_fr h hfr
  have hm₀ := match_fr h hfr
  have hk : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨-, -, hk4, hall4, hw4, -⟩ := f_keeps
  refine exec_at hk run_b4 hwf hpc hm₀ fun s hm hpc' ↦ .done _ ?_
  rw [← after_eq run_b4] at hm
  have hfr' := frame_write h hfr hm₀ hm hwf hk4 (by decide : 24 ≤ 48)
    (fun w hw ↦ ⟨(hall4 w hw).1, (hall4 w hw).2.2⟩)
  have hout' := fword_keep h hm hwf (lo := 16) (hi := 24) (by decide) (by decide) hall4
    (by decide) (.inl (by decide)) hout
  have hcur : WordAt s.data.dmem (fb m0 + BitVec.ofNat 64 16) programHeader.toUInt64 :=
    Match.wordAt_write hm (r := 0) (o := 16) rfl (by decide) (v := .lit 5) hw4
  have hlow' := area_keep h hm hwf
    (fun w hw ↦ ⟨(hall4 w hw).1, Nat.zero_le _, Nat.le_trans (hall4 w hw).2.2 (by decide)⟩)
    h.l.1 h.l.2 (by rw [NativeRustcVm.length_ewsBytes]; exact hlw) hlow
  have h23 : s.data.regs.X23.toBitVec = hA m0 := by
    show (s.data.regs.getXReg .X23).toBitVec = _
    rw [hm.regs .X23 _ rfl]
    change (Sym.bin .add .W64 (.reg .X23) (.un (.shift .LSL 4) .W64 (.reg .X24))).eval
      (Env.ofMachine st.data [(fb m0, 144)]) = _
    simp only [Sym.eval, BinOp.apply, UnOp.apply, shiftW, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs]
    change st.data.regs.X23.toBitVec + (st.data.regs.X24.toBitVec <<< (4 : Nat)) = _
    rw [hx23]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, UInt64.toNat_toBitVec, hx24, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    rw [Nat.mul_comm (lowN m0)]
  have h24 : s.data.regs.X24.toNat = hN m0 := by
    show (s.data.regs.getXReg .X24).toBitVec.toNat = _
    rw [hm.regs .X24 _ rfl]
    change ((Sym.bin .sub .W64 (.reg .X25) (.reg .X24)).eval
      (Env.ofMachine st.data [(fb m0, 144)])).toNat = _
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs]
    change (st.data.regs.X25.toBitVec - st.data.regs.X24.toBitVec).toNat = _
    rw [BitVec.toNat_sub, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, hx24, hx25]
    have := lowN_le_pN (m0 := m0)
    have hb : pN m0 < 2 ^ 64 := m0.regs.X4.toNat_lt
    unfold hN
    omega
  exact ⟨hpc'.trans (by rw [Nat.add_assoc, b4_next]), hfr',
    (Match.reg_eq hm₀ hm (r := .X19) rfl rfl).trans hx19,
    (Match.reg_eq hm₀ hm (r := .X20) rfl rfl).trans hx20,
    (Match.reg_eq hm₀ hm (r := .X21) rfl rfl).trans hx21,
    (congrArg BitVec.toNat (hm.regs .X22 _ rfl)).trans hx22, h23, h24,
    congrArg BitVec.toNat (hm.regs .X27 _ rfl), UInt64.toBitVec_inj.mp (hm.regs .X28 _ rfl),
    UInt64.toBitVec_inj.mp (hm.regs .X29 _ rfl), hout', hcur, hlow'⟩

private theorem start2 (hp : Placed code k) (h : P m0)
    (hks : Spec (Labels.label NativeRustcVmArm.Vm.FieldEqKernelScaled.entryLabel)
      EqKernelScaledPre EqKernelScaledPost) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b2Offset)) (hfr : Fr m0 st.data)
    (hx0 : st.data.regs.X0 = m0.regs.X0) (hx2 : st.data.regs.X2 = m0.regs.X2)
    (hx3 : st.data.regs.X3 = m0.regs.X3) (hx4 : st.data.regs.X4 = m0.regs.X4)
    (hx5 : st.data.regs.X5 = m0.regs.X5) (hx6 : st.data.regs.X6 = m0.regs.X6)
    (hx21 : st.data.regs.X21 = m0.regs.X1) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b5Offset) ∧
      LS m0 0 (0, programHeader) s.data) st := by
  have hwf := wf_out h hfr
  have hm₀ := match_oS h hfr hx0
  have hk : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨-, -, hk2, hall2, hw2, -⟩ := f_b12
  refine exec_at hk run_b2 hwf hpc hm₀ fun mc hm hpc' ↦ ?_
  rw [← after_eq run_b2] at hm
  have hfrc := frame_write h hfr hm₀ hm hwf hk2 (by decide : 16 ≤ 48) hall2
  have hout : WordAt mc.data.dmem (fb m0 + BitVec.ofNat 64 8) m0.regs.X0 := by
    have hw := Match.wordAt_write hm (r := 0) (o := 8) rfl (by decide) (v := .ptr 1 0) hw2
    simpa [Sym.eval] using hw
  have hmin := min14 (env := Env.ofMachine st.data [(fb m0, 144), (oA m0, 24)]) (n := pN m0)
    (congrArg UInt64.toNat hx4)
  have hminN : ((Sym.ite (.cmp .ult .W64 (.reg .X4) (.lit 14)) (.reg .X4) (.lit 14)).eval
      (Env.ofMachine st.data [(fb m0, 144), (oA m0, 24)])).toNat = lowN m0 := by
    rw [hmin, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (lowN_le (m0 := m0)) (by decide : 14 < 2 ^ 64))
  have a0 : mc.data.regs.X0 = m0.regs.X3 := (UInt64.toBitVec_inj.mp (hm.regs .X0 _ rfl)).trans hx3
  have a1 : mc.data.regs.X1.toNat = lowN m0 := (congrArg BitVec.toNat (hm.regs .X1 _ rfl)).trans hminN
  have a2 : mc.data.regs.X2 = m0.regs.X5 := (UInt64.toBitVec_inj.mp (hm.regs .X2 _ rfl)).trans hx5
  have a3 : mc.data.regs.X3.toNat = 16384 := congrArg BitVec.toNat (hm.regs .X3 _ rfl)
  have a4 : mc.data.regs.X4 = m0.regs.X6 := (UInt64.toBitVec_inj.mp (hm.regs .X4 _ rfl)).trans hx6
  have hle : 144 + eqKernelScaledStack ≤ NE := by decide
  have hlp : 16 * lowN m0 ≤ 16 * pN m0 := Nat.mul_le_mul_left _ lowN_le_pN
  have hptc : SliceOk mc.data mc.data.regs.X0 mc.data.regs.X1 eqKernelScaledStack := by
    unfold SliceOk
    rw [a0, a1]
    exact ⟨hfrc.readable ⟨fun i hi ↦ h.p.1.1 i (Nat.lt_of_lt_of_le hi hlp),
        Nat.le_trans (Nat.add_le_add_left hlp _) h.p.1.2⟩,
      hfrc.offStack h.st hle (by
        unfold OffStack Apart
        rcases h.p.2 with hp | hp
        · exact .inl (Nat.le_trans (Nat.add_le_add_left hlp _) hp)
        · exact .inr hp)⟩
  have hc : EqKernelScaledPre mc.data := by
    refine ⟨hfrc.stackOk h.st rfl hle, by rw [a1]; exact lowN_le, hptc, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold SliceOk; rw [a2, a3]
      exact ⟨hfrc.readable h.l.1, hfrc.offStack h.st hle h.l.2⟩
    · rw [a0, a1, a2, a3]
      rcases NativeRustcVm.Apart.symm h.lp with h' | h'
      · exact .inl (Nat.le_trans (Nat.add_le_add_left hlp _) h')
      · exact .inr h'
    · rw [a4]; exact hfrc.readable h.s.1
    · rw [a4]; exact hfrc.offStack h.st hle h.s.2
    · rw [a4, a0, a1]
      exact NativeRustcVm.Apart.mono_right h.sp (le_refl _) (Nat.add_le_add_left hlp _)
    · rw [a4, a2, a3]; exact NativeRustcVm.Apart.symm h.ls
  have hpw : 2 ^ mc.data.regs.X1.toNat ≤ mc.data.regs.X3.toNat := by rw [a1, a3]; exact pow_lowN
  refine call_then hpc' hks hc fun s3 hpc3 ⟨hsucc, hsame, hsv⟩ ↦ ?_
  simp only [hpw, ↓reduceIte] at hsucc
  obtain ⟨x0, x1, hlow⟩ := hsucc
  rw [a2, a3, a4] at hsame
  have hfr3 := low_call_frame h hfrc hle hsame hsv
  have hlow' : EWsAt s3.data.dmem (lA m0) (lowW m0).toList := by
    unfold slice at hlow
    rw [a0, a1, a2] at hlow
    have he := point_same h hfrc (j := 0) (c := lowN m0) (by simp)
    simp only [Nat.mul_zero, NativeRustcVm.addr_add_zero] at he
    rwa [he] at hlow
  have hout' := word_call_keep h hfrc hle (o := 8) (by decide)
    (R := fun p ↦ InRange (lA m0) nL p ∨ InRange (sA m0) nS p)
    (NativeRustcVm.SameOutside.mono hsame (fun _ hg ↦
      hg.elim (fun h' ↦ .inl (.inl h')) (fun h' ↦ h'.elim (fun h' ↦ .inl (.inr h')) .inr)))
    (fun i hi hg ↦ by
    rw [NativeRustcVm.addr_add_add] at hg
    exact hg.elim
      (not_inRange_of_apart (NativeRustcVm.Apart.symm (in_frame h h.l.2)) (fb_ok h).2 h.l.1.2
        (by omega))
      (not_inRange_of_apart (NativeRustcVm.Apart.symm (in_frame h h.s.2)) (fb_ok h).2 h.s.1.2
        (by omega))) hout
  have hwf3 := wf_fr h hfr3
  have hm₃ := match_fr h hfr3
  have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk3 run_b3 hwf3 (hpc3.trans (by rw [Nat.add_assoc, b2_next])) hm₃
    fun s4 hm4 hpc4 ↦ ?_
  rw [← after_eq run_b3] at hm4
  have hfr4 := hfr3.of_regs hm₃ hm4 hwf3 rfl f_keeps.1 f_keeps.2.1
  have hd4 := hm4.dmem_eq hwf3 f_keeps.2.1
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs] at hpc4
  change s4.pc = (if !((s3.data.regs.X0.toBitVec.setWidth 32).getLsbD 0) then _
    else Host.addrOf (k + b3Offset + b3.length)) at hpc4
  rw [x0] at hpc4
  change s4.pc = Host.addrOf (k + b3Offset + b3.length) at hpc4
  refine start4 hp h (hpc4.trans (by rw [Nat.add_assoc, b3_next])) hfr4
    ((Match.reg_eq hm₃ hm4 (r := .X19) rfl rfl).trans ((hsv.1 .X19 rfl).trans
      ((UInt64.toBitVec_inj.mp (hm.regs .X19 _ rfl)).trans hx5)))
    ((Match.reg_eq hm₃ hm4 (r := .X20) rfl rfl).trans ((hsv.1 .X20 rfl).trans
      ((UInt64.toBitVec_inj.mp (hm.regs .X20 _ rfl)).trans hx2)))
    ((Match.reg_eq hm₃ hm4 (r := .X21) rfl rfl).trans
      ((hsv.1 .X21 rfl).trans ((Match.reg_eq hm₀ hm (r := .X21) rfl rfl).trans hx21)))
    ((congrArg UInt64.toNat (Match.reg_eq hm₃ hm4 (r := .X1) rfl rfl)).trans (x1.trans (by rw [a1])))
    ((Match.reg_eq hm₃ hm4 (r := .X23) rfl rfl).trans ((hsv.1 .X23 rfl).trans
      ((UInt64.toBitVec_inj.mp (hm.regs .X23 _ rfl)).trans hx3)))
    ((congrArg UInt64.toNat ((Match.reg_eq hm₃ hm4 (r := .X24) rfl rfl).trans
      (hsv.1 .X24 rfl))).trans ((congrArg BitVec.toNat (hm.regs .X24 _ rfl)).trans hminN))
    ((congrArg UInt64.toNat ((Match.reg_eq hm₃ hm4 (r := .X25) rfl rfl).trans
      (hsv.1 .X25 rfl))).trans ((congrArg BitVec.toNat (hm.regs .X25 _ rfl)).trans
      (congrArg UInt64.toNat hx4))) (hd4 ▸ hout') (hd4 ▸ hlow')

/-- **From the entry to the loop**: the result of a failed check, or the invariant before block `0`. -/
theorem start5 (hp : Placed code k) (h : P m0)
    (hks : Spec (Labels.label NativeRustcVmArm.Vm.FieldEqKernelScaled.entryLabel)
      EqKernelScaledPre EqKernelScaledPost) :
    Eventually (step1 Host.exe) (fun st ↦ Goal m0 st ∨ (pN m0 < 64 ∧
      st.pc = Host.addrOf (k + b5Offset) ∧ LS m0 0 (0, programHeader) st.data ∧
      resE m0 = rest (prg m0) (lowW m0) (hpt m0) 0 (0, programHeader)))
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  -- `b0`: the prologue, `|point| < 64`
  have hwf0 : (Env.ofMachine m0 [(fb m0, 144)]).WF := wf_one (fb_ok h).1 (fb_ok h).2
  have hm0 : Match (Env.ofMachine m0 [(fb m0, 144)]) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.st F_le rfl, trivial⟩
      (by simp [Sym.eval]) trivial trivial trivial trivial
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk0 run_b0 hwf0 hm0 fun st1 hm1 hpc1 ↦ ?_
  rw [← after_eq run_b0] at hm1
  have hfr1 : Fr m0 st1.data :=
    Frame.of_entry h.st F_le hwf0 hm1 rfl f_b0.1 f_b0.2.2 f_b0.2.1
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  have hx0 : st1.data.regs.X0 = m0.regs.X0 := Match.reg_eq hm0 hm1 (r := .X0) rfl rfl
  have hx1 : st1.data.regs.X1 = m0.regs.X1 := Match.reg_eq hm0 hm1 (r := .X1) rfl rfl
  have hx2 : st1.data.regs.X2 = m0.regs.X2 := Match.reg_eq hm0 hm1 (r := .X2) rfl rfl
  have hx3 : st1.data.regs.X3 = m0.regs.X3 := Match.reg_eq hm0 hm1 (r := .X3) rfl rfl
  have hx4 : st1.data.regs.X4 = m0.regs.X4 := Match.reg_eq hm0 hm1 (r := .X4) rfl rfl
  have hx5 : st1.data.regs.X5 = m0.regs.X5 := Match.reg_eq hm0 hm1 (r := .X5) rfl rfl
  have hx6 : st1.data.regs.X6 = m0.regs.X6 := Match.reg_eq hm0 hm1 (r := .X6) rfl rfl
  rw [show ((Env.ofMachine m0 [(fb m0, 144)]).regs XReg.X4).ult 64#64 = decide (pN m0 < 64) from
    toBitVec_ult_ofNat (w := m0.regs.X4) (n := 64) (by decide)] at hpc1
  by_cases h64 : pN m0 < 64
  swap
  · simp only [h64, decide_false, Bool.not_false, ↓reduceIte] at hpc1
    rw [show Labels.label label_8 = Host.addrOf (k + b12Offset) from
      hp.label (j := b12Offset) label_8_at] at hpc1
    exact (fail12 hp h hpc1 hfr1 hx0 (resE_none fun h' ↦ h64 h'.1)).mono fun _ g ↦ .inl g
  simp only [h64, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
  rw [Nat.add_assoc, b0_next] at hpc1
  -- `b1`: the words' count
  have hw4 : Readable m0 (wA m0 + BitVec.ofNat 64 32) 8 :=
    Readable.sub h.w.1 (by have := h.hdr; simp only [programHeader] at this; omega)
  have hw4s : OffStack m0 (wA m0 + BitVec.ofNat 64 32) 8 NE :=
    OffStack.sub h.w.2 h.w.1.2 (by have := h.hdr; simp only [programHeader] at this; omega)
  have hwf1 : (Env.ofMachine st1.data [(fb m0, 144), (wA m0 + BitVec.ofNat 64 32, 8)]).WF := by
    have hf := hfr1.readable (fb_ok h)
    have hr := hfr1.readable hw4
    exact Env.wf_of ⟨⟨hf.1, hf.2⟩, ⟨hr.1, hr.2⟩, trivial⟩
      (List.pairwise_pair.mpr (NativeRustcVm.Apart.symm (in_frame h hw4s)))
  have hm1' : Match (Env.ofMachine st1.data [(fb m0, 144), (wA m0 + BitVec.ofNat 64 32, 8)]) e1S
      st1.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.st F_le rfl, rfl, nofun, trivial⟩
      (by rw [hfr1.sp]; simp [Sym.eval])
      ⟨by
        show st1.data.regs.X1.toBitVec = _
        rw [hx1]
        simp only [Sym.eval]
        show wA m0 = wA m0 + BitVec.ofNat 64 32 + BitVec.ofInt 64 (-32)
        rw [BitVec.add_assoc]
        simp, trivial⟩ trivial trivial trivial
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk1 run_b1 hwf1 hpc1 hm1' fun st2 hm2 hpc2 ↦ ?_
  rw [← after_eq run_b1] at hm2
  simp only [PcOk] at hpc2
  sym_simp at hpc2
  have hw4m : WordAt st1.data.dmem (wA m0 + BitVec.ofNat 64 32 + BitVec.ofNat 64 0)
      (prg m0).len := by
    rw [NativeRustcVm.addr_add_zero, len_eq h]
    exact area_keep h hm1 hwf0 (fun w hw ↦ ⟨(f_b0.2.1 w hw).1, Nat.zero_le _, (f_b0.2.1 w hw).2⟩)
      hw4 hw4s (by simp [NativeRustcVm.length_wordBytes])
      (NativeRustcVm.wordAt_of_mapped hw4.1)
  have hl4 : (Env.ofMachine st1.data [(fb m0, 144), (wA m0 + 32#64, 8)]).load 1 0 8 =
      (prg m0).len.toBitVec := load_word hw4m
  have hX4 : (Env.ofMachine st1.data [(fb m0, 144), (wA m0 + 32#64, 8)]).regs XReg.X4 =
      m0.regs.X4.toBitVec := by rw [← hx4]; rfl
  rw [hl4, hX4] at hpc2
  have hb : RegWidth.W64.bits = 64 := rfl
  have hbs : ((prg m0).len.toBitVec == 1#64 <<< (m0.regs.X4.toBitVec.toNat % 64)) =
      decide ((prg m0).len.toNat = 2 ^ pN m0) := beq_shl h64
  rw [hb, hbs] at hpc2
  have hfr2 := hfr1.of_regs hm1' hm2 hwf1 rfl f_b12.1 f_b12.2.1
  have r0 := (Match.reg_eq hm1' hm2 (r := .X0) rfl rfl).trans hx0
  by_cases hlen : (prg m0).len.toNat = 2 ^ pN m0
  · simp only [hlen, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2
    refine (start2 hp h hks (hpc2.trans (by rw [Nat.add_assoc, b1_next])) hfr2 r0
      ((Match.reg_eq hm1' hm2 (r := .X2) rfl rfl).trans hx2)
      ((Match.reg_eq hm1' hm2 (r := .X3) rfl rfl).trans hx3)
      ((Match.reg_eq hm1' hm2 (r := .X4) rfl rfl).trans hx4)
      ((Match.reg_eq hm1' hm2 (r := .X5) rfl rfl).trans hx5)
      ((Match.reg_eq hm1' hm2 (r := .X6) rfl rfl).trans hx6) ?_).mono
      (fun _ hs ↦ .inr ⟨h64, hs.1, hs.2, resE_eq h64 hlen⟩)
    apply UInt64.toBitVec_inj.mp
    refine (hm2.regs .X21 _ rfl).trans ?_
    exact ((congrArg UInt64.toBitVec hx1).symm.trans (hm1'.regs .X1 _ rfl)).symm
  · simp only [hlen, decide_false, Bool.not_false, ↓reduceIte] at hpc2
    rw [hp.label (j := b12Offset) label_8_at] at hpc2
    exact (fail12 hp h hpc2 hfr2 r0 (resE_none fun he ↦ hlen he.2)).mono fun _ g ↦ .inl g

end

end NativeRustcVmArm.Program.Evaluate
