module

public import NativeRustcVmArm.Program.Evaluate.Basic

/-!
# `evaluate`: the selector weight and block value calls (AArch64)

`b5` calls `eq_eval_fn` on the point's high coordinates into SP + 24.
`b6` calls `block_value` with the cursor at SP + 16 and its result at SP + 72.
-/

namespace NativeRustcVmArm.Program.Evaluate

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Whir
open NativeRustcVmArm.Vm.ProgramEvaluate
open NativeRustcVm (Region WordAt EWAt EWsAt)
open NativeRustcVm.Transcript (OptEWAt)

@[expose] public section

/-- The registers kept between calls in one iteration. -/
def liveRegs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

/-- The option returned by `block_value`; the cursor is valid at the new index on `some`. -/
structure BlockResult (m0 : MachineData) (b : Nat) (total : EW) (weight : EW)
    (x : Option (EW × Nat)) (st : MachineData) : Prop where
  fr : Fr m0 st
  out : WordAt st.dmem (fb m0 + BitVec.ofNat 64 8) m0.regs.X0
  value : OptEWAt st.dmem (fb m0 + BitVec.ofNat 64 72) (x.map (·.1))
  sel : EWAt st.dmem (fb m0 + BitVec.ofNat 64 24) weight
  next : ∀ v n, x = some (v, n) → LS m0 b (total, n) st

end

public section

variable {m0 st st' : MachineData} {b : Nat} {acc : EW × Nat}

/-- A block keeping the invariant's registers preserves its numeric arguments and total. -/
theorem LS.move (hs : LS m0 b acc st) (hf : Fr m0 st') (n : Nat)
    (hr : ∀ r ∈ liveRegs, st'.regs.getXReg r = st.regs.getXReg r)
    (ho : WordAt st'.dmem (fb m0 + BitVec.ofNat 64 8) m0.regs.X0)
    (hc : WordAt st'.dmem (fb m0 + BitVec.ofNat 64 16) n.toUInt64)
    (hl : EWsAt st'.dmem (lA m0) (lowW m0).toList) : LS m0 b (acc.1, n) st' :=
  ⟨hf, (hr .X19 (by simp [liveRegs])).trans hs.x19, (hr .X20 (by simp [liveRegs])).trans hs.x20,
    (hr .X21 (by simp [liveRegs])).trans hs.x21,
    (congrArg UInt64.toNat (hr .X22 (by simp [liveRegs]))).trans hs.x22,
    (congrArg UInt64.toBitVec (hr .X23 (by simp [liveRegs]))).trans hs.x23,
    (congrArg UInt64.toNat (hr .X24 (by simp [liveRegs]))).trans hs.x24,
    (congrArg UInt64.toNat (hr .X25 (by simp [liveRegs]))).trans hs.x25,
    (hr .X27 (by simp [liveRegs])).trans hs.x27, (hr .X28 (by simp [liveRegs])).trans hs.x28,
    (hr .X26 (by simp [liveRegs])).trans hs.x26,
    (congrArg UInt64.toBitVec (hr .X29 (by simp [liveRegs]))).trans hs.x29, ho, hc, hl⟩

/-- The loop's registers are all callee-saved. -/
theorem live_saved : ∀ r ∈ liveRegs, calleeSaved r = true := by native_decide

/-- Recover a symbolic block's register equalities on the loop registers. -/
theorem live_kept [Labels] {S₀ S : SState} (hm₀ : Match (Env.ofMachine st [(fb m0, 224)]) S₀ st)
    (hm : Match (Env.ofMachine st [(fb m0, 224)]) S st')
    (hk : keepsRegs S₀ S liveRegs = true) :
    ∀ r ∈ liveRegs, st'.regs.getXReg r = st.regs.getXReg r := by
  simp only [keepsRegs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
  intro r hr
  obtain ⟨h, e⟩ := hk.1 r hr
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  exact Match.reg_eq hm₀ hm hv (e.trans hv)

/-- Calls returning an `EW` into a temporary slot above the cursor preserve the loop. -/
theorem LS.callLocal (h : P m0) (hs : LS m0 b acc st) {N o : Nat} (hle : 224 + N ≤ NE)
    (hlo : 24 ≤ o) (hhi : o + 24 ≤ 128)
    (hw : Changes st st' N (fb m0 + BitVec.ofNat 64 o) 24) (hsv : Saved st st') :
    LS m0 b acc st' := by
  have hchange : SameOutside st.dmem st'.dmem (fun p ↦
      NativeRustcVm.InAny [⟨fb m0 + BitVec.ofNat 64 o, 24⟩] p ∨ InRange (stackBelow st N) N p) :=
    NativeRustcVm.SameOutside.mono hw fun _ hr ↦ hr.elim
      (fun hh ↦ .inl ⟨⟨fb m0 + BitVec.ofNat 64 o, 24⟩, by simp, hh⟩) .inr
  have hfr := hs.fr.call_out h.st hle (by omega : o + 24 ≤ 224)
    (fun p hp ↦ ⟨le_trans hhi (slots_ge p hp), slots_le p hp⟩) hchange hsv
  exact hs.move hfr acc.2 (fun r hr ↦ hsv.1 r (live_saved r hr))
    (word_call_keep h hs.fr hle (o := 8) (by native_decide) hw
      (fun i hi ↦ fr_not_in h (by omega) (by omega) (.inl (by omega))) hs.out)
    (word_call_keep h hs.fr hle (o := 16) (by native_decide) hw
      (fun i hi ↦ fr_not_in h (by omega) (by omega) (.inl (by omega))) hs.cur)
    (low_call_keep h hs.fr hle hw (fun i hi ↦ low_not_frame h (by omega) hi) hs.low)

variable [Host] {k : Nat}

/-- The high-coordinate selector weight, returned to `b6`. -/
theorem callEq (hp : Placed code k) (h : P m0)
    (hef : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (h64 : pN m0 < 64) {s : MachineState} (hs : LS m0 b acc s.data)
    (hpc : s.pc = Host.addrOf (k + b5Offset)) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b6Offset) ∧
      LS m0 b acc s'.data ∧ EWAt s'.data.dmem (fb m0 + BitVec.ofNat 64 24)
        (eqEval (selectorPoint b (hpt m0).size) (hpt m0))) s := by
  have hwf := wf_fr h hs.fr
  have hm₀ := match_fr h hs.fr
  have hk : b5.IsInfixAt Host.prog (k + b5Offset) := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨-, -, -, -, -, hk5, hw5, -⟩ := f_keeps
  refine exec_at hk run_b5 hwf hpc hm₀ fun mc hm hpc' ↦ ?_
  rw [← after_eq run_b5] at hm
  have hfr := hs.fr.of_regs hm₀ hm hwf rfl hk5 hw5
  have hd := hm.dmem_eq hwf hw5
  have hsc : LS m0 b acc mc.data := hs.move hfr acc.2 (live_kept hm₀ hm (by native_decide))
    (hd ▸ hs.out) (hd ▸ hs.cur) (hd ▸ hs.low)
  have a0 : mc.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 24 := hm.regs .X0 _ rfl
  have a1 : mc.data.regs.X1.toNat = hN m0 := (congrArg BitVec.toNat (hm.regs .X1 _ rfl)).trans hs.x24
  have a3 : mc.data.regs.X3.toBitVec = hA m0 := (hm.regs .X3 _ rfl).trans hs.x23
  have a4 : mc.data.regs.X4.toNat = hN m0 := (congrArg BitVec.toNat (hm.regs .X4 _ rfl)).trans hs.x24
  have a2 : mc.data.regs.X2.toNat = b := by
    show (mc.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [hm.regs .X2 (.bin .sub .W64 (.reg .X25) (.lit 1)) (by native_decide)]
    sym_simp
    rw [Env.ofMachine_regs]
    change (s.data.regs.X25.toBitVec - 1#64).toNat = b
    rw [toNat_sub_ofNat (j := 1) (by change 1 ≤ s.data.regs.X25.toNat; rw [hs.x25]; omega)]
    change s.data.regs.X25.toNat - 1 = b
    rw [hs.x25, Nat.add_sub_cancel]
  have hle : 224 + eqEvalFnStack ≤ NE := by native_decide
  have hpt : SliceOk mc.data mc.data.regs.X3 mc.data.regs.X4 eqEvalFnStack := by
    unfold SliceOk
    rw [a3, a4]
    have hp' : WhirIn m0 (pA m0) (24 * pN m0) NE := ⟨h.p.1, h.p.2⟩
    have he : 24 * lowN m0 + 24 * hN m0 ≤ 24 * pN m0 := by
      have := lowN_le_pN (m0 := m0)
      unfold hN
      omega
    obtain ⟨hr, ho⟩ := WhirIn.sub hp' he
    exact ⟨hfr.readable hr, hfr.offStack h.st hle ho⟩
  have hpre : EqEvalFnOfProgramEvaluatePre mc.data := by
    have ho := frame_arg h hfr hle (o := 24) (n := 24) (by native_decide) (by native_decide)
    refine ⟨hfr.stackOk h.st rfl hle, ?_, hpt, a0 ▸ ho.1, a0 ▸ ho.2⟩
    rw [a1, a4, Nat.min_self]
    unfold hN
    omega
  refine call_then hpc' hef hpre fun s' hret ⟨he, hsame, hsv⟩ ↦ .done _ ?_
  rw [a0] at hsame
  refine ⟨hret.trans (by rw [Nat.add_assoc, b5_next]),
    hsc.callLocal h hle (by native_decide) (by native_decide) hsame hsv, ?_⟩
  rw [a0, a1, a2] at he
  rw [hpt_size]
  unfold slice at he
  have he' : lowN m0 + hN m0 ≤ pN m0 := by
    have := lowN_le_pN (m0 := m0)
    unfold hN
    omega
  rw [a3, a4, point_same h hfr he'] at he
  exact he

omit [Host] in
private theorem block_call_frame (h : P m0) {mc st' : MachineData} (hfr : Fr m0 mc)
    (hsame : SameOutside mc.dmem st'.dmem (fun p ↦ InRange (fb m0 + BitVec.ofNat 64 72) 32 p ∨
      InRange (fb m0 + BitVec.ofNat 64 16) 8 p ∨ InRange (stackBelow mc programBlockValueStack)
        programBlockValueStack p)) (hsv : Saved mc st') : Fr m0 st' := by
  have hle : 224 + programBlockValueStack ≤ NE := by native_decide
  refine hfr.change hsame (fun p hp ↦ ?_) (fun q hq i hi hp ↦ ?_)
    (fun r hr _ ↦ hsv.1 r hr) hsv.2.1 hsv.2.2
  · rcases hp with ho | hc | hs
    · exact .inr (inRange_frame_sub h.st F_le (by native_decide) ho)
    · exact .inr (inRange_frame_sub h.st F_le (by native_decide) hc)
    · exact .inr (inRange_stack_sub hs hfr.sp hle h.st.2.1)
  · have hq' := slots_le q hq
    have hq'' := slots_ge q hq
    rcases hp with ho | hc | hh
    · exact fr_not_in h (by native_decide) (by omega) (.inr (by omega)) ho
    · exact fr_not_in h (by native_decide) (by omega) (.inr (by omega)) hc
    · rw [NativeRustcVm.addr_add_add] at hh
      exact fr_not_stack h hfr hle (by omega) hh

/-- One block value, on the loop's inputs; on success its cursor is installed in the loop state. -/
theorem callBV (hp : Placed code k) (h : P m0)
    (hbv : Spec (Labels.label NativeRustcVmArm.Vm.ProgramBlockValue.entryLabel)
      ProgramBlockValuePre ProgramBlockValuePost)
    {s : MachineState} (hs : LS m0 b acc s.data) (hpc : s.pc = Host.addrOf (k + b6Offset))
    (ha : acc.2 ≤ wN m0) {weight : EW}
    (hw : EWAt s.data.dmem (fb m0 + BitVec.ofNat 64 24) weight)
    {x : Option (EW × Nat)} (hx : (prg m0).blockValue acc.2 (lowW m0) = x) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b7Offset) ∧
      BlockResult m0 b acc.1 weight x s'.data) s := by
  have hwf := wf_fr h hs.fr
  have hm₀ := match_fr h hs.fr
  have hk : b6.IsInfixAt Host.prog (k + b6Offset) := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨-, -, -, -, -, -, -, hk6, hw6, -⟩ := f_keeps
  refine exec_at hk run_b6 hwf hpc hm₀ fun mc hm hpc' ↦ ?_
  rw [← after_eq run_b6] at hm
  have hfr := hs.fr.of_regs hm₀ hm hwf rfl hk6 hw6
  have hd := hm.dmem_eq hwf hw6
  have a0 : mc.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 72 := hm.regs .X0 _ rfl
  have a1 : mc.data.regs.X1 = m0.regs.X1 := (UInt64.toBitVec_inj.mp (hm.regs .X1 _ rfl)).trans hs.x21
  have a2 : mc.data.regs.X2 = m0.regs.X2 := (UInt64.toBitVec_inj.mp (hm.regs .X2 _ rfl)).trans hs.x20
  have a3 : mc.data.regs.X3.toBitVec = fb m0 + BitVec.ofNat 64 16 := hm.regs .X3 _ rfl
  have a4 : mc.data.regs.X4 = m0.regs.X5 := (UInt64.toBitVec_inj.mp (hm.regs .X4 _ rfl)).trans hs.x19
  have a5 : mc.data.regs.X5.toNat = 2 ^ lowN m0 := (congrArg BitVec.toNat (hm.regs .X5 _ rfl)).trans hs.x22
  have hle : 224 + programBlockValueStack ≤ NE := by native_decide
  have hlowN : 24 * (2 ^ lowN m0) ≤ nL := by rw [← lowW_length]; exact hlw
  have hl : AreaOk m0 (lA m0) (24 * 2 ^ lowN m0) NE := by
    refine ⟨⟨fun i hi ↦ h.l.1.1 i (Nat.lt_of_lt_of_le hi hlowN),
      Nat.le_trans (Nat.add_le_add_left hlowN _) h.l.1.2⟩, ?_⟩
    rcases h.l.2 with hp | hp
    · exact .inl (Nat.le_trans (Nat.add_le_add_left hlowN _) hp)
    · exact .inr hp
  have hc : ProgramBlockValuePre mc.data := by
    unfold ProgramBlockValuePre SliceOk
    dsimp only
    rw [a0, a1, a2, a3, a4, a5]
    have hf := (fb_ok h).2
    have hap {o n : Nat} (hon : o + n ≤ 224) (ho : o < 224) {a : BitVec 64} {N : Nat}
        (ha : Apart a N (fb m0) 224) : Apart (fb m0 + BitVec.ofNat 64 o) n a N := by
      apply NativeRustcVm.Apart.symm
      apply NativeRustcVm.Apart.mono_right ha <;> rw [fbo_toNat h ho, fb_toNat h] <;> omega
    refine ⟨hfr.stackOk h.st rfl hle, ⟨hfr.readable h.w.1, hfr.offStack h.st hle h.w.2⟩,
      ⟨hfr.readable hl.1, hfr.offStack h.st hle hl.2⟩, frame_arg h hfr hle (by native_decide) (by native_decide),
      frame_arg h hfr hle (by native_decide) (by native_decide), NativeRustcVm.apart_of_le hf (by native_decide) (by native_decide)
        (.inl (by native_decide)), hap (by native_decide) (by native_decide) (in_frame h h.w.2),
      hap (by native_decide) (by native_decide) (in_frame h hl.2), hap (by native_decide) (by native_decide) (in_frame h h.w.2),
      hap (by native_decide) (by native_decide) (in_frame h hl.2)⟩
  have hr : programBlockValueRes mc.data = x := by
    have hw : WordAt mc.data.dmem (fb m0 + BitVec.ofNat 64 16) acc.2.toUInt64 := hd ▸ hs.cur
    have hcur := NativeRustcVm.wordOf_of_wordAt hw
    have hlt : acc.2 < 2 ^ 64 := Nat.lt_of_le_of_lt ha m0.regs.X2.toNat_lt
    have hlc : EWsAt mc.data.dmem (lA m0) (lowW m0).toList := hd ▸ hs.low
    have hlo := NativeRustcVm.ewsOf_of_ewsAt hlc
    rw [lowW_length] at hlo
    unfold programBlockValueRes slice
    rw [a1, a2, a3, a4, a5, prog_same h hfr, hcur, natCast_toUInt64_toNat hlt, hlo]
    exact hx
  refine call_then hpc' hbv hc fun s' hret ⟨hopt, hcur, hsame, hsv⟩ ↦ .done _ ?_
  rw [a0, a3] at hsame
  rw [a0, hr] at hopt
  have hfr' := block_call_frame h hfr hsame hsv
  have hjoin := NativeRustcVm.SameOutside.mono hsame (R' := fun p ↦
    (InRange (fb m0 + BitVec.ofNat 64 72) 32 p ∨ InRange (fb m0 + BitVec.ofNat 64 16) 8 p) ∨
      InRange (stackBelow mc.data programBlockValueStack) programBlockValueStack p)
    (fun _ hg ↦ hg.elim (fun h' ↦ .inl (.inl h')) (fun h' ↦ h'.elim (fun h' ↦ .inl (.inr h')) .inr))
  have how : WordAt mc.data.dmem (fb m0 + BitVec.ofNat 64 8) m0.regs.X0 := hd ▸ hs.out
  have hlc : EWsAt mc.data.dmem (lA m0) (lowW m0).toList := hd ▸ hs.low
  have hout := word_call_keep h hfr hle (o := 8) (by native_decide) hjoin (fun i hi hg ↦ hg.elim
    (fr_not_in h (o := 8) (o' := 72) (n := 32) (by native_decide) (by omega) (.inl (by omega)))
    (fr_not_in h (o := 8) (o' := 16) (n := 8) (by native_decide) (by omega) (.inl (by omega)))) how
  have hlow := low_call_keep h hfr hle hjoin (fun i hi hg ↦ hg.elim
    (low_not_frame h (o := 72) (n := 32) (by native_decide) hi)
    (low_not_frame h (o := 16) (n := 8) (by native_decide) hi)) hlc
  have sel : EWAt s'.data.dmem (fb m0 + BitVec.ofNat 64 24) weight := by
    refine NativeRustcVm.BytesAt.of_sameOutside (hd ▸ hw) hsame fun j hj hp ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hj
    rcases hp with ho | hcur | hstk
    · exact fr_not_in h (by native_decide) (by omega) (.inl (by omega)) ho
    · exact fr_not_in h (by native_decide) (by omega) (.inr (by omega)) hcur
    · rw [NativeRustcVm.addr_add_add] at hstk
      exact fr_not_stack h hfr hle (by omega) hstk
  refine ⟨hret.trans (by rw [Nat.add_assoc, b6_next]), hfr', hout, hopt, sel, fun v n hn ↦ ?_⟩
  have hc' := hcur v n (hr.trans hn)
  rw [a3] at hc'
  exact hs.move hfr' n (fun r h' ↦ (hsv.1 r (live_saved r h')).trans (live_kept hm₀ hm (by native_decide) r h'))
    hout hc' hlow

end

end NativeRustcVmArm.Program.Evaluate
