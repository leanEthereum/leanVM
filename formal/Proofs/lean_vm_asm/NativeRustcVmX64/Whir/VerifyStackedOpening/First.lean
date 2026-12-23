module

public import NativeRustcVmX64.Whir.VerifyStackedOpening.Powers
public import NativeRustcVmX64.Whir.VerifyStackedOpening.OodState
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import NativeRustcVm.Top.Same

/-!
# `verify_stacked_opening`: the target's first term (x86-64)

The first batch term multiplies the ring target by the first scale. The
column-claim loop starts with this product in its accumulator.
-/

namespace NativeRustcVmX64.Whir.VerifyStackedOpening

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir NativeRustcVmX64.Vm.VerifyStackedOpening

@[expose] public section

/-- The accumulated claim before column claim `i`: the three limbs are both
in the frame and in the registers used by the next addition. -/
structure Acc [Labels] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (target : EW)
    (cs : Array ColumnClaimW) (value : EW) (m0 : MachineData) (i : Nat) (st : MachineData) :
    Prop where
  ok : Ok m0 st 8
  out : Outs a s layout cs m0 st.dmem
  fw : FW st.dmem m0 (fwA m0 layout cs)
  sum : NativeRustcVm.EWAt st.dmem (off (fb m0) 24)
    (accOf s layout target cs value (1 + placedOf layout cs i))
  r12 : reg st .r12 = (accOf s layout target cs value (1 + placedOf layout cs i)).c0.toBitVec
  rbp : reg st .rbp = (accOf s layout target cs value (1 + placedOf layout cs i)).c1.toBitVec
  rbx : reg st .rbx = (accOf s layout target cs value (1 + placedOf layout cs i)).c2.toBitVec
  r15 : reg st .r15 = off (scA m0) (8 + 24 * (1 + placedOf layout cs i))

/-- The column-claim loop has a value pointer and a remaining byte count. -/
structure Tgt [Labels] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (target : EW)
    (cs : Array ColumnClaimW) (value : EW) (m0 : MachineData) (i : Nat) (st : MachineData) :
    Prop where
  acc : Acc a s layout target cs value m0 i st
  place : NativeRustcVm.WordAt st.dmem (off (fb m0) 120) (UInt64.ofBitVec (off (layA m0) 128))
  hi : i < cs.size
  r14 : reg st .r14 = off (clA m0) (8 + 904 * i + 880)
  r13 : (reg st .r13).toNat = 904 * (cs.size - i)

end

public section

theorem placedOf_zero (layout : LayoutW) (cs : Array ColumnClaimW) : placedOf layout cs 0 = 0 := by
  simp [placedOf]

theorem accOf_one (s : TState) (layout : LayoutW) (target : EW) (cs : Array ColumnClaimW)
    (value : EW) :
    accOf s layout target cs value 1 = (scalesOf s layout cs).toList[0]'(by
      rw [length_scalesOf]; unfold cntOf; omega) * target := by
  unfold accOf
  rw [dotL_take_one (by rw [length_scalesOf]; unfold cntOf; omega) (by simp [valsOf])]
  simp [valsOf]

/-- `x · 904` for a legal column-claim count. -/
theorem eval_mul904 [Labels] {env : Env} (X : Sym) (h : (X.eval env).toNat ≤ 160) :
    ((Sym.bin .mul .W64 X (.lit 904)).eval env).toNat = 904 * (X.eval env).toNat := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

private theorem scales_head (h : Parts a s layout target coefficients point slices cs z value m0)
    (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b24Offset))
    (hA : AtB24 a s layout cs m0 st.data) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b27Offset) → Ok m0 st'.data 8 →
      Outs a s layout cs m0 st'.data.dmem →
      FW st'.data.dmem m0 (fwL m0 ++ [(96, (cntOf layout cs).toUInt64), (104, UInt64.ofBitVec (clA m0))]) →
      NativeRustcVm.EWAt st'.data.dmem (off (fb m0) 128)
        ((scalesOf s layout cs).toList[0]'(by rw [length_scalesOf]; unfold cntOf; omega)) →
      reg st'.data .rsi = off (scA m0) 8 → (reg st'.data .rax).toNat = 3 * cntOf layout cs →
      reg st'.data .r15 = off (scA m0) 32 → reg st'.data .r14 = off (clA m0) 8 →
      (reg st'.data .rbp).toNat = cs.size → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hn := h.n_le
  have hp' := placedOf_le_self (layout := layout) (cs := cs) cs.size
  have hc : 2 ≤ cntOf layout cs ∧ cntOf layout cs ≤ 162 := by unfold cntOf; omega
  have hscn : (scA m0).toNat + 3896 ≤ 2 ^ 64 := h.sc_nw
  have hscap : NativeRustcVm.Apart (scA m0) 3896 (stackBelow m0 verifyStackedOpeningStack)
      (verifyStackedOpeningStack + 8) := h.so.1.2.2.2.2.1
  have hscm : NativeRustcVm.Mapped m0.dmem (scA m0) 3896 := h.so.1.1
  let E := frameEnv m0 st.data 560 [(scA m0, 8)] (fun _ ↦ 0)
    (Host.addrOf (k + b24Offset + b24.length)).toBitVec
  have hwf : E.WF := hA.ok.wf1 h (fun i hi ↦ hscm i (by omega))
    (by change (scA m0).toNat + 8 ≤ 2 ^ 64; omega) (apart_shrink hscap (by native_decide) le_rfl)
  have hm : Match E scS st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hA.ok.fr.rsp_eval, trivial⟩ trivial trivial
    ⟨by show reg st.data .r15 = scA m0 + 0#64; rw [BitVec.add_zero]; exact hA.r15, trivial⟩
  refine h.run hp b24_in_code (List.cons_ne_nil _ _) hpc hA.ok hwf hm run_b24 (o := 8)
    (by native_decide) (by native_decide) fun st1 hok1 hs1 hm1 hpc1 ↦ ?_
  have hload : E.load 1 0 8 = (cntOf layout cs).toUInt64.toBitVec :=
    load_ofMachine (r := 1) rfl (by rw [off_zero]; exact hA.out.scw)
  have hcnt : ((Sym.load 1 0 8).eval E).toNat = cntOf layout cs := by
    change (E.load 1 0 8).toNat = _
    rw [hload, u64n (by omega)]
  have hlt : ((Sym.load 1 0 8).eval E).toNat < 163 := by rw [hcnt]; omega
  let n : Sym := .ite (.cmp .ult .W64 (.load 1 0 8) (.lit 163)) (.load 1 0 8) (.lit 0)
  have en : (n.eval E).toNat = cntOf layout cs := by
    unfold n; rw [eval_ite_ult _ _ _ hlt (by native_decide), hcnt]
  simp only [PcOk] at hpc1
  rw [eval_test0, show ((Sym.ite (.cmp .ult .W64 (.load 1 0 8) (.lit 163)) (.load 1 0 8) (.lit 0)).eval E).toNat = _ from en] at hpc1
  simp only [show cntOf layout cs ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  have e_si : reg st1.data .rsi = off (scA m0) 8 := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ rfl, eval_ite_ult _ _ _ hlt (by native_decide)]
    exact hA.rbx
  have e_ax : (reg st1.data .rax).toNat = 3 * cntOf layout cs := by
    rw [show reg st1.data .rax = (t3 n).eval E from hm1.regs .rax _ rfl,
      toNat_t3 _ (by rw [en]; omega), en]
  have hf1 : FW st1.data.dmem m0 (fwL m0 ++ [(96, (cntOf layout cs).toUInt64), (104, UInt64.ofBitVec (clA m0))]) := by
    have hl := FW.block_os hwf hm1 rfl hA.fw [48, 56, 64, 80, 112] rfl (by native_decide)
    have w96 := fw_write hm1 (o := 96) (by native_decide) (v := n) (by native_decide)
    have w104 := fw_write hm1 (o := 104) (by native_decide) (v := .reg .r12) (by native_decide)
    exact hl.append (FW.cons (ofBitVec_eq en ▸ w96) (FW.one (hA.r12 ▸ w104)))
  have hout1 := Outs.keep h hA.out (hm1.kept hwf) (h.blk_stack hs1)
  have hmapped : NativeRustcVm.Mapped m0.dmem (off (scA m0) 8) 24 := mapped_off hscm (by native_decide)
  have hscap' : NativeRustcVm.Apart (off (scA m0) 8) 24 (stackBelow m0 verifyStackedOpeningStack)
      (verifyStackedOpeningStack + 8) := by
    unfold NativeRustcVm.Apart at hscap ⊢
    rw [toNat_off (by omega)]
    omega
  let E' := frameEnv m0 st1.data 560 [(off (scA m0) 8, 24)] (fun _ ↦ 0)
    (Host.addrOf (k + b25Offset + b25.length)).toBitVec
  have hwf' : E'.WF := hok1.wf1 h hmapped (noWrap_off' h.sc_nw (by native_decide) (by native_decide)) hscap'
  have hm' : Match E' sc0S st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hok1.fr.rsp_eval, trivial⟩ trivial trivial
    ⟨by show reg st1.data .rsi = off (scA m0) 8 + 0#64; rw [BitVec.add_zero]; exact e_si, trivial⟩
  refine h.run hp b25_in_code (List.cons_ne_nil _ _) (hpc1.trans (by rw [Nat.add_assoc, b24_next]))
    hok1 hwf' hm' run_b25 (o := 8) (by native_decide) (by native_decide) fun st2 hok2 hs2 hm2 hpc2 ↦ ?_
  have hw := NativeRustcVm.ewsAt_getElem hout1.scs (i := 0) (by rw [length_scalesOf]; omega)
  rw [show (off (scA m0) 8 + BitVec.ofNat 64 (24 * 0)) = off (off (scA m0) 8) 0 by rfl] at hw
  obtain ⟨w0,w1,w2⟩ := ew_loads (rs := [(fb m0, 568), (off (scA m0) 8, 24)])
    (vs := fun _ ↦ 0) (ret := (Host.addrOf (k + b25Offset + b25.length)).toBitVec)
    (r := 1) (n := 24) (o := 0) rfl hw
  have v0 := fw_write hm2 (o := 128) (by native_decide) (v := .load 1 0 8) (by native_decide)
  have v1 := fw_write hm2 (o := 136) (by native_decide) (v := .load 1 8 8) (by native_decide)
  have v2 := fw_write hm2 (o := 144) (by native_decide) (v := .load 1 16 8) (by native_decide)
  change E'.load 1 0 8 = _ at w0
  change E'.load 1 8 8 = _ at w1
  change E'.load 1 16 8 = _ at w2
  change NativeRustcVm.WordAt st2.data.dmem (off (fb m0) 128) (.ofBitVec (E'.load 1 0 8)) at v0
  change NativeRustcVm.WordAt st2.data.dmem (off (fb m0) 136) (.ofBitVec (E'.load 1 8 8)) at v1
  change NativeRustcVm.WordAt st2.data.dmem (off (fb m0) 144) (.ofBitVec (E'.load 1 16 8)) at v2
  rw [w0, UInt64.ofBitVec_toBitVec] at v0
  rw [w1, UInt64.ofBitVec_toBitVec] at v1
  rw [w2, UInt64.ofBitVec_toBitVec] at v2
  simp only [PcOk] at hpc2
  rw [hp.label NativeRustcVmX64.Vm.VerifyStackedOpening.label_22_at] at hpc2
  refine cont st2 hpc2 hok2 (Outs.keep h hout1 (hm2.kept hwf') (h.blk_stack hs2))
    (FW.block_os hwf' hm2 rfl hf1 [48, 56, 64, 80, 112, 96, 104] rfl (by native_decide))
    (fw_ew.mp (FW.cons v0 (FW.cons v1 (FW.one v2))))
    ((regKeep hm2 .rsi rfl).trans e_si) ((regKeep hm2 .rax rfl).symm ▸ e_ax) ?_
    ((regKeep hm2 .r14 rfl).trans ((regKeep hm1 .r14 rfl).trans hA.r14))
    ((regKeep hm2 .rbp rfl).symm ▸ (regKeep hm1 .rbp rfl).symm ▸ hA.rbp)
  rw [show reg st2.data .r15 = _ from hm2.regs .r15 _ rfl, eval_add64]
  change reg st1.data .rsi + 24#64 = _
  rw [e_si, off_add]

/-- The first batch term multiplies the ring target by the first scale. -/
theorem first_b24 (h : Parts a s layout target coefficients point slices cs z value m0)
    (hp : Placed code k) (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b24Offset))
    (hA : AtB24 a s layout cs m0 st.data) {R : MachineState → Prop}
    (cont1 : ∀ st', st'.pc = Host.addrOf (k + b34Offset) →
      Tgt a s layout target cs value m0 0 st'.data → Eventually (step1 Host.exe) R st')
    (cont2 : ∀ st', st'.pc = Host.addrOf (k + b39Offset) →
      Acc a s layout target cs value m0 cs.size st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine scales_head h hp hpc hA fun st1 hpc1 hok1 hout1 hf1 hw1 e_si e_ax e_15 e_14 e_bp ↦ ?_
  have hn := h.n_le
  have hp' := placedOf_le_self (layout := layout) (cs := cs) cs.size
  let E := frameEnv m0 st1.data 560 [] (fun _ ↦ 0) (Host.addrOf (k + b27Offset + b27.length)).toBitVec
  have hwf : E.WF := hok1.wf0 h
  refine h.run hp b27_in_code (List.cons_ne_nil _ _) hpc1 hok1 hwf hok1.m_reg run_b27 (o := 0)
    (by native_decide) (by native_decide) fun st2 hok2 hs2 hm2 hpc2 ↦ ?_
  have hfw2 : FW st2.data.dmem m0 (fwA m0 layout cs) := by
    have hkept := FW.block_os hwf hm2 rfl hf1 [48, 56, 64, 80, 112, 96, 104] rfl (by native_decide)
    let t : Sym := .bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rax) (.lit 8))
    have h72 : t.eval E = off (scA m0) (8 + 24 * cntOf layout cs) := by
      change reg st1.data .rsi + reg st1.data .rax * 8#64 = _
      rw [e_si, bv_of_toNat e_ax, ← BitVec.ofNat_mul, off_add]
      congr 1
      omega
    have w72 := fw_write hm2 (o := 72) (by native_decide) (v := t) (by native_decide)
    have w88 := fw_write hm2 (o := 88) (by native_decide) (v := .reg .rsi) (by native_decide)
    have hL : FW st2.data.dmem m0 (fwL m0) := hkept.left
    have htail : FW st2.data.dmem m0 [(96, (cntOf layout cs).toUInt64), (104, UInt64.ofBitVec (clA m0))] :=
      hkept.right
    have w72' : NativeRustcVm.WordAt st2.data.dmem (off (fb m0) 72)
        (UInt64.ofBitVec (off (scA m0) (8 + 24 * cntOf layout cs))) := by
      change NativeRustcVm.WordAt st2.data.dmem (off (fb m0) 72) (.ofBitVec (t.eval E)) at w72
      rw [h72] at w72
      exact w72
    have w88' : NativeRustcVm.WordAt st2.data.dmem (off (fb m0) 88)
        (UInt64.ofBitVec (off (scA m0) 8)) := by
      change NativeRustcVm.WordAt st2.data.dmem (off (fb m0) 88) (.ofBitVec (reg st1.data .rsi)) at w88
      rw [e_si] at w88
      exact w88
    exact hL.append (FW.cons w72' (FW.cons w88' htail))
  have hww := FW.block_os hwf hm2 rfl (fw_ew.mpr hw1) [128, 136, 144] rfl (by native_decide)
  have hring : NativeRustcVm.Ring.RingWAt st2.data.dmem (reg m0 .rcx) target coefficients :=
    NativeRustcVm.Top.RingWAt.of_same h.ring (hok2.same_in h mem_ring)
  have e2dx : reg st2.data .rdx = reg m0 .rcx :=
    (hm2.regs .rdx _ rfl).trans (show E.load 0 64 8 = reg m0 .rcx from
      fw_load (L := fwL m0) hf1.left (o := 64) (v := UInt64.ofBitVec (reg m0 .rcx)) (by simp [fwL]))
  have e2si : reg st2.data .rsi = off (fb m0) 128 := hm2.regs .rsi _ rfl
  have hN : 560 + ewMulStack ≤ verifyStackedOpeningStack := by native_decide
  have hfout : Outs a s layout cs m0 st2.data.dmem := Outs.keep h hout1 (hm2.kept hwf) (h.blk_stack hs2)
  refine h.mul hmul hok2 hpc2 (o := 24) (by native_decide) (by native_decide) (hm2.regs .rdi _ rfl)
    (e2si ▸ h.ew_arg_local hok2 (by native_decide) (by native_decide) hN) (e2dx ▸ ?_) ?_
  · simpa only [off_zero] using h.ew_arg_input hok2 (o := 0) hN mem_ring (by change 24 ≤ NativeRustcVm.Ring.ringWBytes; native_decide)
  intro st3 hpc3 hok3 hm3 hsv3 hs3 hsame
  rw [e2si, e2dx, NativeRustcVm.ewOf_of_ewAt (fw_ew.mp hww), NativeRustcVm.ewOf_of_ewAt hring.1] at hm3
  have eh : NativeRustcVm.EWAt st3.data.dmem (off (fb m0) 24) (accOf s layout target cs value 1) := by
    rw [accOf_one]; exact hm3
  have hf3 := hfw2.call_local (by decide : 24 + 24 ≤ 568) hsame (by
    intro p hp
    simp only [fwA, fwL, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [Prod.fst]; native_decide))
  have ho3 := Outs.keep h hfout hsv3.2 hs3
  have keep3 : ∀ r ∈ [Reg64.r14, .r15, .rbp], reg st3.data r = reg st1.data r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact (hsv3.1 _ rfl).trans (regKeep hm2 _ rfl)
  have e3bp : (reg st3.data .rbp).toNat = cs.size := (keep3 .rbp (by simp)).symm ▸ e_bp
  let E3 := frameEnv m0 st3.data 560 [] (fun _ ↦ 0) (Host.addrOf (k + b28Offset + b28.length)).toBitVec
  have w3 : E3.WF := hok3.wf0 h
  refine h.run hp b28_in_code (List.cons_ne_nil _ _) (hpc3.trans (by rw [Nat.add_assoc, b27_next]))
    hok3 w3 hok3.m_reg run_b28 (o := 8) (by native_decide) (by native_decide) fun st4 hok4 _ hm4 hpc4 ↦ ?_
  have hd4 := hm4.dmem_eq w3 rfl
  have e4c0 : reg st4.data .r12 = (accOf s layout target cs value 1).c0.toBitVec :=
    (hm4.regs .r12 _ rfl).trans (fw_load (fw_ew.mpr eh) (o := 24) (by simp))
  have e4bp : (reg st4.data .rbp).toNat = cs.size := (regKeep hm4 .rbp rfl).symm ▸ e3bp
  have e4r14 : reg st4.data .r14 = off (clA m0) 8 := (regKeep hm4 .r14 rfl).trans ((keep3 .r14 (by simp)).trans e_14)
  have e4r15 : reg st4.data .r15 = off (scA m0) 32 := (regKeep hm4 .r15 rfl).trans ((keep3 .r15 (by simp)).trans e_15)
  have f4 : FW st4.data.dmem m0 (fwA m0 layout cs) := hd4.symm ▸ hf3
  have s4 : NativeRustcVm.EWAt st4.data.dmem (off (fb m0) 24) (accOf s layout target cs value 1) := hd4.symm ▸ eh
  have o4 : Outs a s layout cs m0 st4.data.dmem := hd4.symm ▸ ho3
  simp only [PcOk] at hpc4
  rw [eval_test0] at hpc4
  change st4.pc = (if decide ((reg st3.data .rbp).toNat = 0) then _ else _) at hpc4
  rw [e3bp] at hpc4
  by_cases hz : cs.size = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc4
    rw [hp.label NativeRustcVmX64.Vm.VerifyStackedOpening.label_31_at] at hpc4
    refine h.run hp b38_in_code (List.cons_ne_nil _ _) hpc4 hok4 (vars := fun _ ↦ 0)
      (hok4.wf0 h) hok4.m_reg run_b38 (o := 8) (by native_decide) (by native_decide) fun st5 hok5 _ hm5 hpc5 ↦ ?_
    have hd5 := hm5.dmem_eq (hok4.wf0 h) rfl
    have eq : 1 + placedOf layout cs cs.size = 1 := by rw [hz, placedOf_zero]
    simp only [PcOk] at hpc5
    refine cont2 st5 (hpc5.trans (by rw [Nat.add_assoc, b38_next]))
      ⟨hok5, hd5.symm ▸ o4, hd5.symm ▸ f4, by rw [eq]; exact hd5.symm ▸ s4,
        by rw [eq, regKeep hm5 .r12 rfl]; exact e4c0, ?_, ?_, ?_⟩
    · rw [eq]; exact (hm5.regs .rbp _ rfl).trans (fw_load (fw_ew.mpr s4) (o := 32) (by simp))
    · rw [eq]; exact (hm5.regs .rbx _ rfl).trans (fw_load (fw_ew.mpr s4) (o := 40) (by simp))
    · rw [eq, regKeep hm5 .r15 rfl]; exact e4r15
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4
    refine h.run hp b29_in_code (List.cons_ne_nil _ _) (hpc4.trans (by rw [Nat.add_assoc, b28_next]))
      hok4 (vars := fun _ ↦ 0) (hok4.wf0 h) hok4.m_reg run_b29 (o := 8) (by native_decide) (by native_decide)
      fun st5 hok5 hs5 hm5 hpc5 ↦ ?_
    have hf5 := FW.block_os (hok4.wf0 h) hm5 rfl f4 [48, 56, 64, 80, 112, 72, 88, 96, 104] rfl (by native_decide)
    have ew5 := FW.block_os (hok4.wf0 h) hm5 rfl (fw_ew.mpr s4) [24, 32, 40] rfl (by native_decide)
    let t : Sym := .bin .add .W64 (.lit 128) (.load 0 48 8)
    have wp := fw_write hm5 (o := 120) (by native_decide) (v := t) (by native_decide)
    have ew : t.eval (frameEnv m0 st4.data 560 [] (fun _ ↦ 0) (Host.addrOf (k + b29Offset + b29.length)).toBitVec) = off (layA m0) 128 := by
      unfold t
      rw [eval_add64]
      change 128#64 + (frameEnv m0 st4.data 560 [] (fun _ ↦ 0) (Host.addrOf (k + b29Offset + b29.length)).toBitVec).load 0 48 8 = _
      rw [fw_load f4.left (o := 48) (v := UInt64.ofBitVec (layA m0)) (by simp [fwL])]
      exact BitVec.add_comm _ _
    simp only [PcOk] at hpc5
    rw [hp.label NativeRustcVmX64.Vm.VerifyStackedOpening.label_27_at] at hpc5
    have eq : 1 + placedOf layout cs 0 = 1 := by rw [placedOf_zero]
    refine cont1 st5 hpc5 ⟨⟨hok5, Outs.keep h o4 (hm5.kept (hok4.wf0 h)) (h.blk_stack hs5), hf5,
      by rw [eq]; exact fw_ew.mp ew5, by rw [eq, regKeep hm5 .r12 rfl]; exact e4c0, ?_, ?_, ?_⟩,
      ew ▸ wp, by omega, ?_, ?_⟩
    · rw [eq]; exact (hm5.regs .rbp _ rfl).trans (fw_load (fw_ew.mpr s4) (o := 32) (by simp))
    · rw [eq]; exact (hm5.regs .rbx _ rfl).trans (fw_load (fw_ew.mpr s4) (o := 40) (by simp))
    · rw [eq, regKeep hm5 .r15 rfl]; exact e4r15
    · rw [show reg st5.data .r14 = _ from hm5.regs .r14 _ rfl, eval_add64]
      change 880#64 + reg st4.data .r14 = _
      rw [e4r14, BitVec.add_comm, off_add]
    · rw [show reg st5.data .r13 = _ from hm5.regs .r13 _ rfl,
        eval_mul904 _ (by show (reg st4.data .rbp).toNat ≤ 160; rw [e4bp]; exact hn)]
      change 904 * (reg st4.data .rbp).toNat = _
      rw [e4bp, Nat.sub_zero]

end

end NativeRustcVmX64.Whir.VerifyStackedOpening
