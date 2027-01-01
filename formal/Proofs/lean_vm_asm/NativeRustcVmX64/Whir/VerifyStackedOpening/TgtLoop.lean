module

public import NativeRustcVmX64.Whir.VerifyStackedOpening.TgtBlocks

namespace NativeRustcVmX64.Whir.VerifyStackedOpening

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir NativeRustcVmX64.Vm.VerifyStackedOpening
open NativeRustcVm.Layout (columnCountW layoutBytes)

public section

/-- **The next term**: a placed claim's. -/
theorem accOf_succ {s : TState} {layout : LayoutW} {target : EW} {cs : Array ColumnClaimW}
    {value : EW} {i : Nat} (hi : i < cs.size) (hpl : (cs[i].onStack layout).isSome) :
    placedOf layout cs (i + 1) = placedOf layout cs i + 1 ∧
    ∃ hj : 1 + placedOf layout cs i < (scalesOf s layout cs).toList.length,
      accOf s layout target cs value (1 + placedOf layout cs (i + 1)) =
        accOf s layout target cs value (1 + placedOf layout cs i) +
          (scalesOf s layout cs).toList[1 + placedOf layout cs i] * cs[i].value := by
  have hps : placedOf layout cs (i + 1) = placedOf layout cs i + 1 := by
    rw [placedOf_succ hi]
    simp only [hpl, ↓reduceIte]
  have hle := placedOf_le (layout := layout) (cs := cs) i
  have hl : 1 + placedOf layout cs i < (scalesOf s layout cs).toList.length := by
    rw [length_scalesOf]; unfold cntOf; omega
  have hr : 1 + placedOf layout cs i < (valsOf layout target cs value).length := by
    rw [length_valsOf]; omega
  refine ⟨hps, hl, ?_⟩
  unfold accOf
  rw [hps, show 1 + (placedOf layout cs i + 1) = 1 + placedOf layout cs i + 1 by omega,
    dotL_take_succ hl hr]
  have hv := vals_placed (layout := layout) hi hpl target value
  rw [show placedOf layout cs i + 1 = 1 + placedOf layout cs i by omega] at hv
  obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp hv
  rw [he]

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

/-- The current scale pointer cannot equal the end while a scale remains. -/
theorem Parts.scale_ne_end (h : Parts a s layout target coefficients point slices cs z value m0)
    {j : Nat} (hj : j < cntOf layout cs) :
    off (scA m0) (8 + 24 * j) ≠ off (scA m0) (8 + 24 * cntOf layout cs) := by
  have hb : 8 + 24 * cntOf layout cs ≤ 3896 := h.sc8_le (layout := layout)
  intro he
  simp only [off, BitVec.add_comm (scA m0), BitVec.add_left_inj] at he
  have he' := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 + 24 * j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 + 24 * cntOf layout cs < 2 ^ 64)] at he'
  omega

private theorem placed_b36 (h : Parts a s layout target coefficients point slices cs z value m0)
    (hp : Placed code k) (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {i : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b36Offset))
    (ht : Tgt a s layout target cs value m0 i st.data) (hpl : (cs[i]'ht.hi |>.onStack layout).isSome)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b33Offset) → Done a s layout target cs value m0 i st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let j := 1 + placedOf layout cs i
  obtain ⟨hpos, hj, hsum⟩ := accOf_succ (s := s) (target := target) (value := value) ht.hi hpl
  have hj' : j < cntOf layout cs := (length_scalesOf ..) ▸ hj
  have he : off (scA m0) (8 + 24 * (1 + placedOf layout cs i)) ≠
      off (scA m0) (8 + 24 * cntOf layout cs) := h.scale_ne_end hj'
  let E := frameEnv m0 st.data 608 [] (fun _ ↦ 0) (Host.addrOf (k + b36Offset + b36.length)).toBitVec
  have hwf : E.WF := ht.acc.ok.wf0 h
  refine h.run hp b36_in_code (List.cons_ne_nil _ _) hpc ht.acc.ok hwf ht.acc.ok.m_reg run_b36
    (o := 8) (by decide +kernel) (by decide) fun st1 hok1 _ hm1 hpc1 ↦ ?_
  have hd1 := hm1.dmem_eq hwf rfl
  have hload : E.load 0 72 8 = off (scA m0) (8 + 24 * cntOf layout cs) :=
    fw_load ht.acc.fw (o := 72) (v := UInt64.ofBitVec (off (scA m0) (8 + 24 * cntOf layout cs))) (by simp [fwA])
  simp only [PcOk] at hpc1
  rw [eval_eq64] at hpc1
  change st1.pc = (if decide ((reg st.data .r15).toNat = (E.load 0 72 8).toNat) then _ else _) at hpc1
  rw [ht.acc.r15, hload] at hpc1
  simp only [BitVec.toNat_inj] at hpc1
  simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  let E1 := scEnv m0 st1.data j (Host.addrOf (k + b37Offset + b37.length)).toBitVec
  have hwf1 : E1.WF := hok1.sc_wf h hj'
  have hmatch : Match E1 scaleS st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hok1.fr.rsp_eval, trivial⟩ trivial trivial
    ⟨by show reg st1.data .r15 = off (scA m0) (8 + 24 * j) + 0#64
        rw [BitVec.add_zero, regKeep hm1 .r15 rfl]; exact ht.acc.r15, trivial⟩
  refine h.run hp b37_in_code (List.cons_ne_nil _ _) (hpc1.trans (by rw [Nat.add_assoc, b36_next]))
    hok1 hwf1 hmatch run_b37 (o := 8) (by decide +kernel) (by decide) fun st2 hok2 hs2 hm2 hpc2 ↦ ?_
  have hout1 : Outs a s layout cs m0 st1.data.dmem := hd1.symm ▸ ht.acc.out
  have hsc2 := scale_spill (m0 := m0) (st := st1.data) (j := j) hm2 hout1 hj
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hout2 := Outs.keep h hout1 (hm2.kept hwf1) (h.blk_stack hs2)
  have hfw1 : FW st1.data.dmem m0 (fwA m0 layout cs ++ [(120, UInt64.ofBitVec (off (layA m0) 128))]) :=
    hd1.symm ▸ ht.acc.fw.append (FW.one ht.place)
  have hfw2 := FW.block_os hwf1 hm2 rfl hfw1 [48, 56, 64, 80, 112, 72, 88, 96, 104, 120]
    rfl (by decide +kernel)
  have h15 : reg st2.data .r15 = off (scA m0) (8 + 24 * (1 + placedOf layout cs (i + 1))) := by
    rw [show reg st2.data .r15 = _ from hm2.regs .r15 _ rfl, eval_add64]
    change 24#64 + reg st1.data .r15 = _
    rw [regKeep hm1 .r15 rfl, ht.acc.r15, BitVec.add_comm, off_add, hpos]
    rw [show 8 + 24 * (1 + placedOf layout cs i) + 24 = 8 + 24 * (1 + (placedOf layout cs i + 1)) by omega]
  simp only [PcOk] at hpc2
  rw [hp.label NativeRustcVmX64.Vm.VerifyStackedOpening.label_25_at] at hpc2
  let E2 := frameEnv m0 st2.data 608 [] (fun _ ↦ 0) (Host.addrOf (k + b31Offset + b31.length)).toBitVec
  have hwf2 : E2.WF := hok2.wf0 h
  refine h.run hp b31_in_code (List.cons_ne_nil _ _) hpc2 hok2 hwf2 hok2.m_reg run_b31
    (o := 0) (by decide +kernel) (by decide) fun st3 hok3 hs3 hm3 hpc3 ↦ ?_
  have hsc3 := FW.block_os hwf2 hm3 rfl (fw_ew.mpr hsc2) [184, 192, 200] rfl (by decide +kernel)
  have hf3 := FW.block_os hwf2 hm3 rfl hfw2 [48, 56, 64, 80, 112, 72, 88, 96, 104, 120]
    rfl (by decide +kernel)
  have hout3 := Outs.keep h hout2 (hm3.kept hwf2) (h.blk_stack hs3)
  have kr3 : ∀ r ∈ [Reg64.r12, .rbp, .rbx, .r14, .r13], reg st3.data r = reg st.data r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact (regKeep hm3 _ rfl).trans ((regKeep hm2 _ rfl).trans (regKeep hm1 _ rfl))
  have e3dx : reg st3.data .rdx = off (clA m0) (8 + 904 * i + 880) :=
    (hm3.regs .rdx _ rfl).trans ((regKeep hm2 .r14 rfl).trans ((regKeep hm1 .r14 rfl).trans ht.r14))
  have e3si : reg st3.data .rsi = off (fb m0) 184 := hm3.regs .rsi _ rfl
  have hN : 608 + ewMulStack ≤ verifyStackedOpeningStack := by decide
  have hi := ht.hi
  have hn := h.n_le
  have hv : NativeRustcVm.EWAt st3.data.dmem (reg st3.data .rdx) cs[i].value := by
    rw [e3dx, ← off_off]
    exact ((hok3.cl h).claims _ hi).value
  have hright : EWArgOk st3.data (off (clA m0) (8 + 904 * i + 880)) ewMulStack :=
    h.ew_arg_input hok3 (r := ⟨clA m0, NativeRustcVm.Layout.claimsBytes⟩) (o := 8 + 904 * i + 880)
      hN mem_cl (by change 8 + 904 * i + 880 + 24 ≤ 144648; omega)
  refine h.mul hmul hok3 hpc3 (o := 392) (by decide) (by decide) (hm3.regs .rdi _ rfl)
    (e3si ▸ h.ew_arg_local hok3 (by decide) (by decide) hN) (e3dx ▸ hright) ?_
  intro st4 hpc4 hok4 hprod hsv4 hs4 hf4
  rw [e3si, NativeRustcVm.ewOf_of_ewAt (fw_ew.mp hsc3), NativeRustcVm.ewOf_of_ewAt hv] at hprod
  have hfw4 := hf3.call_local (by decide : 392 + 24 ≤ 616) hf4 (by
    intro p hp
    simp only [fwA, fwL, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [Prod.fst]; decide))
  have hout4 := Outs.keep h hout3 hsv4.2 hs4
  have kr4 : ∀ r ∈ [Reg64.r12, .rbp, .rbx, .r14, .r13], reg st4.data r = reg st.data r := by
    intro r hr
    have hs : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (hsv4.1 r hs).trans (kr3 r hr)
  let E4 := frameEnv m0 st4.data 608 [] (fun _ ↦ 0) (Host.addrOf (k + b32Offset + b32.length)).toBitVec
  have hwf4 : E4.WF := hok4.wf0 h
  refine h.run hp b32_in_code (List.cons_ne_nil _ _) (hpc4.trans (by rw [Nat.add_assoc, b31_next]))
    hok4 hwf4 hok4.m_reg run_b32 (o := 8) (by decide +kernel) (by decide) fun st5 hok5 hs5 hm5 hpc5 ↦ ?_
  have hwprod := fw_ew.mpr hprod
  let term := (scalesOf s layout cs).toList[j]'hj * cs[i].value
  have l0 : E4.load 0 392 8 = term.c0.toBitVec := fw_load hwprod (o := 392) (v := term.c0) (by simp [term]; rfl)
  have l1 : E4.load 0 400 8 = term.c1.toBitVec := fw_load hwprod (o := 400) (v := term.c1) (by simp [term]; rfl)
  have l2 : E4.load 0 408 8 = term.c2.toBitVec := fw_load hwprod (o := 408) (v := term.c2) (by simp [term]; rfl)
  let next := accOf s layout target cs value (1 + placedOf layout cs (i + 1))
  have g0 : (Sym.bin .xor .W64 (.reg .r12) (.load 0 392 8)).eval E4 = next.c0.toBitVec := by
    rw [eval_xor64]
    change reg st4.data .r12 ^^^ E4.load 0 392 8 = _
    rw [kr4 .r12 (by simp), ht.acc.r12, l0, show next = _ from hsum]
    rfl
  have g1 : (Sym.bin .xor .W64 (.reg .rbp) (.load 0 400 8)).eval E4 = next.c1.toBitVec := by
    rw [eval_xor64]
    change reg st4.data .rbp ^^^ E4.load 0 400 8 = _
    rw [kr4 .rbp (by simp), ht.acc.rbp, l1, show next = _ from hsum]
    rfl
  have g2 : (Sym.bin .xor .W64 (.reg .rbx) (.load 0 408 8)).eval E4 = next.c2.toBitVec := by
    rw [eval_xor64]
    change reg st4.data .rbx ^^^ E4.load 0 408 8 = _
    rw [kr4 .rbx (by simp), ht.acc.rbx, l2, show next = _ from hsum]
    rfl
  have w0 := fw_write hm5 (o := 24) (by decide) (v := .bin .xor .W64 (.reg .r12) (.load 0 392 8)) (by decide +kernel)
  have w1 := fw_write hm5 (o := 32) (by decide) (v := .bin .xor .W64 (.reg .rbp) (.load 0 400 8)) (by decide +kernel)
  have w2 := fw_write hm5 (o := 40) (by decide) (v := .bin .xor .W64 (.reg .rbx) (.load 0 408 8)) (by decide +kernel)
  have hw5 : NativeRustcVm.EWAt st5.data.dmem (off (fb m0) 24) next := by
    change NativeRustcVm.WordAt st5.data.dmem (off (fb m0) 24) (.ofBitVec ((Sym.bin .xor .W64 (.reg .r12) (.load 0 392 8)).eval E4)) at w0
    change NativeRustcVm.WordAt st5.data.dmem (off (fb m0) 32) (.ofBitVec ((Sym.bin .xor .W64 (.reg .rbp) (.load 0 400 8)).eval E4)) at w1
    change NativeRustcVm.WordAt st5.data.dmem (off (fb m0) 40) (.ofBitVec ((Sym.bin .xor .W64 (.reg .rbx) (.load 0 408 8)).eval E4)) at w2
    rw [g0, UInt64.ofBitVec_toBitVec] at w0
    rw [g1, UInt64.ofBitVec_toBitVec] at w1
    rw [g2, UInt64.ofBitVec_toBitVec] at w2
    exact fw_ew.mp (FW.cons w0 (FW.cons w1 (FW.one w2)))
  have hf5 := FW.block_os hwf4 hm5 rfl hfw4 [48, 56, 64, 80, 112, 72, 88, 96, 104, 120] rfl (by decide +kernel)
  simp only [PcOk] at hpc5
  refine cont st5 (hpc5.trans (by rw [Nat.add_assoc, b32_next]))
    ⟨⟨hok5, Outs.keep h hout4 (hm5.kept hwf4) (h.blk_stack hs5), hf5.left, hw5,
      (hm5.regs .r12 _ rfl).trans g0, (hm5.regs .rbp _ rfl).trans g1, (hm5.regs .rbx _ rfl).trans g2,
      (regKeep hm5 .r15 rfl).trans ((hsv4.1 .r15 rfl).trans ((regKeep hm3 .r15 rfl).trans h15))⟩,
      hf5.right.get List.mem_cons_self, hi,
      (regKeep hm5 .r14 rfl).trans ((kr4 .r14 (by simp)).trans ht.r14),
      (regKeep hm5 .r13 rfl).symm ▸ (kr4 .r13 (by simp)).symm ▸ ht.r13⟩

private theorem tgt_step (h : Parts a s layout target coefficients point slices cs z value m0)
    (hp : Placed code k) (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {i : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b34Offset))
    (ht : Tgt a s layout target cs value m0 i st.data) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b33Offset) → Done a s layout target cs value m0 i st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hi := ht.hi
  let E := clEnv m0 st.data i (Host.addrOf (k + b34Offset + b34.length)).toBitVec
  have hwf : E.WF := ht.acc.ok.cl_wf h hi
  refine h.run hp b34_in_code (List.cons_ne_nil _ _) hpc ht.acc.ok hwf (clMatch ht.acc.ok ht.r14) run_b34
    (o := 8) (by decide +kernel) (by decide) fun st1 hok1 hs1 hm1 hpc1 ↦ ?_
  have ha1 := ht.acc.blk h hwf hm1 hok1 hs1 rfl (by decide +kernel) (by decide +kernel)
  have hd1 := hm1.dmem_eq hwf rfl
  have ht1 : Tgt a s layout target cs value m0 i st1.data :=
    ⟨ha1, hd1.symm ▸ ht.place, hi, (regKeep hm1 .r14 rfl).trans ht.r14,
      (regKeep hm1 .r13 rfl).symm ▸ ht.r13⟩
  have hcol : (E.load 1 0 8).toNat = cs[i].column := ht.acc.ok.col_load h hi
  have ec : (reg st1.data .rax).toNat = cs[i].column := (congrArg BitVec.toNat (hm1.regs .rax _ rfl)).trans hcol
  have hskip : ∀ d : MachineData, Tgt a s layout target cs value m0 i d →
      ¬ (cs[i]'hi |>.onStack layout).isSome → Done a s layout target cs value m0 i d := by
    intro d hh he
    exact ⟨hh.acc.congr (by rw [placedOf_succ hi, ite_eq_right he, Nat.add_zero]), hh.place, hi, hh.r14, hh.r13⟩
  simp only [PcOk] at hpc1
  rw [eval_gt _ (by decide)] at hpc1
  change st1.pc = (if decide (lit% (columnCountW - 1) < (E.load 1 0 8).toNat) then _ else _) at hpc1
  rw [hcol] at hpc1
  by_cases hc : lit% (columnCountW - 1) < cs[i].column
  · simp only [hc, decide_true, ↓reduceIte] at hpc1
    rw [hp.label NativeRustcVmX64.Vm.VerifyStackedOpening.label_26_at] at hpc1
    refine cont st1 hpc1 (hskip _ ht1 ?_)
    rw [onStack_isSome (hok1.lay h)]
    change ¬ (decide (cs[i].column < lit% columnCountW) && _) = true
    simp [show ¬ cs[i].column < lit% columnCountW by omega]
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    let E1 := frameEnv m0 st1.data 608 [(layA m0, lit% layoutBytes)] (fun _ ↦ 0)
      (Host.addrOf (k + b35Offset + b35.length)).toBitVec
    have hl := (h.ins _ mem_lay).1
    have hwf1 : E1.WF := hok1.wf1 h hl.1.1 hl.1.2 hl.2
    have hw : E1.load 0 120 8 = off (layA m0) 128 := fw_load (FW.one ht1.place) (o := 120) List.mem_cons_self
    have hm : Match E1 place2S st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hok1.fr.rsp_eval, trivial⟩ trivial
      ⟨by show ((t3 (.reg .rax)).eval E1).toNat < lit% (3 * columnCountW - 2)
          rw [toNat_t3 _ (by show (reg st1.data .rax).toNat < _; omega)]
          show 3 * (reg st1.data .rax).toNat < lit% (3 * columnCountW - 2)
          omega, trivial⟩
      ⟨by show E1.load 0 120 8 = off (layA m0) 128; exact hw, trivial⟩
    refine h.run hp b35_in_code (List.cons_ne_nil _ _) (hpc1.trans (by rw [Nat.add_assoc, b34_next]))
      hok1 hwf1 hm run_b35 (o := 8) (by decide +kernel) (by decide) fun st2 hok2 hs2 hm2 hpc2 ↦ ?_
    have ha2 := ha1.blk h hwf1 hm2 hok2 hs2 rfl (by decide +kernel) (by decide +kernel)
    have hd2 := hm2.dmem_eq hwf1 rfl
    have ht2 : Tgt a s layout target cs value m0 i st2.data :=
      ⟨ha2, hd2.symm ▸ ht1.place, hi, (regKeep hm2 .r14 rfl).trans ht1.r14,
        (regKeep hm2 .r13 rfl).symm ▸ ht1.r13⟩
    let p := off (layA m0) (128 + 24 * cs[i].column)
    let w := NativeRustcVm.wordOf st1.data.dmem p
    have hload : E1.load 1 (128 + 24 * cs[i].column) 8 = w.toBitVec :=
      load_ofMachine (r := 1) rfl (NativeRustcVm.wordAt_of_mapped
        (mapped_off (Mapped.keeps hl.1.1 hok1.fr.kept)
          (by change 128 + 24 * cs[i].column + 8 ≤ lit% layoutBytes; omega)))
    have hidx : ((Sym.bin .mul .W64 (t3 (.reg .rax)) (.lit 8)).eval E1).toNat = 24 * cs[i].column :=
      (toNat_idx _ (by show (reg st1.data .rax).toNat < _; omega)).trans (by
        change 24 * (reg st1.data .rax).toNat = _
        rw [ec])
    have hpl : (cs[i].onStack layout).isSome = (w != 0) := by
      rw [onStack_isSome (hok1.lay h)]
      change (decide (cs[i].column < lit% columnCountW) && w != 0) = _
      simp [show cs[i].column < lit% columnCountW by omega]
    simp only [PcOk] at hpc2
    rw [eval_eq64] at hpc2
    change st2.pc = (if decide ((E1.load 1
      (128 + ((Sym.bin .mul .W64 (t3 (.reg .rax)) (.lit 8)).eval E1).toNat) 8).toNat = 0)
      then _ else _) at hpc2
    rw [hidx, hload, show (0 : Nat) = (0#64).toNat from rfl] at hpc2
    simp only [BitVec.toNat_inj, u64_bv0] at hpc2
    by_cases hw0 : w = 0
    · simp only [hw0, decide_true, ↓reduceIte] at hpc2
      rw [hp.label NativeRustcVmX64.Vm.VerifyStackedOpening.label_26_at] at hpc2
      exact cont st2 hpc2 (hskip _ ht2 (by simp [hpl, hw0]))
    · simp only [hw0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
      exact placed_b36 h hp hmul (hpc2.trans (by rw [Nat.add_assoc, b35_next])) ht2 (by simp [hpl, hw0]) cont

/-- **The target's loop**: from the head before claim `i`, to `b39`. -/
theorem tgt_run (h : Parts a s layout target coefficients point slices cs z value m0)
    (hp : Placed code k) (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {R : MachineState → Prop}
    (fin : ∀ st', st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.VerifyStackedOpening.b39Offset) →
      Acc a s layout target cs value m0 cs.size st'.data → Eventually (step1 Host.exe) R st') :
    ∀ d i (st : MachineState), cs.size - i = d → st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.VerifyStackedOpening.b34Offset) →
      Tgt a s layout target cs value m0 i st.data → Eventually (step1 Host.exe) R st := by
  intro d
  induction d with
  | zero => intro i st hd _ ht; have := ht.hi; omega
  | succ d ih =>
    intro i st hd hpc ht
    exact tgt_step h hp hmul hpc ht fun st1 hpc1 hD ↦ mid_b33 h hp hpc1 hD
      (fun st2 hpc2 ht2 ↦ ih (i + 1) st2 (by omega) hpc2 ht2) fin

end

end NativeRustcVmX64.Whir.VerifyStackedOpening
