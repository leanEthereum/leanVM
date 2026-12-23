module

public import Bridge.NativeRustcVmArm.Code.Vm.SubspaceAtTable.Names
public import NativeRustcVmArm.Whir.InducedWeight.Inner

/-! Read one query, evaluate its `What`s, accumulate its product, and advance the power of λ. -/

namespace NativeRustcVmArm.Whir.InducedWeight

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.InducedWeight NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (EWAt wordOf ewOf)
open NativeRustcVm.Transcript (off)

public section

private theorem ite_min (a b : BitVec 64) :
    (if a.ult b = true then a else b).toNat = min a.toNat b.toNat := by
  rw [bv_ult_toNat]
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true, ↓reduceIte]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem skip_product (a b : BitVec 64) (ha : a.toNat ≤ 31) :
    ((if (!((if a.ult b = true then a else b) == 0#64)) = true then !a.ult 31#64 else true) &&
      !(if (!((if a.ult b = true then a else b) == 0#64)) = true then a == 31#64 else false)) =
      decide (min a.toNat b.toNat = 0) := by
  have hm := ite_min a b
  generalize (if a.ult b = true then a else b) = c at hm ⊢
  rw [bv_beq_toNat, hm, bv_ult_toNat, bv_beq_toNat]
  by_cases h0 : min a.toNat b.toNat = 0
  · simp [h0]
  · by_cases h31 : a.toNat = 31
    · simp [h31]
    · simp [h0, h31]
      omega

theorem region0 {m st : MachineData} {rs : List (BitVec 64 × Nat)} :
    (Env.ofMachine st ((fb m, 1296) :: rs)).regions[0]? = some (a m 0, 1296) := by
  change some (fb m, 1296) = some (fb m + 0#64, 1296); rw [BitVec.add_zero]

theorem query_eq {m st : MachineData} (h : InducedWeightPre m) (hf : Fr m st) {j : Nat}
    (hj : j < count m) : wordOf st.dmem (qa m j) = (queries m).getD j 0 := by
  have hqin : WhirIn m (qa m j) 8 inducedWeightStack := WhirIn.sub h.2.2.1 (by unfold count at hj; omega)
  rw [NativeRustcVm.wordOf_congr (hf.get?_arg h.1 hqin (by simp))]
  have hj' : j < (queries m).size := by simpa
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Option.getD_some]
  simp [queries, qa, wordSlice, off]

private theorem end_query {m : MachineData} (h : InducedWeightPre m) {j : Nat} (hj : j < count m) :
    (qa m (j + 1) == qa m (count m)) = decide (j + 1 = count m) := by
  have hn : m.regs.X2.toBitVec.toNat + 8 * count m ≤ 2 ^ 64 := h.2.2.1.1.2
  have hn' : 8 * (j + 1) < 2 ^ 64 ∨ j + 1 = count m := by omega
  by_cases he : j + 1 = count m
  · simp [he]
  · have hjlt : 8 * (j + 1) < 2 ^ 64 := hn'.resolve_right he
    rw [decide_eq_false he]
    apply beq_eq_false_iff_ne.mpr
    intro eq
    unfold qa off at eq
    have hb := congrArg BitVec.toNat ((bv_add_left_cancel _ _ _).mp eq)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjlt] at hb
    rcases Nat.lt_or_eq_of_le (show 8 * count m ≤ 2 ^ 64 by omega) with hh | hh
    · rw [Nat.mod_eq_of_lt hh] at hb; omega
    · rw [hh, Nat.mod_self] at hb; omega

variable [Host] {k : Nat}

private theorem factors (hp : Placed code k)
    (hkmul : Spec (label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} (hS : InducedWeightPre m) {j : Nat} {s : MachineState}
    (pc8 : s.pc = Host.addrOf (k + b8Offset)) (h : Running m s.data j) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b5Offset) ∧ Acc m s'.data j) s := by
  obtain ⟨wf, mt⟩ := frame_env hS.1 h.fr
  let e := Env.ofMachine s.data [(fb m, 1296)]
  have ht := loadW (env := e) rfl rfl h.values.2.1
  have hpointLen := loadW (env := e) rfl rfl h.fx.pn
  obtain ⟨h0, h1, h2⟩ := loadC (env := e) rfl rfl h.power
  have hsize : (what m j).toList.length.toUInt64.toNat = (what m j).size :=
    natCast_toUInt64_toNat (by have hh : (what m j).toList.length ≤ 31 := h.values.1; omega)
  refine exec_at (inf hp b8_in_code (by simp [b8])) run_b8 wf pc8 mt fun s1 mat1 pc1 ↦ ?_
  have hb8 := after_eq run_b8 ▸ b8_keeps
  have hf1 := block_fr hS.1 h.fr mt mat1 wf rfl hb8.1 (o := 0) region0 (by native_decide) (by native_decide)
    (fun w hw ↦ ⟨(hb8.2 w hw).1, (hb8.2 w hw).2.2⟩)
  have hk := block_keep wf mat1 rfl hS.1 (o := 0) (lo := 8) (hi := 1112) region0 (by native_decide) (by native_decide)
    (fun w hw ↦ ⟨(hb8.2 w hw).1, Or.inl (by have := (hb8.2 w hw).2.1; omega)⟩)
  have hrun : Running m s1.data j :=
    ⟨hf1, h.fx.keep (fun i hi hi' ↦ hk i hi (by omega)), h.hj, (mat1.regs .X23 _ rfl).trans h.qp,
      (sumReg_congr (UInt64.toBitVec_inj.mp (mat1.regs .X21 _ rfl)) (UInt64.toBitVec_inj.mp (mat1.regs .X19 _ rfl))
        (UInt64.toBitVec_inj.mp (mat1.regs .X29 _ rfl))).trans h.sum,
      hk.ew (by native_decide) (by native_decide) h.power, hk.what (by native_decide) (by native_decide) h.values⟩
  have hd : C m s1.data 1112 (prod m j 0) := by
    have hw := KeccakGkr.Match.ewAt_write mat1 (r := 0) (o := 1112) rfl (by native_decide)
      (v0 := .load 0 1088 8) (v1 := .load 0 1096 8) (v2 := .load 0 1104 8) (by native_decide) (by native_decide) (by native_decide)
    sym_simp at hw
    rw [h0, h1, h2] at hw
    unfold prod; rw [indProd_zero]; exact hw
  have hx22 : s1.data.regs.X22.toNat = len m j := by
    change (s1.data.regs.getXReg .X22).toBitVec.toNat = _
    have he := mat1.regs .X22 _ rfl
    sym_simp at he
    rw [he, ht, hpointLen, ite_min, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, hsize, len, point_size, min_comm]
  have ht31 : (what m j).toList.length.toUInt64.toBitVec.toNat ≤ 31 := by
    rw [UInt64.toNat_toBitVec, hsize, what_size]; exact h.fx.size
  simp only [PcOk] at pc1
  sym_simp at pc1
  rw [ht, hpointLen, skip_product _ _ ht31, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, hsize,
    min_comm, ← point_size, ← len] at pc1
  by_cases he : len m j = 0
  · exact Eventually.done _ ⟨by simpa only [he, decide_true, ↓reduceIte, hp.label (j := b5Offset) label_3_at] using pc1,
      hrun, by rw [he]; exact hd⟩
  · have pc9 : s1.pc = Host.addrOf (k + b9Offset) := by
      simpa only [he, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b8_next] using pc1
    obtain ⟨wf1, mt1⟩ := frame_env hS.1 hf1
    let e1 := Env.ofMachine s1.data [(fb m, 1296)]
    have hpp := loadW (env := e1) rfl rfl hrun.fx.pp
    have hwp := loadW (env := e1) rfl rfl hrun.fx.wp
    refine exec_at (inf hp b9_in_code (by simp [b9])) run_b9 wf1 pc9 mt1 fun s2 mat2 pc2 ↦ ?_
    have hb9 := after_eq run_b9 ▸ b9_keeps
    have hf2 := hf1.of_regs mt1 mat2 wf1 rfl hb9.1 hb9.2
    have hd2 : s2.data.dmem = s1.data.dmem := mat2.dmem_eq wf1 hb9.2
    have hr2 : Running m s2.data j :=
      ⟨hf2, hrun.fx.keep (dmem_keep hd2), hrun.hj, (mat2.regs .X23 _ rfl).trans hrun.qp,
        (sumReg_congr (UInt64.toBitVec_inj.mp (mat2.regs .X21 _ rfl)) (UInt64.toBitVec_inj.mp (mat2.regs .X19 _ rfl))
          (UInt64.toBitVec_inj.mp (mat2.regs .X29 _ rfl))).trans hrun.sum,
        (dmem_keep hd2).ew (lo := 1088) (hi := 1112) (by native_decide) (by native_decide) hrun.power,
        by rw [hd2]; exact hrun.values⟩
    have pc10 : s2.pc = Host.addrOf (k + b10Offset) := by simpa only [PcOk, Nat.add_assoc, b9_next] using pc2
    refine inner_run hp hkmul hmul hS (j := j) (i := 0) pc10 ⟨hr2, by omega, ?_, ?_, ?_, ?_⟩
    · exact (mat2.regs .X24 _ rfl).trans (hpp.trans (BitVec.add_zero _).symm)
    · refine (mat2.regs .X25 _ rfl).trans ?_
      sym_simp; rw [hwp]; rfl
    · rw [show s2.data.regs.X22 = s1.data.regs.X22 from UInt64.toBitVec_inj.mp (mat2.regs .X22 _ rfl), hx22, Nat.sub_zero]
    · exact (dmem_keep hd2).ew (lo := 1112) (hi := 1136) (by native_decide) (by native_decide) hd

/-- Read the next query and form its product. -/
theorem outer_product (hp : Placed code k)
    (hsat : Spec (label NativeRustcVmArm.Vm.SubspaceAtTable.entryLabel) SubspaceAtTablePre SubspaceAtTablePost)
    (hkmul : Spec (label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} (hpre : InducedWeightPre m) {j : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b7Offset)) (h : Outer m s.data j) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b5Offset) ∧ Acc m s'.data j) s := by
  have hS := hpre.1
  have hA := stk.2.2.1
  let e := Env.ofMachine s.data [(fb m, 1296), (qa m j, 8)]
  have hqin : WhirIn m (qa m j) 8 inducedWeightStack := WhirIn.sub hpre.2.2.1 (by have := h.hj; unfold count at *; omega)
  obtain ⟨hm, hn, -⟩ := frame_ok hS stk.1
  have wf : e.WF := Env.wf_of ⟨⟨fun i hi ↦ h.fr.kept _ (hm i hi), hn⟩, h.fr.readable hqin.1, trivial⟩
    (List.pairwise_pair.mpr (apart_frame hqin.2 stk.1 hS.2.1).symm)
  have mt : Match e queryS s.data := match_ofMachine
    ⟨rfl, fun _ ↦ frame_aligned hS stk.1 rfl, rfl, fun h ↦ absurd h (by native_decide), trivial⟩
    (by rw [h.fr.sp]; simp [Sym.eval])
    ⟨by change s.data.regs.X23.toBitVec = qa m j + 0#64; rw [h.qp, BitVec.add_zero], trivial⟩ trivial trivial trivial
  have ht := loadW (env := e) rfl rfl h.fx.tn
  have ha := loadW (env := e) rfl rfl h.fx.tp
  have hnum : (table m).size.toUInt64.toNat = (table m).size := natCast_toUInt64_toNat (by have := h.fx.size; omega)
  refine exec_at (inf hp b7_in_code (by simp [b7])) run_b7 wf hpc mt fun s1 mat1 pc1 ↦ ?_
  have hb7 := after_eq run_b7 ▸ b7_keeps
  have hf1 := h.fr.of_regs mt mat1 wf rfl hb7.1 hb7.2
  have hd1 : s1.data.dmem = s.data.dmem := mat1.dmem_eq wf hb7.2
  have h0 : s1.data.regs.X0.toBitVec = a m 576 := by refine (mat1.regs .X0 _ rfl).trans ?_; sym_simp; rfl
  have h1 : s1.data.regs.X1.toBitVec = a m 80 := (mat1.regs .X1 _ rfl).trans ha
  have h2 : s1.data.regs.X2 = (table m).size.toUInt64 := UInt64.toBitVec_inj.mp ((mat1.regs .X2 _ rfl).trans ht)
  have h3 : s1.data.regs.X3 = (queries m).getD j 0 := UInt64.toBitVec_inj.mp <| by
    refine (mat1.regs .X3 _ rfl).trans ?_; sym_simp
    rw [load8_eq, show e.base 1 = qa m j from rfl, NativeRustcVm.addr_add_zero]
    exact congrArg UInt64.toBitVec (query_eq hpre h.fr h.hj)
  have hx23 : s1.data.regs.X23.toBitVec = qa m (j + 1) := by
    refine (mat1.regs .X23 _ rfl).trans ?_; sym_simp
    change qa m j + 8#64 = qa m (j + 1)
    unfold qa off; rw [addr_add, Nat.mul_succ]
  have pre1 : SubspaceAtTablePre s1.data := by
    refine ⟨hf1.stackOk hS rfl hA, ?_⟩
    rw [h0, h1, h2, hnum]
    have hl := h.fx.size
    refine ⟨hl, frameIn hS hf1 (o := 80) (by omega) hA, frameIn hS hf1 (o := 576) (by native_decide) hA, ?_⟩
    exact (NativeRustcVm.apart_of_le hn (o := 80) (n := 16 * (table m).size) (o' := 576) (n' := 256)
      (by omega) (by native_decide) (Or.inl (by omega))).symm
  refine call_then pc1 hsat pre1 fun s2 pc2 ⟨hv, hc, hs⟩ ↦ ?_
  have htval : (pairsOf s1.data.dmem s1.data.regs.X1.toBitVec s1.data.regs.X2.toNat).toArray = table m := by
    rw [h1, h2, hnum, hd1]
    exact congrArg List.toArray (pairsOf_of_pairsAt h.fx.items)
  rw [h0, htval, h3] at hv
  rw [h0] at hc
  have hf2 := call_out hS hf1 hA (o := 576) (n := 256) (by native_decide) hc hs
  have keep : Keep m s1.data s2.data 8 576 := call_keep hS hf1 hA (o := 576) (n := 256) (by native_decide) (by native_decide) (by native_decide) hc
  have kp : Keep m s1.data s2.data 1088 1112 := call_keep hS hf1 hA (o := 576) (n := 256) (by native_decide) (by native_decide) (by native_decide) hc
  refine factors hp hkmul hmul hpre pc2 ⟨hf2, (h.fx.keep (dmem_keep hd1)).keep keep, h.hj,
    (congrArg UInt64.toBitVec (hs.1 .X23 rfl)).trans hx23, ?_,
    kp.ew (by native_decide) (by native_decide) ((dmem_keep hd1).ew (lo := 1088) (hi := 1112) (by native_decide) (by native_decide) h.power), hv⟩
  exact (sumReg_congr ((hs.1 .X21 rfl).trans (UInt64.toBitVec_inj.mp (mat1.regs .X21 _ rfl)))
    ((hs.1 .X19 rfl).trans (UInt64.toBitVec_inj.mp (mat1.regs .X19 _ rfl)))
    ((hs.1 .X29 rfl).trans (UInt64.toBitVec_inj.mp (mat1.regs .X29 _ rfl)))).trans h.sum

/-- Add this query and advance λ's power before the next iteration or the return. -/
theorem sum_step (hp : Placed code k)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} (hpre : InducedWeightPre m) {j : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b5Offset)) (h : Acc m s.data j) :
    Eventually (step1 Host.exe) (fun s' ↦ (s'.pc = Host.addrOf (k + b17Offset) ∧ Done m s'.data) ∨
      (s'.pc = Host.addrOf (k + b7Offset) ∧ Outer m s'.data (j + 1))) s := by
  have hS := hpre.1
  have hmu := stk.2.2.2.1
  obtain ⟨wf, mt⟩ := frame_env hS h.run.fr
  let e := Env.ofMachine s.data [(fb m, 1296)]
  obtain ⟨h0, h1, h2⟩ := loadC (env := e) rfl rfl h.product
  have hlambda := loadW (env := e) rfl rfl h.run.fx.lp
  have hj : j < (queries m).size := by simpa using h.run.hj
  have htot : tot m (j + 1) = ((tot m j).1 + prod m j (len m j), (tot m j).2 * lambda m) := by
    unfold tot; rw [indTot_succ _ _ _ _ hj]
    have he : (queries m).getD j 0 = (queries m)[j] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
    simp only [prod, tot, len, what, he]
  refine exec_at (inf hp b5_in_code (by simp [b5])) run_b5 wf hpc mt fun s1 mat1 pc1 ↦ ?_
  have hb5 := after_eq run_b5 ▸ b5_keeps
  have hf1 := h.run.fr.of_regs mt mat1 wf rfl hb5.1 hb5.2
  have hd1 : s1.data.dmem = s.data.dmem := mat1.dmem_eq wf hb5.2
  have hx0 : s1.data.regs.X0.toBitVec = a m 1136 := by refine (mat1.regs .X0 _ rfl).trans ?_; sym_simp; rfl
  have hx1 : s1.data.regs.X1.toBitVec = a m 1088 := by refine (mat1.regs .X1 _ rfl).trans ?_; sym_simp; rfl
  have hx2 : s1.data.regs.X2.toBitVec = m.regs.X4.toBitVec := (mat1.regs .X2 _ rfl).trans hlambda
  have hsum : sumReg s1.data = (tot m (j + 1)).1 := by
    have hr0 : s1.data.regs.X21 = (sumReg s.data).c0 ^^^ (prod m j (len m j)).c0 := UInt64.toBitVec_inj.mp <| by
      refine (mat1.regs .X21 _ rfl).trans ?_; sym_simp; rw [h0, UInt64.toBitVec_xor, BitVec.xor_comm]; rfl
    have hr1 : s1.data.regs.X19 = (sumReg s.data).c1 ^^^ (prod m j (len m j)).c1 := UInt64.toBitVec_inj.mp <| by
      refine (mat1.regs .X19 _ rfl).trans ?_; sym_simp; rw [h1, UInt64.toBitVec_xor, BitVec.xor_comm]; rfl
    have hr2 : s1.data.regs.X29 = (sumReg s.data).c2 ^^^ (prod m j (len m j)).c2 := UInt64.toBitVec_inj.mp <| by
      refine (mat1.regs .X29 _ rfl).trans ?_; sym_simp; rw [h2, UInt64.toBitVec_xor, BitVec.xor_comm]; rfl
    rw [htot, ← h.run.sum]
    change sumReg s1.data = EW.add (sumReg s.data) (prod m j (len m j))
    unfold EW.add
    change EW.mk s1.data.regs.X21 s1.data.regs.X19 s1.data.regs.X29 = _
    rw [hr0, hr1, hr2]
  have pre1 : EWMulPre s1.data := by
    refine ⟨hf1.stackOk hS rfl hmu, ?_⟩
    rw [hx0, hx1, hx2]
    have p0 := frameIn hS hf1 (o := 1136) (n := 24) (by native_decide) hmu
    have p1 := frameIn hS hf1 (o := 1088) (n := 24) (by native_decide) hmu
    have p2 := extIn hS hf1 hmu hpre.2.2.2.1
    exact ⟨p0.1, p0.2, p1.1, p1.2, p2.1, p2.2⟩
  have hl : EWAt s1.data.dmem m.regs.X4.toBitVec (lambda m) := by
    rw [hd1]
    have hlambdaIn := hpre.2.2.2.1
    have hk := h.run.fr.get?_arg hS hlambdaIn (by simp)
    have hx : ewOf s.data.dmem m.regs.X4.toBitVec = lambda m := NativeRustcVm.ewOf_congr hk
    rw [← hx]
    exact NativeRustcVm.ewAt_of_mapped (h.run.fr.readable hlambdaIn.1).1
  refine call_then pc1 hmul pre1 fun s2 pc2 ⟨hm2, hc2, hs2⟩ ↦ ?_
  have hp2 := hm2 _ _ (by rw [hx1]; exact (dmem_keep hd1).ew (lo := 1088) (hi := 1112) (by native_decide) (by native_decide) h.run.power)
    (by rw [hx2]; exact hl)
  rw [hx0, ← show (tot m (j + 1)).2 = (tot m j).2 * lambda m from congrArg Prod.snd htot] at hp2
  rw [hx0] at hc2
  have hc2 := changes_out hc2
  have hf2 := call_out hS hf1 hmu (o := 1136) (n := 24) (by native_decide) hc2 hs2
  have hk12 : Keep m s1.data s2.data 8 576 := call_keep hS hf1 hmu (o := 1136) (n := 24) (by native_decide) (by native_decide) (by native_decide) hc2
  have hfx := (h.run.fx.keep (dmem_keep hd1)).keep hk12
  have hqp : s2.data.regs.X23.toBitVec = qa m (j + 1) :=
    (congrArg UInt64.toBitVec (hs2.1 .X23 rfl)).trans ((mat1.regs .X23 _ rfl).trans h.run.qp)
  have hsu := (sumReg_congr (hs2.1 .X21 rfl) (hs2.1 .X19 rfl) (hs2.1 .X29 rfl)).trans hsum
  obtain ⟨wf2, mt2⟩ := frame_env hS hf2
  let e2 := Env.ofMachine s2.data [(fb m, 1296)]
  obtain ⟨hw0, hw1, hw2⟩ := loadC (env := e2) rfl rfl hp2
  have hend := loadW (env := e2) rfl rfl hfx.qe
  refine exec_at (inf hp b6_in_code (by simp [b6])) run_b6 wf2 pc2 mt2 fun s3 mat3 pc3 ↦ ?_
  have hb6 := after_eq run_b6 ▸ b6_keeps
  have hf3 := block_fr hS hf2 mt2 mat3 wf2 rfl hb6.1 (o := 0) region0 (by native_decide) (by native_decide)
    (fun w hw ↦ ⟨(hb6.2 w hw).1, (hb6.2 w hw).2.2⟩)
  have hk := block_keep wf2 mat3 rfl hS (o := 0) (lo := 8) (hi := 576) region0 (by native_decide) (by native_decide)
    (fun w hw ↦ ⟨(hb6.2 w hw).1, Or.inl (by have := (hb6.2 w hw).2.1; omega)⟩)
  have hsu3 := (sumReg_congr (UInt64.toBitVec_inj.mp (mat3.regs .X21 _ rfl)) (UInt64.toBitVec_inj.mp (mat3.regs .X19 _ rfl))
    (UInt64.toBitVec_inj.mp (mat3.regs .X29 _ rfl))).trans hsu
  simp only [PcOk] at pc3
  sym_simp at pc3
  rw [hend] at pc3
  change s3.pc = (if (s2.data.regs.X23.toBitVec == qa m (count m)) = true then _ else _) at pc3
  rw [hqp, end_query hpre h.run.hj] at pc3
  by_cases he : j + 1 = count m
  · refine Eventually.done _ (.inl ⟨?_, hf3, hk.word (by native_decide) (by native_decide) hfx.out, ?_⟩)
    · simpa only [he, decide_true, ↓reduceIte, hp.label (j := b17Offset) label_8_at] using pc3
    · rw [← he]; exact hsu3
  · refine Eventually.done _ (.inr ⟨?_, hf3, hfx.keep hk, by have := h.run.hj; omega,
      (mat3.regs .X23 _ rfl).trans hqp, hsu3, ?_⟩)
    · simpa only [he, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b6_next] using pc3
    · have h' := KeccakGkr.Match.ewAt_write mat3 (r := 0) (o := 1088) rfl (by native_decide)
        (v0 := .load 0 1136 8) (v1 := .load 0 1144 8) (v2 := .load 0 1152 8) (by native_decide) (by native_decide) (by native_decide)
      sym_simp at h'
      rw [hw0, hw1, hw2] at h'
      exact h'

end
end NativeRustcVmArm.Whir.InducedWeight
