module

public import NativeRustcVmArm.Whir.VerifyStackedOpening.PowersRun

namespace NativeRustcVmArm.Whir.VerifyStackedOpening

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.VerifyStackedOpening

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

/-- The ring switch's weighted target starts the accumulation, with or without column claims. -/
theorem first_b15 (hp : Placed code k)
    (h : Parts a s layout target coefficients point slices cs z value m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {R : MachineState → Prop}
    (cont : ∀ st, Tgt a s layout target cs value m0 0 st →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b22Offset)⟩)
    (fin : ∀ st, AtB27 a s layout target cs value m0 st →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b27Offset)⟩)
    {st : MachineData} (hb : AtB15 a s layout cs m0 st) :
    Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b15Offset)⟩ := by
  have hcs160 : cs.size ≤ 160 := h.cl.len_le
  obtain ⟨hC2, hC⟩ := cnt_bounds (layout := layout) hcs160
  have hle : 560 + ewMulStack ≤ verifyStackedOpeningStack := by rw [stack_eq]; native_decide
  obtain ⟨hwf, hm⟩ := h.frame_env hb.batch.fr
  have hk15 := b15_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk15 run_b15 hwf hm fun st1 hm1 hc1 ↦ ?_
  have hf1 : VFr m0 st1.data := Fr.ofBlockW hb.batch.fr hm hm1 hwf rfl rfl (by simp) rfl
    (by rw [stack_eq]; native_decide) h.hN slots_le
    (writeOk_of (F := 560) (slots := slots) (wr := []) hm1 (by native_decide) (fun _ h ↦ by cases h))
  have hs1 : SameOutside st.dmem st1.data.dmem (InRange (base m0 560) 560) :=
    NativeRustcVm.SameOutside.mono (hm1.sameOutside hwf) fun _ hh ↦ written_r0 hwf rfl (by native_decide) hh
  have k1 : ∀ r, (after b15 frameS).reg r = some (.reg r) →
      st1.data.regs.getXReg r = st.regs.getXReg r := fun r hr ↦
    (rv hm1 (v := .reg r) (by rw [← after_eq run_b15]; exact hr)).trans rfl
  have hw (o : Nat) (r : XReg) (v : UInt64) (ho : o + 8 ≤ 560) (hv : st.regs.getXReg r = v)
      (hw : ∀ i < 8, findWrite 0 (o + i) (after b15 frameS).mem = some (.reg r, i)) :
      NativeRustcVm.WordAt st1.data.dmem (loc m0 o) v := by
    have hh := fw_write hm1 rfl ho (by rw [← after_eq run_b15]; exact hw)
    exact hv ▸ hh
  have hfw : FW st1.data.dmem m0 (savedArgs m0) := by
    have hkeep := fw_block' hm1 hwf rfl [8, 48] rfl (by native_decide) hb.fw
    exact FW.cons (hkeep.get (by simp))
      (FW.cons (hw 16 .X29 _ (by native_decide) hb.x29 (by native_decide))
      (FW.cons (hw 24 .X25 _ (by native_decide) hb.x25 (by native_decide))
      (FW.cons (hw 32 .X24 _ (by native_decide) hb.x24 (by native_decide))
      (FW.cons (hw 40 .X22 _ (by native_decide) hb.x22 (by native_decide))
      (FW.cons (hkeep.get (by simp)) (FW.nil _ _))))))
  have hcom1 : Common a s layout cs m0 st1.data :=
    ⟨hb.batch.keep h hf1 (N' := 0) (by rw [stack_eq]; native_decide)
      (NativeRustcVm.SameOutside.mono hs1 fun _ hh ↦ .inr hh) (hm1.kept hwf), hfw,
      (k1 .X23 rfl).trans hb.x23, (k1 .X20 rfl) ▸ hb.x20, (k1 .X26 rfl).trans hb.x26⟩
  have h21 : (st1.data.regs.getXReg .X21).toBitVec = scaleAddr m0 (cntOf layout cs) := by
    refine (hm1.regs .X21 _ rfl).trans ?_
    sym_simp
    change (st.regs.getXReg .X26).toBitVec * st.regs.X8.toBitVec + (st.regs.getXReg .X20).toBitVec = _
    rw [hb.x26, hb.x8, hb.x20, BitVec.add_comm, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, UInt64.toNat_toBitVec, BitVec.toNat_ofNat,
      natCast_toUInt64_toNat (show cntOf layout cs < 2 ^ 64 by omega)]
    rw [show (24 : UInt64).toNat = 24 from rfl]
    omega
  have h0 : st1.data.regs.X0.toBitVec = loc m0 80 := (hm1.regs .X0 _ rfl).trans rfl
  have h1 : st1.data.regs.X1.toBitVec = loc m0 304 := (hm1.regs .X1 _ rfl).trans rfl
  have h2 : st1.data.regs.X2.toBitVec = m0.regs.X3.toBitVec :=
    congrArg UInt64.toBitVec ((rv hm1 (r := .X2) (v := .reg .X29) rfl).trans hb.x29)
  have hfirst : NativeRustcVm.EWAt st1.data.dmem (loc m0 304) (scaleAt s layout cs 0) :=
    bytes_block hm1 hwf rfl (o := 304) (n := 24) (by native_decide) (by native_decide) (NativeRustcVm.length_ewBytes _) hb.first
  have hring : NativeRustcVm.EWAt st1.data.dmem m0.regs.X3.toBitVec target :=
    NativeRustcVm.Layout.EWAt.of_same h.ring.1 (h.same_in hf1 mem_ring) (by change 24 ≤ 1560; native_decide)
  have hread2 := h.input_read hf1 hle mem_ring (o := 0) (by change 24 ≤ 1560; native_decide)
  rw [off, NativeRustcVm.addr_add_zero] at hread2
  refine mul_call h hmul hf1 hc1 (o := 80) (by native_decide) (by native_decide) h0
    (h1 ▸ h.local_read hf1 hle (by native_decide)) (h2 ▸ hread2) (h1 ▸ hfirst) (h2 ▸ hring)
    fun m2 hf2 ht2 hcs2 hs2 hk2 ↦ ?_
  have hcom2 := hcom1.call h hf2 (o := 80) (by native_decide) (by native_decide) hs2 hk2 hcs2
  have hzero : placedOf layout cs 0 = 0 := rfl
  have heq : accOf s layout target cs value 0 = scaleAt s layout cs 0 * target := by
    unfold accOf
    rw [hzero, dotL_take_one (by rw [Array.length_toList, size_scalesOf]; omega) (by simp [valsOf])]
    have ht : 0 < (scalesOf s layout cs).size := by rw [size_scalesOf]; omega
    simp only [scaleAt, Array.getD, ht, ↓reduceDIte, Array.getElem_toList, valsOf, List.getElem_cons_zero]
    rfl
  have ht2' : NativeRustcVm.EWAt m2.dmem (loc m0 80) (accOf s layout target cs value 0) := heq ▸ ht2
  let env2 := Env.ofMachine m2 [(base m0 560, 560)]
  obtain ⟨he80, -, -⟩ := fw_ew_load (env := env2) rfl ht2'
  obtain ⟨hwf2, hm2⟩ := h.frame_env hf2
  have hk16 := b16_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk16 run_b16 hwf2 hm2 fun st3 hm3 hc3 ↦ ?_
  have hf3 : VFr m0 st3.data := Fr.ofBlock hf2 hm2 hm3 hwf2 rfl rfl rfl (by simp)
  have hd3 := hm3.dmem_eq hwf2 rfl
  have k3 : ∀ r, (after b16 frameS).reg r = some (.reg r) →
      st3.data.regs.getXReg r = m2.regs.getXReg r := fun r hr ↦
    (rv hm3 (v := .reg r) (by rw [← after_eq run_b16]; exact hr)).trans rfl
  have hcom3 := hcom2.same hf3 hd3 fun r hr ↦ k3 _ (by
    simp only [commonRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rfl)
  have ht3 : NativeRustcVm.EWAt st3.data.dmem (loc m0 80) (accOf s layout target cs value 0) := hd3 ▸ ht2'
  have h29 : st3.data.regs.getXReg .X29 = (accOf s layout target cs value 0).c0 :=
    (rv hm3 (r := .X29) rfl).trans (by change UInt64.ofBitVec (env2.load 0 80 8) = _; rw [he80])
  have h19 : m2.regs.getXReg .X19 = cs.size.toUInt64 :=
    (hcs2 .X19 rfl).trans ((k1 .X19 rfl).trans hb.x19)
  have h27 := congrArg UInt64.toBitVec ((k3 .X27 rfl).trans ((hcs2 .X27 rfl).trans (k1 .X27 rfl))) |>.trans hb.x27
  have h21' := congrArg UInt64.toBitVec ((k3 .X21 rfl).trans (hcs2 .X21 rfl)) |>.trans h21
  simp only [PcOk] at hc3
  sym_simp at hc3
  rw [show env2.regs .X19 = cs.size.toUInt64.toBitVec from congrArg UInt64.toBitVec h19] at hc3
  let env3 := Env.ofMachine st3.data [(base m0 560, 560)]
  obtain ⟨-, he88, he96⟩ := fw_ew_load (env := env3) rfl ht3
  obtain ⟨hwf3, hmFrame3⟩ := h.frame_env hf3
  by_cases hz : cs.size = 0
  · simp only [show (cs.size.toUInt64.toBitVec == 0#64) = true by rw [hz]; rfl, ↓reduceIte] at hc3
    rw [hp.label (j := b26Offset) label_20_at] at hc3
    have hk26 := b26_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine exec_at hk26 run_b26 hwf3 hc3 hmFrame3 fun st4 hm4 hc4 ↦ ?_
    simp only [PcOk] at hc4
    obtain ⟨d4, pc4⟩ := st4
    simp only at hc4
    subst hc4
    have hf4 : VFr m0 d4 := Fr.ofBlock hf3 hmFrame3 hm4 hwf3 rfl rfl rfl (by simp)
    have hd4 := hm4.dmem_eq hwf3 rfl
    have hcom4 := hcom3.same hf4 hd4 fun r hr ↦ (rv hm4 (v := .reg r) (by
      simp only [commonRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl)).trans rfl
    have ha : accReg d4 = accOf s layout target cs value 0 := by
      change EW.mk _ _ _ = _
      rw [show d4.regs.getXReg .X29 = _ from (rv hm4 (r := .X29) rfl).trans h29,
        show d4.regs.getXReg .X24 = _ from (rv hm4 (r := .X24) rfl).trans (by
          change UInt64.ofBitVec (env3.load 0 88 8) = (accOf s layout target cs value 0).c1; rw [he88]),
        show d4.regs.getXReg .X19 = _ from (rv hm4 (r := .X19) rfl).trans (by
          change UInt64.ofBitVec (env3.load 0 96 8) = (accOf s layout target cs value 0).c2; rw [he96])]
    exact fin d4 ⟨hcom4, (hm4.regs .X27 _ rfl).trans (by rw [hz]; exact h27),
      (hm4.regs .X21 _ rfl).trans h21', hz ▸ ha, hz ▸ (hd4 ▸ ht3)⟩
  · have hnz : (cs.size.toUInt64.toBitVec == 0#64) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro he
      have hnat := congrArg BitVec.toNat he
      rw [UInt64.toNat_toBitVec, natCast_toUInt64_toNat (by omega)] at hnat
      exact hz hnat
    simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hc3
    have hk17 := b17_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine exec_at hk17 run_b17 hwf3 hc3 hmFrame3 fun st4 hm4 hc4 ↦ ?_
    simp only [PcOk] at hc4
    rw [hp.label (j := b22Offset) label_16_at] at hc4
    obtain ⟨d4, pc4⟩ := st4
    simp only at hc4
    subst hc4
    have hf4 : VFr m0 d4 := Fr.ofBlock hf3 hmFrame3 hm4 hwf3 rfl rfl rfl (by simp)
    have hd4 := hm4.dmem_eq hwf3 rfl
    have hcom4 := hcom3.same hf4 hd4 fun r hr ↦ (rv hm4 (v := .reg r) (by
      simp only [commonRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl)).trans rfl
    have ha : accReg d4 = accOf s layout target cs value 0 := by
      change EW.mk _ _ _ = _
      rw [show d4.regs.getXReg .X29 = _ from (rv hm4 (r := .X29) rfl).trans h29,
        show d4.regs.getXReg .X24 = _ from (rv hm4 (r := .X24) rfl).trans (by
          change UInt64.ofBitVec (env3.load 0 88 8) = (accOf s layout target cs value 0).c1; rw [he88]),
        show d4.regs.getXReg .X19 = _ from (rv hm4 (r := .X19) rfl).trans (by
          change UInt64.ofBitVec (env3.load 0 96 8) = (accOf s layout target cs value 0).c2; rw [he96])]
    refine cont d4 ⟨⟨hcom4, (hm4.regs .X27 _ rfl).trans h27, (hm4.regs .X21 _ rfl).trans h21', ha,
      hd4 ▸ ht3⟩, Nat.pos_of_ne_zero hz, ?_, ?_, ?_⟩
    · exact (hm4.regs .X28 _ rfl).trans (congrArg UInt64.toBitVec ((k3 .X28 rfl).trans
        ((hcs2 .X28 rfl).trans (k1 .X28 rfl))) |>.trans hb.x28)
    · refine (rv hm4 (r := .X25) rfl).trans ?_
      sym_simp
      change UInt64.ofBitVec ((st3.data.regs.getXReg .X19).toBitVec * 904#64) = _
      rw [k3 .X19 rfl, h19, Nat.sub_zero]
      apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, UInt64.toNat_toBitVec, BitVec.toNat_ofNat,
        natCast_toUInt64_toNat (show cs.size < 2 ^ 64 by omega),
        natCast_toUInt64_toNat (show 904 * cs.size < 2 ^ 64 by omega)]
      omega
    · refine (hm4.regs .X22 _ rfl).trans ?_
      sym_simp
      change (st3.data.regs.getXReg .X23).toBitVec + 128#64 = _
      rw [hcom3.x23]

end

end NativeRustcVmArm.Whir.VerifyStackedOpening
