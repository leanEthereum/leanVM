module

public import NativeRustcVm.Whir.Model
public import NativeRustcVmArm.Whir.VerifyStackedOpening.TgtLoop

namespace NativeRustcVmArm.Whir.VerifyStackedOpening

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.VerifyStackedOpening

@[expose] public section

/-- The batched target: the scales against the stack claims' values. -/
def claimOf (s : TState) (layout : LayoutW) (target : EW) (cs : Array ColumnClaimW) (value : EW) : EW :=
  dotL (scalesOf s layout cs).toList (valsOf layout target cs value)

abbrev lastScale (layout : LayoutW) (cs : Array ColumnClaimW) : Nat := 1 + placedOf layout cs cs.size

/-- The OOD product is in a frame slot, with the preceding sum in three registers. -/
structure AtB31 [Labels] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (target : EW)
    (cs : Array ColumnClaimW) (value : EW) (m0 st : MachineData) : Prop where
  com : Common a s layout cs m0 st
  x25 : st.regs.getXReg .X25 = m0.regs.X6
  x21 : st.regs.getXReg .X21 = m0.regs.X2
  prod : NativeRustcVm.EWAt st.dmem (loc m0 160) (scaleAt s layout cs (lastScale layout cs) * value)
  claim : scaleAt s layout cs (lastScale layout cs) * value + accReg st = claimOf s layout target cs value

end

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

omit [Host] in
/-- The last value is the out-of-domain claim's. -/
theorem vals_last (target value : EW) : (valsOf layout target cs value)[lastScale layout cs]? = some value := by
  have hl : ((cs.toList.filterMap (·.onStack layout)).map (·.value)).length = placedOf layout cs cs.size := by
    simp [placedOf, List.take_of_length_le]
  rw [lastScale, Nat.add_comm, valsOf, List.getElem?_cons_succ, List.getElem?_append_right (by omega), hl,
    Nat.sub_self]
  rfl

omit [Host] in
/-- Adding the OOD contribution gives the full batched target. -/
theorem claim_eq : claimOf s layout target cs value =
    scaleAt s layout cs (lastScale layout cs) * value + accOf s layout target cs value cs.size := by
  have hl : (scalesOf s layout cs).toList.length = lastScale layout cs + 1 := by
    rw [Array.length_toList, size_scalesOf]; unfold lastScale cntOf; omega
  have hr : (valsOf layout target cs value).length = lastScale layout cs + 1 := by
    rw [length_valsOf]; unfold lastScale; omega
  have hll : lastScale layout cs < (scalesOf s layout cs).toList.length := by omega
  have hrr : lastScale layout cs < (valsOf layout target cs value).length := by omega
  have hla : lastScale layout cs < (scalesOf s layout cs).size := by simpa only [Array.length_toList] using hll
  have hv := vals_last (layout := layout) (cs := cs) target value
  rw [List.getElem?_eq_getElem hrr, Option.some.injEq] at hv
  unfold claimOf
  rw [← List.take_of_length_le (l := (scalesOf s layout cs).toList) (by omega :
      (scalesOf s layout cs).toList.length ≤ lastScale layout cs + 1),
    ← List.take_of_length_le (l := valsOf layout target cs value) (by omega :
      (valsOf layout target cs value).length ≤ lastScale layout cs + 1), dotL_take_succ hll hrr,
    hv, ew_add_comm']
  simp only [scaleAt, Array.getD, hla, ↓reduceDIte, Array.getElem_toList]
  rfl

/-- Run the final weighted product for the OOD claim. -/
theorem tail_b27 (hp : Placed code k)
    (h : Parts a s layout target coefficients point slices cs z value m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) {R : MachineState → Prop}
    (cont : ∀ st, AtB31 a s layout target cs value m0 st →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b31Offset)⟩)
    {st : MachineData} (hb : AtB27 a s layout target cs value m0 st) :
    Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b27Offset)⟩ := by
  have hC := (cnt_bounds (layout := layout) h.cl.len_le).2
  have hj : lastScale layout cs < cntOf layout cs := by unfold lastScale cntOf; omega
  have hle : 560 + ewMulStack ≤ verifyStackedOpeningStack := by rw [stack_eq]; native_decide
  have hk27 := b27_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine hb.com.fr.regsBlock (st := ⟨st, _⟩) hk27 run_b27 rfl rfl rfl rfl
    fun st1 hf1 hd1 hm1 hc1 ↦ ?_
  have hb1 := hb.same hf1 hd1 fun r _ ↦ (rv hm1 (v := .reg r) (by cases r <;> rfl)).trans rfl
  simp only [PcOk] at hc1
  sym_simp at hc1
  rw [show (Env.ofMachine st []).regs .X27 = _ from hb.x27,
    show (Env.ofMachine st []).regs .X21 = _ from hb.x21, scale_ne_end m0 hj hC] at hc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hc1
  obtain ⟨hwf1, hms1⟩ := h.scale_env hf1 (i := lastScale layout cs) (by omega) .X27 hb1.x27
  have hk28 := b28_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk28 run_b28 hwf1 hc1 hms1 fun st2 hm2 hc2 ↦ ?_
  have hf2 : VFr m0 st2.data := Fr.ofBlockW hf1 hms1 hm2 hwf1 rfl rfl (by simp) rfl
    (by rw [stack_eq]; native_decide) h.hN slots_le
    (writeOk_of (F := 560) (slots := slots) (wr := []) hm2 (by native_decide) (fun _ h ↦ by cases h))
  have hs2 : SameOutside st1.data.dmem st2.data.dmem (InRange (base m0 560) 560) :=
    NativeRustcVm.SameOutside.mono (hm2.sameOutside hwf1) fun _ hh ↦ written_r0 hwf1 rfl (by native_decide) hh
  have k2 : ∀ r, r ∈ loopRegs → st2.data.regs.getXReg r = st1.data.regs.getXReg r := by
    intro r hr
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Match.reg_eq hms1 hm2 rfl rfl
  have hcom2 : Common a s layout cs m0 st2.data := hb1.com.keep
    (hb1.com.toBatch.keep h hf2 (N' := 0) (by rw [stack_eq]; native_decide)
      (NativeRustcVm.SameOutside.mono hs2 fun _ hh ↦ .inr hh) (hm2.kept hwf1))
    (fw_block' hm2 hwf1 rfl [8, 16, 24, 32, 40, 48] rfl (by native_decide) hb1.com.fw)
    (fun r hr ↦ k2 _ (by simp [commonRegs] at hr; rcases hr with h | h | h <;> subst r <;> simp [loopRegs]))
  let env28 := Env.ofMachine st1.data [(base m0 560, 560), (scaleAddr m0 (lastScale layout cs), 24)]
  obtain ⟨he0, he8, he16⟩ := scale_load (env := env28) rfl (hb1.com.toBatch.scale hj)
  have hscratch : NativeRustcVm.EWAt st2.data.dmem (loc m0 304) (scaleAt s layout cs (lastScale layout cs)) := by
    have hh := fw_ew_write (m0 := m0) hm2 rfl (o := 304) (by native_decide)
      (x := .load 1 0 8) (y := .load 1 8 8) (z := .load 1 16 8) (by native_decide) (by native_decide) (by native_decide)
    change NativeRustcVm.EWAt st2.data.dmem (loc m0 304)
      ⟨UInt64.ofBitVec (env28.load 1 0 8), UInt64.ofBitVec (env28.load 1 8 8),
        UInt64.ofBitVec (env28.load 1 16 8)⟩ at hh
    rw [he0, he8, he16] at hh
    exact hh
  simp only [PcOk] at hc2
  rw [hp.label (j := b30Offset) label_24_at] at hc2
  obtain ⟨hwf2, hms2⟩ := h.frame_env hf2
  have hk30 := b30_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk30 run_b30 hwf2 hc2 hms2 fun st3 hm3 hc3 ↦ ?_
  have hf3 : VFr m0 st3.data := Fr.ofBlock hf2 hms2 hm3 hwf2 rfl rfl rfl (by simp)
  have hd3 := hm3.dmem_eq hwf2 rfl
  have k3 : ∀ r, r ≠ .X21 → r ≠ .X25 → r ∈ loopRegs → st3.data.regs.getXReg r = st2.data.regs.getXReg r := by
    intro r h21 h25 hr
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (rv hm3 rfl).trans rfl | contradiction
  have hcom3 := hcom2.same hf3 hd3 fun r hr ↦ by
    simp [commonRegs] at hr; rcases hr with h | h | h <;> subst r <;> exact k3 _ (by intro he; cases he) (by intro he; cases he) (by simp [loopRegs])
  let env30 := Env.ofMachine st2.data [(base m0 560, 560)]
  have h40 := fw_load (env := env30) rfl hcom2.fw (by simp [savedArgs] : (40, m0.regs.X6) ∈ savedArgs m0)
  have h48 := fw_load (env := env30) rfl hcom2.fw (by simp [savedArgs] : (48, m0.regs.X2) ∈ savedArgs m0)
  have h0 : st3.data.regs.X0.toBitVec = loc m0 160 := (hm3.regs .X0 _ rfl).trans rfl
  have h1 : st3.data.regs.X1.toBitVec = loc m0 304 := (hm3.regs .X1 _ rfl).trans rfl
  have h2 : st3.data.regs.X2.toBitVec = off m0.regs.X6.toBitVec 728 := by
    refine (hm3.regs .X2 _ rfl).trans ?_
    sym_simp
    change env30.load 0 40 8 + 728#64 = _
    rw [h40]
  have hv : NativeRustcVm.EWAt st3.data.dmem (off m0.regs.X6.toBitVec 728) value :=
    NativeRustcVm.Layout.EWAt.of_same h.ood.2 ((h.same_in hf3 mem_ood).sub (by decide : 728 + 24 ≤ 752)) le_rfl
  have hscratch' : NativeRustcVm.EWAt st3.data.dmem (loc m0 304)
      (scaleAt s layout cs (lastScale layout cs)) := by rw [hd3]; exact hscratch
  refine mul_call h hmul hf3 hc3 (o := 160) (by native_decide) (by native_decide) h0
    (h1 ▸ h.local_read hf3 hle (by native_decide)) (h2 ▸ h.input_read hf3 hle mem_ood (by change 728 + 24 ≤ 752; native_decide))
    (h1 ▸ hscratch') (h2 ▸ hv) fun m4 hf4 hmprod hcs4 hs4 hk4 ↦ ?_
  refine cont m4 ⟨hcom3.call h hf4 (o := 160) (by native_decide) (by native_decide) hs4 hk4 hcs4, ?_, ?_, hmprod, ?_⟩
  · exact (hcs4 .X25 rfl).trans ((rv hm3 (r := .X25) rfl).trans (by
      change UInt64.ofBitVec (env30.load 0 40 8) = _; rw [h40]))
  · exact (hcs4 .X21 rfl).trans ((rv hm3 (r := .X21) rfl).trans (by
      change UInt64.ofBitVec (env30.load 0 48 8) = _; rw [h48]))
  · rw [claim_eq]
    congr 1
    have ka : ∀ r ∈ [XReg.X29, .X24, .X19], m4.regs.getXReg r = st1.data.regs.getXReg r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;>
        exact (hcs4 _ rfl).trans ((k3 _ (by intro he; cases he) (by intro he; cases he) (by simp [loopRegs])).trans (k2 _ (by simp [loopRegs])))
    unfold accReg
    rw [ka .X29 (by simp), ka .X24 (by simp), ka .X19 (by simp)]
    exact hb1.acc

end

end NativeRustcVmArm.Whir.VerifyStackedOpening
