module

public import NativeRustcVmArm.KeccakGkr.SlotWeights.SegAStep
public import NativeRustcVmArm.KeccakGkr.SlotWeights.SegB

/-!
# `slot_weights`: after the first segment

`.LSlotWeights_7` (`b10`) compares the count (X24) with `1`: `1`, done; `2` (so `first = 0`),
`b12` calls `Scaled::fill` on segment `1`'s kernel entry and `b13` starts the second segment's
loop at bit `0` (`after_segA`). The epilogue (`b11`) returns `1` (`epilogue`).
-/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model
open NativeRustcVmArm.Vm.SlotWeights NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open NativeRustcVm (Region)
open NativeRustcVm.KeccakGkr (rowsBytes weightsBytes)
open NativeRustcVm.Field (scaledBytes ScaledAt)

@[expose] public section

/-- **Both segments done**: the body, X21 the kernel's success, the rows' products. -/
def EndOk [Labels] (m0 : MachineData) (c : KeccakClaimW) (st : MachineData) : Prop :=
  Body m0 st ∧ st.regs.X21 = 1 ∧ ElemsAt st.dmem (rowsA m0)
    (prog m0.regs.X0.toNat c m0.regs.X4.toNat (1600 * (m0.regs.X4.toNat + m0.regs.X5.toNat))) 4096

end

public section

variable [NativeRustcArm.Host] {c : KeccakClaimW} {m0 : MachineData} {k : Nat}

/-- **`b10`, `b12`, `Scaled::fill`, `b13`**: after the first segment, done or the second segment's
loop at bit `0`. -/
theorem after_segA (hp : Placed code k) (hpre : SlotWeightsPre c m0)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SlotWeights.b10Offset))
    (hI : SegDone m0 c (1600 * m0.regs.X4.toNat + 1600) s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ (s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SlotWeights.b11Offset) ∧ EndOk m0 c s'.data) ∨
      (s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SlotWeights.b15Offset) ∧ m0.regs.X5.toNat = 2 ∧ SegB m0 c 0 s'.data)) s := by
  have hS := hpre.1
  have h176 : 160 ≤ slotWeightsStack := by decide
  have h1 : 1 ≤ m0.regs.X5.toNat := hpre.2.2.2.2.2.1
  have h2 : m0.regs.X4.toNat + m0.regs.X5.toNat ≤ 2 := hpre.2.2.2.2.2.2.1
  -- `b10`: the count
  refine exec_at (b10_in_code.trans hp.1 (by simp [b10])) e10 (Env.wf_nil _) hpc (match_nil _)
    fun s1 hm1 hpc1 ↦ ?_
  have hb1 : Body m0 s1.data := hI.body.of_block (match_nil _) hm1 (Env.wf_nil _) rfl all_slots (by decide)
  have k1 := KeccakGkr.Match.regs_keep (match_nil _) hm1 [.X19, .X20, .X21, .X22, .X23, .X24]
    (by decide)
  have hd1 : s1.data.dmem = s.data.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have x24 : (s.data.regs.getXReg .X24).toBitVec = m0.regs.X5.toBitVec :=
    congrArg UInt64.toBitVec hI.keep.x24
  simp only [PcOk, NativeRustcVmArm.Vm.SlotWeights.b10_length, NativeRustcVmArm.Vm.SlotWeights.b10Length] at hpc1
  sym_simp at hpc1
  simp only [Env.ofMachine_regs, x24] at hpc1
  have hkeep1 : Keep m0 s1.data :=
    ⟨(k1 .X19 (by simp)).trans hI.keep.x19, (k1 .X20 (by simp)).trans hI.keep.x20,
      (k1 .X21 (by simp)).trans hI.keep.x21, (k1 .X22 (by simp)).trans hI.keep.x22,
      (k1 .X23 (by simp)).trans hI.keep.x23, (k1 .X24 (by simp)).trans hI.keep.x24⟩
  by_cases hc1 : m0.regs.X5.toNat = 1
  · have e : m0.regs.X5.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by simp [hc1])
    simp only [e, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false] at hpc1
    refine .done _ (Or.inl ⟨hpc1, hb1, hkeep1.x21, ?_⟩)
    rw [hd1, hc1, Nat.mul_add, Nat.mul_one]
    exact hI.rows
  · have hc2 : m0.regs.X5.toNat = 2 := by omega
    have hf0 : m0.regs.X4.toNat = 0 := by omega
    have e : (m0.regs.X5.toBitVec == 1#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      simp at this
      omega
    simp only [e, Bool.not_false, ite_true] at hpc1
    -- `b12`: segment `1`'s kernel entry, `Scaled::fill`
    obtain ⟨hmap, hnw, -⟩ := frame_ok hS h176
    have hwf1 := wf_one (m := s1.data) (Mapped.kept' hmap hb1.kept) hnw
    have hm1' : Match (Env.ofMachine s1.data [(fbA m0, 160)]) bodyS s1.data :=
      match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS h176 rfl, trivial⟩
        (by rw [hb1.sp]; simp [Sym.eval]) trivial trivial trivial trivial
    refine exec_at (b12_in_code.trans hp.1 (by simp [b12])) e12 hwf1
      (hpc1.trans (hp.label (j := NativeRustcVmArm.Vm.SlotWeights.b12Offset) NativeRustcVmArm.Vm.SlotWeights.label_9_at)) hm1' fun s2 hm2 hpc2 ↦ ?_
    have hb2 : Body m0 s2.data := hb1.of_block hm1' hm2 hwf1 rfl all_slots (by decide)
    have k2 := KeccakGkr.Match.regs_keep hm1' hm2 [.X19, .X20, .X21, .X22, .X23, .X24] (by decide)
    have hd2 : s2.data.dmem = s1.data.dmem := hm2.dmem_eq hwf1 rfl
    obtain ⟨w0, w1⟩ := NativeRustcVm.ewAt_iff.mp hI.loc.s1
    rw [NativeRustcVm.addr_add_add] at w1
    rw [← hd1] at w0 w1
    have l0 := load_word (env := Env.ofMachine s1.data [(fbA m0, 160)]) (r := 0) (off := 16) w0
    have l1 := load_word (env := Env.ofMachine s1.data [(fbA m0, 160)]) (r := 0) (off := 16 + 8) w1
    have x0 : s2.data.regs.X0.toBitVec = scA m0 := by
      show (s2.data.regs.getXReg .X0).toBitVec = _
      rw [hm2.regs .X0 _ rfl]
      exact congrArg UInt64.toBitVec hkeep1.x19
    have x1 : s2.data.regs.X1 = ((segK m0.regs.X0.toNat c).getD 1 0).c0 := by
      apply UInt64.toBitVec_inj.mp
      show (s2.data.regs.getXReg .X1).toBitVec = _
      rw [hm2.regs .X1 _ rfl]; exact l0
    have x2 : s2.data.regs.X2 = ((segK m0.regs.X0.toNat c).getD 1 0).c1 := by
      apply UInt64.toBitVec_inj.mp
      show (s2.data.regs.getXReg .X2).toBitVec = _
      rw [hm2.regs .X2 _ rfl]; exact l1
    have hsc := sc_ok hpre
    have hscS := Areas.apart_stack (pre_areas hpre) (w := ⟨scA m0, scaledBytes⟩) (by simp)
    refine call_then hpc2 hfill ⟨hb2.stackOk hS (by decide) (by decide),
      by rw [x0]; exact ⟨Mapped.kept' hsc.1 hb2.kept, hsc.2⟩,
      by rw [x0]; exact hb2.apart_callee hS (by decide) hscS⟩ fun s3 hpc3 hpost3 ↦ ?_
    obtain ⟨hsc3, hch3, hsv3⟩ := hpost3
    rw [x0, x1, x2] at hsc3
    rw [x0] at hch3
    have hb3 : Body m0 s3.data :=
      hb2.call hS (n := scaledFillStack) (by decide) slots_le' (wsOff hpre) hch3
        (fun _ h ↦ h.elim (fun h ↦ Or.inr ⟨⟨scA m0, scaledBytes⟩, by simp, h⟩) Or.inl) hsv3
    have hrows3 := rows_keep_fill hpre hb2 (by rw [hd2, hd1]; exact hI.rows) hch3
    have k3 : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24],
        s3.data.regs.getXReg r = s1.data.regs.getXReg r := by
      intro r hr
      have h := k2 r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hsv3.1 _ rfl).trans h
    -- `b13`: the second segment's counters
    refine exec_at (b13_in_code.trans hp.1 (by simp [b13])) e13 (Env.wf_nil _)
      (hpc3.trans (by
        rw [Nat.add_assoc]
        exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmArm.Vm.SlotWeights.b12_next))
      (match_nil _) fun s4 hm4 hpc4 ↦ ?_
    have hb4 : Body m0 s4.data := hb3.of_block (match_nil _) hm4 (Env.wf_nil _) rfl all_slots (by decide)
    have k4 := KeccakGkr.Match.regs_keep (match_nil _) hm4 [.X19, .X20, .X21] (by decide)
    have hd4 : s4.data.dmem = s3.data.dmem := hm4.dmem_eq (Env.wf_nil _) rfl
    have x22 : s3.data.regs.getXReg .X22 = m0.regs.X3 := (k3 .X22 (by simp)).trans hkeep1.x22
    have x23 : s3.data.regs.getXReg .X23 = m0.regs.X4 := (k3 .X23 (by simp)).trans hkeep1.x23
    simp only [PcOk] at hpc4
    refine .done _ (Or.inr ⟨hpc4.trans (hp.label (j := NativeRustcVmArm.Vm.SlotWeights.b15Offset) NativeRustcVmArm.Vm.SlotWeights.label_11_at), hc2, hb4, hf0,
      (k4 .X19 (by simp)).trans ((k3 .X19 (by simp)).trans hkeep1.x19),
      (k4 .X20 (by simp)).trans ((k3 .X20 (by simp)).trans hkeep1.x20),
      (k4 .X21 (by simp)).trans ((k3 .X21 (by simp)).trans hkeep1.x21), by decide, ?_, ?_, ?_, ?_,
      by rw [hd4]; exact hsc3, ?_⟩)
    · show (s4.data.regs.getXReg .X24).toBitVec.toNat = 0
      rw [hm4.regs .X24 _ rfl]; rfl
    · show (s4.data.regs.getXReg .X23).toBitVec.toNat = 25
      rw [hm4.regs .X23 _ rfl]
      sym_simp
      simp only [Env.ofMachine_regs]
      rw [x23]
      have : m0.regs.X4.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simp [hf0])
      rw [this]
      rfl
    · show (s4.data.regs.getXReg .X22).toBitVec = _
      rw [hm4.regs .X22 _ rfl]
      sym_simp
      simp only [Env.ofMachine_regs]
      rw [x22]
    · show (s4.data.regs.getXReg .X25).toBitVec.toNat = _
      rw [hm4.regs .X25 _ rfl]; rfl
    · rw [hd4, show 1600 + 0 = 1600 * m0.regs.X4.toNat + 1600 by omega]
      exact hrows3

/-- **The epilogue**: `1` returned, the rows `keccakSlotWeights`. -/
theorem epilogue (hp : Placed code k) (hpre : SlotWeightsPre c m0) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SlotWeights.b11Offset)) (hE : EndOk m0 c s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = retOf m0 ∧ SlotWeightsPost c m0 s'.data) s := by
  obtain ⟨hb, hx21, hrows⟩ := hE
  have hS := hpre.1
  have h176 : 160 ≤ slotWeightsStack := by decide
  obtain ⟨hmap, hnw, -⟩ := frame_ok hS h176
  have hwf := wf_one (m := s.data) (Mapped.kept' hmap hb.kept) hnw
  have hm : Match (Env.ofMachine s.data [(fbA m0, 160)]) bodyS s.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS h176 rfl, trivial⟩
      (by rw [hb.sp]; simp [Sym.eval]) trivial trivial trivial trivial
  refine exec_at (b11_in_code.trans hp.1 (by simp [b11])) e11 hwf hpc hm fun s' hm' hpc' ↦
    .done _ ?_
  obtain ⟨hsaved, hx30, hdm⟩ := hb.saved hm' hwf
    (List.mem_map.mpr ⟨(72, .X30), by simp [slots], rfl⟩) (by decide +kernel) rfl
  refine ⟨?_, ?_, ?_, fun p hp' ↦ ?_, hsaved⟩
  · simp only [PcOk] at hpc'
    rw [hpc']
    simp only [retOf, hx30]
  · apply UInt64.toBitVec_inj.mp
    show (s'.data.regs.getXReg .X0).toBitVec = _
    rw [hm'.regs .X0 _ rfl]
    sym_simp
    simp only [Env.ofMachine_regs]
    have : (s.data.regs.getXReg .X21).toBitVec = 1#64 := by
      show s.data.regs.X21.toBitVec = _; rw [hx21]; rfl
    rw [this]
    rfl
  · rw [hdm]
    exact rows_final hpre.2.2.2.2.2.2.1 hrows
  · rw [hdm]; exact hb.same p hp'

end

end NativeRustcVmArm.KeccakGkr.SlotWeights
