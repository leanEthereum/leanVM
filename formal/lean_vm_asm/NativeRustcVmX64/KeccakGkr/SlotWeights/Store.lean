module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Bit

/-! Accumulate one slice and advance the two loop counters. -/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Arrays NativeVm.Model
open NativeRustcVmX64.Vm.SlotWeights
open NativeRustcVm.Transcript (off off_off off_zero)

@[expose] public section

structure LaneEnd (m0 : MachineData) (segment weights slots : Array EW) (lane : Nat)
    (d : MachineData) : Prop where
  ctx : Ctx m0 8 d
  loc : Loc m0 d segment slots
  lane_lt : lane < 25
  rowReg : reg d .rbx = rowA m0
  left : FWord m0 d 8 (BitVec.ofNat 64 (64 * (25 - (lane + 1))))
  next : FWord m0 d 120 (off (wA m0) (1024 * (lane + 1)))
  laneNext : FWord m0 d 128 (BitVec.ofNat 64 (lane + 1))
  row : ElemsAt d.dmem (rowA m0) (rowPrefix segment weights slots (lane + 1)) 64

structure Done (m0 : MachineData) (segment weights slots : Array EW) (d : MachineData) : Prop where
  ctx : Ctx m0 8 d
  loc : Loc m0 d segment slots
  row : ElemsAt d.dmem (rowA m0) (rowPrefix segment weights slots 25) 64

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {segment weights slots : Array EW}

theorem slice_store (hp : Placed code k) (h : PreOk m0 segment weights slots)
    {lane z : Nat} {st : MachineState} (hz : z < 64)
    (hpc : st.pc = Host.addrOf (k + b12Offset)) (hI : Product m0 segment weights slots lane z st.data) :
    Eventually (step1 Host.exe) (fun s ↦
      (s.pc = Host.addrOf (k + b13Offset) ∧ LaneEnd m0 segment weights slots lane s.data) ∨
      (z + 1 < 64 ∧ s.pc = Host.addrOf (k + b11Offset) ∧
        SliceHead m0 segment weights slots lane (z + 1) s.data)) st := by
  let E := rowElem m0 z
  let env := frameEnv m0 st.data frameBytes [(E, 16)] (fun _ ↦ 0) 0
  have hwf : env.WF := wf_elem h hI.ctx.frame.kept h.row (Apart.symm' h.rowStack) (by omega)
  have he (r : Reg64) : env.regs r = reg st.data r := rfl
  have halias : rowS.eval env = env.base 1 + BitVec.ofInt 64 8 := by
    rw [rowS, eval_add, eval_reg, eval_reg, he, he, hI.rowReg, hI.zReg]
    change rowA m0 + BitVec.ofNat 64 (16 * z + 8) = off (rowA m0) (16 * z) + 8#64
    rw [NativeRustcVm.Transcript.off_add]
  have hm : Match env storeS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.ctx.frame.rsp_eval, trivial⟩ trivial trivial ⟨halias, trivial⟩
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) exit_b12 hwf nofun hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hmem, h0, h1, hrbp, hrbx, hr14, hrsi, hr15⟩ := ok_b12
  have hs := sameOutside_region hwf hm1 (r := 1) rfl fun w hw ↦ ⟨(hmem w hw).1, by omega, (hmem w hw).2⟩
  have hctx := hI.ctx.step (hI.ctx.frame.of_block hwf hm1 hmid slots_le) hs
    (fun _ hx ↦ Or.inl (off_in h.row.2 (by omega) hx))
  have hn := mid_writesIn hmid
  have hloc : Loc m0 st1.data segment slots := Loc.keep hI.loc hwf hm1 hn
    fun w hw hr ↦ absurd hr (by rw [(hmem w hw).1]; decide)
  have keep (o : Nat) (v : BitVec 64) (ho : o + 8 ≤ frameBytes + 8) (hw : FWord m0 st.data o v) :
      FWord m0 st1.data o v := fw_keep hwf hm1 hn ho hw fun w hw hr ↦
    absurd hr (by rw [(hmem w hw).1]; decide)
  have hv : NativeRustcVm.EWAt st1.data.dmem E
      (partialRow segment weights slots lane z z + term segment weights slots lane z) := by
    have hl := Match.ewAt_write hm1 (r := 1) (o := 0) rfl (by decide) h0 h1
    rw [off_zero, eval_xor, eval_xor, eval_reg, eval_reg, eval_reg, eval_reg, he, he, he, he,
      hI.rax, hI.rdx, hI.r13, hI.r15, BitVec.xor_comm, add_lo, BitVec.xor_comm, add_hi,
      UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at hl
    exact hl
  have hrow : ElemsAt st1.data.dmem (rowA m0) (partialRow segment weights slots lane (z + 1)) 64 := by
    intro i hi
    rw [partialRow_succ _ _ _ _ _ _ hz]
    exact hI.row.update h.row.2 hz hs hv i hi
  have hbp : reg st1.data .rbp = BitVec.ofNat 64 (16 * (z + 1) + 8) := by
    rw [matchedReg hm1 hrbp, newOffsetS, eval_add, eval_lit, eval_reg, he, hI.zReg, ← BitVec.ofNat_add]
    congr 1
    omega
  have hb : (SBool.cmp .eq .W64 newOffsetS (.lit 1032)).not.eval env = decide (z + 1 < 64) := by
    rw [eval_not, eval_cmp_eq, ← matchedReg hm1 hrbp, hbp, eval_lit,
      beq_ofNat (by omega) (by decide)]
    by_cases hz' : z + 1 < 64
    · simp [hz', show ¬16 * (z + 1) + 8 = 1032 by omega]
    · simp [hz', show 16 * (z + 1) + 8 = 1032 by omega]
  simp only [PcOk, hb] at hpc1
  have hbx := (hm1.regs _ _ hrbx).trans hI.rowReg
  by_cases hz' : z + 1 < 64
  · simp only [hz', decide_true, ite_true] at hpc1
    refine .done _ (Or.inr ⟨hz', hpc1.trans (label_of_infix hp b11_in_code rfl),
      ⟨hctx, hloc, hI.lane_lt, hbx, ?_, hbp, (hm1.regs _ _ hr14).trans hI.lo,
        (hm1.regs _ _ hrsi).trans hI.hi, keep _ _ (by decide) hI.left, keep _ _ (by decide) hI.next,
        keep _ _ (by decide) hI.laneNext, keep _ _ (by decide) hI.laneBase, hrow⟩⟩)
    rw [matchedReg hm1 hr15, eval_load, fw_read hI.laneBase]
  · simp only [hz', decide_false, Bool.false_eq_true, ite_false] at hpc1
    have hpc13 : st1.pc = Host.addrOf (k + b13Offset) := hpc1.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun o ↦ Host.addrOf (k + o)) b12_next)
    refine .done _ (Or.inl ⟨hpc13,
      ⟨hctx, hloc, hI.lane_lt, hbx, keep _ _ (by decide) hI.left, keep _ _ (by decide) hI.next,
        keep _ _ (by decide) hI.laneNext, ?_⟩⟩)
    intro i hi
    simpa only [show z + 1 = 64 by omega, partialRow_full _ _ _ _ hi] using hrow i hi

theorem next_lane (hp : Placed code k) (h : PreOk m0 segment weights slots) {lane : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b13Offset))
    (hI : LaneEnd m0 segment weights slots lane st.data) :
    Eventually (step1 Host.exe) (fun s ↦
      (s.pc = Host.addrOf (k + b14Offset) ∧ Done m0 segment weights slots s.data) ∨
      (s.pc = Host.addrOf (k + b3Offset) ∧ LaneHead m0 segment weights slots (lane + 1) s.data)) st := by
  have hwf := wf_frame h hI.ctx.frame.kept (ret := 0)
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) exit_b13 hwf nofun hpc
    (match_body hI.ctx.frame) fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hmem, hrbp, hr12, hr15, hrbx⟩ := ok_b13
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have hc := hI.ctx.of_pure hwf hm1 hmid hmem
  have hl := hI.lane_lt
  have hb : moreLanesS.eval (frameEnv m0 st.data frameBytes []) = decide (lane + 1 < 25) := by
    rw [moreLanesS, eval_not, eval_test, eval_load, fw_read hI.left, beq_ofNat (by omega) (by decide)]
    by_cases he : lane + 1 < 25 <;> simp [he] <;> omega
  simp only [PcOk, hb] at hpc1
  by_cases he : lane + 1 < 25
  · simp only [he, decide_true, ite_true] at hpc1
    refine .done _ (Or.inr ⟨hpc1.trans (label_of_infix hp b3_in_code rfl),
      ⟨hc, Loc.of_dmem_eq hI.loc hd, he, (hm1.regs _ _ hrbx).trans hI.rowReg, ?_, ?_, ?_, by
        simpa only [ElemsAt, hd] using hI.row⟩⟩)
    · rw [matchedReg hm1 hr15, eval_load, fw_read hI.next]
    · rw [matchedReg hm1 hrbp, eval_load, fw_read hI.laneNext]
    · rw [matchedReg hm1 hr12, eval_load, fw_read hI.left]
  · simp only [he, decide_false, Bool.false_eq_true, ite_false] at hpc1
    have hr : ElemsAt st1.data.dmem (rowA m0) (rowPrefix segment weights slots 25) 64 := by
      rw [← show lane + 1 = 25 by omega, hd]
      exact hI.row
    have hpc14 : st1.pc = Host.addrOf (k + b14Offset) := hpc1.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun o ↦ Host.addrOf (k + o)) b13_next)
    exact .done _ (Or.inl ⟨hpc14, ⟨hc, Loc.of_dmem_eq hI.loc hd, hr⟩⟩)

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
