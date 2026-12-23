module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Bit

/-! Commit the three XORed limbs and advance the bit and lane cursors. -/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm.Model
open NativeRustcVmX64.Vm.SlotWeights
open NativeRustcVmX64.Arrays
open NativeRustcVm.Transcript (off off_zero)

@[expose] public section

structure LaneEnd (m0 : MachineData) (segment weights slots : Array EW) (lane : Nat)
    (d : MachineData) : Prop where
  ctx : Ctx m0 8 d
  loc : Loc m0 d segment slots
  lane_lt : lane < 25
  rowReg : reg d .rbx = rowA m0
  scratch : reg d .rsi = off (fb m0) 184
  left : FWord m0 d 160 (BitVec.ofNat 64 (64 * (25 - (lane + 1))))
  next : FWord m0 d 144 (off (wA m0) (1536 * (lane + 1)))
  laneNext : FWord m0 d 152 (BitVec.ofNat 64 (lane + 1))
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
    (hpc : st.pc = Host.addrOf (k + b13Offset)) (hI : Product m0 segment weights slots lane z st.data) :
    Eventually (step1 Host.exe) (fun s ↦
      (s.pc = Host.addrOf (k + b14Offset) ∧ LaneEnd m0 segment weights slots lane s.data) ∨
      (z + 1 < 64 ∧ s.pc = Host.addrOf (k + b12Offset) ∧
        SliceHead m0 segment weights slots lane (z + 1) s.data)) st := by
  let E := off (rowA m0) (24 * z)
  let env := frameEnv m0 st.data frameBytes [(E, 24)] (fun _ ↦ 0) 0
  have hwf : env.WF := rowWF h hI.ctx hz
  have halias : (addS (.load 0 32 8) (.reg .r15)).eval env = env.base 1 + BitVec.ofInt 64 0 := by
    rw [eval_add, eval_load, eval_reg, frame_reg, fw_read (hI.loc .row), hI.zReg]
    change E = E + 0#64
    rw [BitVec.add_zero]
  have hm : Match env storeS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.ctx.frame.rsp_eval, trivial⟩ trivial trivial ⟨halias, trivial⟩
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) exit13 hwf nofun hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hmem, h0, h1, h2, hr⟩ := ok13
  have hs := sameOutside_region hwf hm1 (r := 1) rfl fun w hw ↦ ⟨(hmem w hw).1, by omega, (hmem w hw).2⟩
  have hctx := hI.ctx.step (hI.ctx.frame.of_block hwf hm1 hmid slots_le) hs
    (fun _ hx ↦ Or.inl (off_in h.row.2 (by omega) hx))
  have hn := mid_writesIn hmid
  have hloc : Loc m0 st1.data segment slots := Loc.keep hI.loc hwf hm1 hn
    fun w hw hr ↦ absurd hr (by rw [(hmem w hw).1]; native_decide)
  have keep (o : Nat) (v : BitVec 64) (ho : o + 8 ≤ frameBytes + 8) (hw : FWord m0 st.data o v) :
      FWord m0 st1.data o v := fw_keep hwf hm1 hn ho hw fun w hw hr ↦
    absurd hr (by rw [(hmem w hw).1]; native_decide)
  obtain ⟨hp0, hp1, hp2⟩ := ew_fw hI.prod
  have hv : NativeRustcVm.EWAt st1.data.dmem E
      (partialRow segment weights slots lane z z + bitProduct segment weights slots lane z) := by
    have hl := Match.ewAt_write hm1 (r := 1) (o := 0) rfl (by native_decide) h0 h1 h2
    obtain ⟨ha0, ha1, ha2⟩ := add_limbs (partialRow segment weights slots lane z z)
      (bitProduct segment weights slots lane z)
    rw [off_zero, eval_xor, eval_xor, eval_xor, eval_reg, eval_reg, eval_reg,
      eval_load, eval_load, eval_load, frame_reg, frame_reg, frame_reg, hI.old0, hI.old1, hI.old2, fw_read hp0,
      fw_read hp1, fw_read hp2, ha0, ha1, ha2] at hl
    simpa only [UInt64.ofBitVec_toBitVec] using hl
  have hrow : ElemsAt st1.data.dmem (rowA m0) (partialRow segment weights slots lane (z + 1)) 64 := by
    intro i hi
    rw [partialRow_succ _ _ _ _ _ _ hz]
    exact hI.row.update h.row.2 hz hs hv i hi
  have h15 : reg st1.data .r15 = BitVec.ofNat 64 (24 * (z + 1)) := by
    rw [matchedReg hm1 (hr (.r15, addS (.lit 24) (.reg .r15)) (by simp)), eval_add, eval_lit, eval_reg, frame_reg, hI.zReg, ← BitVec.ofNat_add]
    congr 1
    omega
  have hb : sliceNe.eval env = decide (z + 1 < 64) := by
    rw [sliceNe, eval_not, eval_cmp_eq, ← matchedReg hm1 (hr (.r15, addS (.lit 24) (.reg .r15)) (by simp)), h15, eval_lit,
      beq_ofNat (by omega) (by native_decide)]
    by_cases hz' : z + 1 < 64
    · simp [hz', show ¬24 * (z + 1) = 1536 by omega]
    · simp [hz', show 24 * (z + 1) = 1536 by omega]
  simp only [PcOk, hb] at hpc1
  have hbx := (matchedReg hm1 (hr (.rbx, .load 0 32 8) (by simp))).trans (fw_read (hI.loc .row))
  have hsi : reg st1.data .rsi = off (fb m0) 184 :=
    (matchedReg hm1 (hr (.rsi, .ptr 0 184) (by simp))).trans (eval_ptr0 184)
  by_cases hz' : z + 1 < 64
  · simp only [hz', decide_true, ite_true] at hpc1
    exact .done _ (Or.inr ⟨hz', hpc1.trans (label_of_infix hp b12_in_code rfl),
      ⟨hctx, hloc, hI.lane_lt, hbx, (matchedReg hm1 (hr (.r13, .load 0 176 8) (by simp))).trans (fw_read hI.laneBase),
        h15, (matchedReg hm1 (hr (.rcx, .reg .rbx) (by simp))).trans hI.lo,
        (matchedReg hm1 (hr (.rdi, .load 0 168 8) (by simp))).trans (fw_read hI.factorMid),
        (matchedReg hm1 (hr (.r8, .reg .r12) (by simp))).trans hI.hi, hsi,
        keep _ _ (by native_decide) hI.left, keep _ _ (by native_decide) hI.next,
        keep _ _ (by native_decide) hI.laneNext, keep _ _ (by native_decide) hI.laneBase,
        keep _ _ (by native_decide) hI.factorMid, hrow⟩⟩)
  · simp only [hz', decide_false, Bool.false_eq_true, ite_false] at hpc1
    have hpc14 : st1.pc = Host.addrOf (k + b14Offset) := hpc1.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun o ↦ Host.addrOf (k + o)) b13_next)
    refine .done _ (Or.inl ⟨hpc14,
      ⟨hctx, hloc, hI.lane_lt, hbx, hsi, keep _ _ (by native_decide) hI.left, keep _ _ (by native_decide) hI.next,
        keep _ _ (by native_decide) hI.laneNext, ?_⟩⟩)
    intro i hi
    simpa only [show z + 1 = 64 by omega, partialRow_full _ _ _ _ hi] using hrow i hi

theorem next_lane (hp : Placed code k) (h : PreOk m0 segment weights slots) {lane : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b14Offset))
    (hI : LaneEnd m0 segment weights slots lane st.data) :
    Eventually (step1 Host.exe) (fun s ↦
      (s.pc = Host.addrOf (k + b15Offset) ∧ Done m0 segment weights slots s.data) ∨
      (s.pc = Host.addrOf (k + b3Offset) ∧ LaneHead m0 segment weights slots (lane + 1) s.data)) st := by
  have hwf := wf_frame h hI.ctx.frame.kept (ret := 0)
  refine exec_at (infix_of b14_in_code (by simp [b14]) hp) exit14 hwf nofun hpc
    (match_body hI.ctx.frame) fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hmem, hr, hk⟩ := ok14
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have hc := hI.ctx.of_pure hwf hm1 hmid hmem
  have hl := hI.lane_lt
  have hb : laneNe.eval (frameEnv m0 st.data frameBytes []) = decide (lane + 1 < 25) := by
    rw [laneNe, eval_not, eval_test, eval_load, fw_read hI.left, beq_ofNat (by omega) (by native_decide)]
    by_cases he : lane + 1 < 25 <;> simp [he] <;> omega
  simp only [PcOk, hb] at hpc1
  by_cases he : lane + 1 < 25
  · simp only [he, decide_true, ite_true] at hpc1
    exact .done _ (Or.inr ⟨hpc1.trans (label_of_infix hp b3_in_code rfl),
      ⟨⟨hc, Loc.of_dmem_eq hI.loc hd, he, (matchedReg hm1 (hk .rbx (by simp))).trans hI.rowReg,
        (matchedReg hm1 (hr (.r13, .load 0 144 8) (by simp))).trans (fw_read hI.next),
        (matchedReg hm1 (hr (.rbp, .load 0 152 8) (by simp))).trans (fw_read hI.laneNext),
        (matchedReg hm1 (hr (.r14, .load 0 160 8) (by simp))).trans (fw_read hI.left), hd.symm ▸ hI.row⟩,
        (matchedReg hm1 (hr (.r12, .load 0 128 8) (by simp))).trans (fw_read (hI.loc .slots0)),
        (matchedReg hm1 (hr (.rsi, .ptr 0 240) (by simp))).trans (eval_ptr0 240),
        (matchedReg hm1 (hr (.rdx, .reg .rsi) (by simp))).trans hI.scratch⟩⟩)
  · simp only [he, decide_false, Bool.false_eq_true, ite_false] at hpc1
    have hr : ElemsAt st1.data.dmem (rowA m0) (rowPrefix segment weights slots 25) 64 := by
      rw [← show lane + 1 = 25 by omega, hd]
      exact hI.row
    have hpc15 : st1.pc = Host.addrOf (k + b15Offset) := hpc1.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun o ↦ Host.addrOf (k + o)) b14_next)
    exact .done _ (Or.inl ⟨hpc15, ⟨hc, Loc.of_dmem_eq hI.loc hd, hr⟩⟩)

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
