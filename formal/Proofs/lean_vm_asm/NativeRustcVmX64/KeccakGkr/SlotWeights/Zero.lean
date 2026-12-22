module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Pro
public import NativeRustcVmX64.KeccakGkr.SlotWeights.Defs
public import NativeRustcVmX64.Arrays.Common

/-! Zeroing the row and setting up the fixed loop locals. -/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm.Model
open NativeRustcVmX64.Vm.SlotWeights
open NativeRustcVmX64.Arrays
open NativeRustcVm.Transcript (off off_off off_zero Mapped.keeps)

public section

variable [Host] {k : Nat} {m0 : MachineData} {segment weights slots : Array EW}

omit [Host] in
theorem mid_writesIn {o : Nat} {s : SState} (h : MidOk frameBytes o savedSlots s = true) :
    writesIn s = true := by
  simp only [MidOk, Bool.and_eq_true] at h
  exact h.1.1.2

theorem zero_row (hp : Placed code k) (h : PreOk m0 segment weights slots) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b2Offset)) (hI : ProDone m0 segment weights slots st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b3Offset) ∧
      LaneHead m0 segment weights slots 0 s.data) st := by
  have hF : frameBytes = 352 := rfl
  let rs := [(rowA m0, 1536)]
  have hap := apart_frame h.rowStack h.st.1 frame_le
  have hwf : (frameEnv m0 st.data frameBytes rs (fun _ ↦ 0) 0).WF := wf h hI.ctx.frame.kept
    (fun x hx ↦ by
      rw [List.mem_singleton] at hx
      subst x
      exact ⟨Mapped.keeps h.row.1 hI.ctx.frame.kept, h.row.2⟩)
    (List.pairwise_pair.mpr (Apart.symm' hap))
  have hrbx : reg st.data .rbx = (Sym.ptr 1 0).eval (frameEnv m0 st.data frameBytes rs) := by
    change reg st.data .rbx = rowA m0 + 0#64
    rw [BitVec.add_zero, hI.rowReg]
  have hm : Match (frameEnv m0 st.data frameBytes rs (fun _ ↦ 0) 0) (zeroS slots.size) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.ctx.frame.rsp_eval, hrbx, hI.countReg, trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) (exit_b2 h.slotSize) hwf nofun hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hmem, hzero, h32, h128, h96, h136, _, h104,
    hbx, hbp, h14, h13, h12, hsi, hdx⟩ := ok_b2 h.slotSize
  have hf := hI.ctx.frame.of_block hwf hm1 hmid slots_le
  have hs := sameOutside_W2 hwf hm1 (r := 0) (r' := 1) rfl rfl
    (W := fun j ↦ j < frameBytes) (W' := fun _ ↦ True) fun w hw ↦ by
      rcases hmem w hw with ⟨h0, hle, -⟩ | ⟨h1, hle⟩
      · exact Or.inl ⟨h0, by omega, fun _ _ ht ↦ by omega⟩
      · exact Or.inr ⟨h1, hle, fun _ _ _ ↦ trivial⟩
  have hctx : Ctx m0 8 st1.data := hI.ctx.step hf hs fun q hq ↦ by
    rcases hq with ⟨j, hj, hj', rfl⟩ | hq
    · have hN := (frame_ok h hI.ctx.frame.kept).2
      unfold NativeRustcVm.NoWrap at hN
      exact Or.inr (frame_in_stack h (NativeRustcVm.Transcript.inRange_off_self hj' (by omega)))
    · exact Or.inl (inRange_of_touch h.row.2 hq)
  have hkSize : (eqKernel segment).size = 2 := by
    rw [NativeVm.Math.Keccak.eqKernel_size, h.segSize]
    rfl
  have hK0 := ewsAt_getD hI.kernel (i := 0) (by omega)
  have hK1 := ewsAt_getD hI.kernel (i := 1) (by omega)
  rw [Nat.mul_zero, off_zero, NativeRustcVm.ewAt_iff] at hK0
  rw [Nat.mul_one, off_off, NativeRustcVm.ewAt_iff] at hK1
  have hw40 : FWord m0 st.data 40 (ew0 segment).c0.toBitVec := by
    simpa only [UInt64.ofBitVec_toBitVec] using hK0.1
  have hw48 : FWord m0 st.data 48 (ew0 segment).c1.toBitVec := by
    simpa only [off_off, UInt64.ofBitVec_toBitVec] using hK0.2.1
  have hw56 : FWord m0 st.data 56 (ew0 segment).c2.toBitVec := by
    simpa only [off_off, UInt64.ofBitVec_toBitVec] using hK0.2.2
  have hw64 : FWord m0 st.data 64 (ew1 segment).c0.toBitVec := by
    simpa only [UInt64.ofBitVec_toBitVec] using hK1.1
  have hw72 : FWord m0 st.data 72 (ew1 segment).c1.toBitVec := by
    simpa only [off_off, UInt64.ofBitVec_toBitVec] using hK1.2.1
  have hw80 : FWord m0 st.data 80 (ew1 segment).c2.toBitVec := by
    simpa only [off_off, UInt64.ofBitVec_toBitVec] using hK1.2.2
  have keep (o : Nat) (v : BitVec 64) (hlo : 40 ≤ o) (ho : o + 8 ≤ 96)
      (hv : FWord m0 st.data o v) : FWord m0 st1.data o v :=
    fw_keep hwf hm1 (mid_writesIn hmid) (by omega) hv fun w hw hr ↦ by
      rcases hmem w hw with ⟨_, _, hh | hh⟩ | ⟨hh, _⟩
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
      · omega
  have hloc : Loc m0 st1.data segment slots := by
    intro o v hv
    cases hv
    · have hp := fw_write (o := 32) (v := .ptr 1 0) hm1 (by native_decide) h32
      change FWord m0 st1.data 32 (rowA m0 + 0#64) at hp
      rwa [BitVec.add_zero] at hp
    · exact keep _ _ (by native_decide) (by native_decide) hw40
    · exact keep _ _ (by native_decide) (by native_decide) hw48
    · exact keep _ _ (by native_decide) (by native_decide) hw56
    · exact keep _ _ (by native_decide) (by native_decide) hw64
    · exact keep _ _ (by native_decide) (by native_decide) hw72
    · exact keep _ _ (by native_decide) (by native_decide) hw80
    · exact keep _ _ (by native_decide) (by native_decide) hI.accepted
    · have hw := fw_write (o := 96) (v := addS (.reg .r12) (.lit 600)) hm1 (by native_decide) h96
      rwa [eval_add, eval_reg, frame_reg, eval_lit, hI.slotReg] at hw
    · exact fw_write (o := 104) (v := .lit (slots.size - 25)) hm1 (by native_decide) h104
    · have hw := fw_write (o := 128) (v := .reg .r12) hm1 (by native_decide) h128
      rwa [eval_reg, frame_reg, hI.slotReg] at hw
    · exact fw_write (o := 136) (v := .lit slots.size) hm1 (by native_decide) h136
  have hrows : ElemsAt st1.data.dmem (rowA m0) (rowPrefix segment weights slots 0) 64 := by
    intro z hz
    rw [rowPrefix, NativeRustcVm.KeccakGkr.slotRowPrefix_zero _ _ _ hz]
    exact Match.ewAt_write (r := 1) (o := 24 * z) (v0 := .lit 0) (v1 := .lit 0) (v2 := .lit 0)
      hm1 rfl (by omega) (hzero z hz).1 (hzero z hz).2.1 (hzero z hz).2.2
  simp only [PcOk] at hpc1
  refine .done _ ⟨hpc1.trans (by rw [Nat.add_assoc]; exact congrArg (fun o ↦ Host.addrOf (k + o)) b2_next),
    ⟨⟨hctx, hloc, by native_decide, ?_, ?_, hm1.regs _ _ hbp, hm1.regs _ _ h14, hrows⟩,
      (hm1.regs _ _ h12).trans hI.slotReg, ?_, ?_⟩⟩
  · exact (hm1.regs _ _ hbx).trans (show rowA m0 + 0#64 = rowA m0 from BitVec.add_zero _)
  · rw [off_zero]
    exact (hm1.regs _ _ h13).trans hI.weightsReg
  · exact (hm1.regs _ _ hsi).trans (eval_ptr0 240)
  · exact (hm1.regs _ _ hdx).trans (eval_ptr0 184)

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
