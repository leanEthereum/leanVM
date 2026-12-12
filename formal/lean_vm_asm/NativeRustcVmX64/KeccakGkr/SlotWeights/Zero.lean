module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Pro
public import NativeRustcVmX64.KeccakGkr.SlotWeights.Defs

/-! Zeroing the row and setting up the fixed loop locals. -/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm.Model
open NativeRustcVmX64.Vm.SlotWeights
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
  have hF : frameBytes = 192 := rfl
  let rs := [(rowA m0, 1024)]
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
  obtain ⟨hmid, hmem, hzero, h64, h72, h80, h88, h96, h104, h112, hbx, hbp, h12, h15⟩ := ok_b2 h.slotSize
  have hf := hI.ctx.frame.of_block hwf hm1 hmid slots_le
  have hs := sameOutside_W2 hwf hm1 (r := 0) (r' := 1) rfl rfl
    (W := fun j ↦ j < frameBytes) (W' := fun _ ↦ True) fun w hw ↦ by
      rcases hmem w hw with ⟨h0, -, hle⟩ | ⟨h1, hle⟩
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
  have a24 : FWord m0 st.data 24 (ew0 segment).c0.toBitVec := by
    simpa only [UInt64.ofBitVec_toBitVec] using hK0.1
  have a32 : FWord m0 st.data 32 (ew0 segment).c1.toBitVec := by
    simpa only [off_off, UInt64.ofBitVec_toBitVec] using hK0.2
  have a40 : FWord m0 st.data 40 (ew1 segment).c0.toBitVec := by
    simpa only [UInt64.ofBitVec_toBitVec] using hK1.1
  have a48 : FWord m0 st.data 48 (ew1 segment).c1.toBitVec := by
    simpa only [off_off, UInt64.ofBitVec_toBitVec] using hK1.2
  have keep (o : Nat) (v : BitVec 64) (ho : o + 8 ≤ 64) (hv : FWord m0 st.data o v) :
      FWord m0 st1.data o v := fw_keep hwf hm1 (mid_writesIn hmid) (by omega) hv fun w hw hr ↦ by
    rcases hmem w hw with ⟨-, hge, -⟩ | ⟨h1, -⟩
    · exact Or.inr (by omega)
    · omega
  have hloc : Loc m0 st1.data segment slots := by
    intro o v hv
    cases hv
    · exact keep _ _ (by decide) hI.slotBase
    · exact keep _ _ (by decide) hI.accepted
    · simpa only [Sym.eval, fw_read a48] using fw_write (o := 64) (v := .load 0 48 8) hm1 (by decide) h64
    · simpa only [Sym.eval, fw_read a40] using fw_write (o := 72) (v := .load 0 40 8) hm1 (by decide) h72
    · simpa only [Sym.eval, BinOp.apply, ext_W64, low_W64, fw_read hI.slotBase, off, BitVec.add_comm]
        using fw_write (o := 80) (v := .bin .add .W64 (.lit 400) (.load 0 16 8)) hm1 (by decide) h80
    · simpa only [Sym.eval, fw_read a32] using fw_write (o := 88) (v := .load 0 32 8) hm1 (by decide) h88
    · simpa only [Sym.eval, fw_read a24] using fw_write (o := 96) (v := .load 0 24 8) hm1 (by decide) h96
    · exact fw_write (o := 104) (v := .lit (slots.size - 25)) hm1 (by decide) h104
    · exact fw_write (o := 112) (v := .lit slots.size) hm1 (by decide) h112
  have hrows : ElemsAt st1.data.dmem (rowA m0) (rowPrefix segment weights slots 0) 64 := by
    intro z hz
    rw [rowPrefix, NativeRustcVm.KeccakGkr.slotRowPrefix_zero _ _ _ hz]
    exact Match.ewAt_write (r := 1) (o := 16 * z) (v0 := .lit 0) (v1 := .lit 0)
      hm1 rfl (by omega) (hzero z hz).1 (hzero z hz).2
  simp only [PcOk] at hpc1
  refine .done _ ⟨hpc1.trans (by rw [Nat.add_assoc]; exact congrArg (fun o ↦ Host.addrOf (k + o)) b2_next),
    ⟨hctx, hloc, by decide, ?_, ?_, hm1.regs _ _ hbp, hm1.regs _ _ h12, hrows⟩⟩
  · rw [show reg st1.data .rbx = _ from hm1.regs _ _ hbx]
    simp [Sym.eval, rs]
  · rw [off_zero]
    exact (hm1.regs _ _ h15).trans hI.weightsReg

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
