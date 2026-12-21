module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Store

/-!
# `slot_weights` on x86-64

The function computes the segment equality table, zeroes the slice row, then adds each lane's
contribution. The outer loop computes one weight per lane, and the inner loop multiplies that
weight by each of the lane's slice weights and adds the result to the corresponding slice.
-/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Arrays NativeVm.Model
open NativeRustcVmX64.Vm.SlotWeights

public section

variable [Host] {k : Nat} {m0 : MachineData} {segment weights slots : Array EW}

private theorem slice_loop (hp : Placed code k) (h : PreOk m0 segment weights slots)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {lane : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b12Offset))
    (hI : SliceHead m0 segment weights slots lane 0 st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b14Offset) ∧
      LaneEnd m0 segment weights slots lane s.data) st :=
  loop (fun n st ↦ ∃ z, n = 64 - z ∧ z < 64 ∧ st.pc = Host.addrOf (k + b12Offset) ∧
      SliceHead m0 segment weights slots lane z st.data)
    (fun _ _ ⟨z, hn, hz, hpc, hI⟩ ↦ (slice_mul hp h hmul hz hpc hI).bind fun _ ⟨hpc', hi⟩ ↦
      (slice_store hp h hz hpc' hi).mono fun _ hs ↦ by
        rcases hs with hs | ⟨hlt, hp', hs⟩
        · exact Or.inl hs
        · exact Or.inr ⟨64 - (z + 1), by omega, z + 1, rfl, hlt, hp', hs⟩)
    ⟨0, rfl, by decide, hpc, hI⟩

private theorem lane_loop (hp : Placed code k) (h : PreOk m0 segment weights slots)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (hI : LaneHead m0 segment weights slots 0 st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b15Offset) ∧
      Done m0 segment weights slots s.data) st :=
  loop (fun n st ↦ ∃ lane, n = 25 - lane ∧ st.pc = Host.addrOf (k + b3Offset) ∧
      LaneHead m0 segment weights slots lane st.data)
    (fun _ _ ⟨lane, hn, hpc, hI⟩ ↦ (lane_factor hp h hmul hpc hI).bind fun _ ⟨hpc', hi⟩ ↦
      (slice_start hp h hpc' hi).bind fun _ ⟨hpc', hi⟩ ↦
      (slice_loop hp h hmul hpc' hi).bind fun _ ⟨hpc', hi⟩ ↦
      (next_lane hp h hpc' hi).mono fun _ hs ↦ by
        rcases hs with hs | ⟨hp', hs⟩
        · exact Or.inl hs
        · exact Or.inr ⟨25 - (lane + 1), by have := hI.lane_lt; omega, lane + 1, rfl, hp', hs⟩)
    ⟨0, rfl, hpc, hI⟩

/-- `slot_weights` computes the factored model row and preserves the caller's frame. -/
theorem slotWeights_spec (hp : Placed code k)
    (heq : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (segment weights slots : Array EW) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SlotWeights.entryLabel) (SlotWeightsPre segment weights slots)
      (SlotWeightsPost segment weights slots) := by
  intro m0 hpre
  have h := preOk hpre
  unfold NativeRustcVmX64.Vm.SlotWeights.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.SlotWeights.entry_at]
  refine (prologue hp h heq).bind fun _ ⟨hpc, hI⟩ ↦ ?_
  refine (zero_row hp h hpc hI).bind fun _ ⟨hpc, hI⟩ ↦ ?_
  refine (lane_loop hp h hmul hpc hI).bind fun st ⟨hpc, hI⟩ ↦ ?_
  have hwf := wf_frame h hI.ctx.frame.kept (ret := 0)
  refine exec_at (infix_of b15_in_code (by simp [b15]) hp) exit_b15 hwf nofun hpc
    (match_body hI.ctx.frame) fun st' hm hpc' ↦ .done _ ?_
  obtain ⟨hepi, hmem, hrax⟩ := ok_b15
  obtain ⟨hsv, hrsp⟩ := hI.ctx.frame.epilogue hwf hm hepi
  have hd := hm.dmem_eq hwf hmem
  simp only [PcOk] at hpc'
  refine ⟨hpc'.trans (hI.ctx.frame.load_ret h.st frame_le), hrsp, ?_, ?_, ?_, hsv⟩
  · show (reg st'.data .rax).toNat % 256 = 1
    rw [matchedReg hm hrax]
    simp only [Sym.eval, fw_read (hI.loc .status)]
    rfl
  · rw [hd]
    apply ElemsAt.ewsAt
    have hs := NativeRustcVm.KeccakGkr.slotRow_size segment weights slots
    rw [Array.length_toList, hs]
    intro i hi
    dsimp only
    rw [← NativeVm.Equiv.Keccak.getD_toArray, Array.toArray_toList]
    exact hI.row i hi
  · intro q hq
    rw [hd]
    apply hI.ctx.outside q
    rintro (ho | ho)
    · exact hq ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ho⟩
    · exact hq ⟨_, List.mem_cons_self, ho⟩

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
