module

public import NativeRustcVmArm.KeccakGkr.SlotWeights.SegB

/-! Machine correctness of the lane-major `slot_weights` opening row. -/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.SlotWeights
open NativeRustcVmArm.Bus.Gkr (at_pc)

public section

variable [Host] {k : Nat} {m0 m : MachineData} {segment weights slots : Array EW}

private theorem epilogue (hp : Placed code k) (h : Context m0 segment weights slots)
    (p : Lane m0 m (eqKernel segment) weights slots 25) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ SlotWeightsPost segment weights slots m0 st.data)
      ⟨m, Host.addrOf (k + b13Offset)⟩ := by
  let env := Env.ofMachine m [(fb m0, 368)]
  have fw : env.WF := Bus.wf_frame h.stack frame_le p.frame.kept
  have mm : Match env bodyS m := Bus.match_frame h.stack frame_le rfl p.frame.sp
  refine exec_then (b13_in_code.trans hp.1 (by simp [b13])) e13 fw mm fun st hm pc ↦ .done _ ?_
  obtain ⟨rt, sv⟩ := p.frame.exit hm fw (by decide)
  have hd : st.data.dmem = m.dmem := hm.dmem_eq fw rfl
  refine ⟨?_, ?_, ?_, ?_, sv⟩
  · simpa only [PcOk, rt] using pc
  · have w8 := p.fixed.words (8, 1) (by simp [locals])
    have ht : env.load 0 8 8 = 1#64 := load_word w8
    apply UInt64.toBitVec_inj.mp
    change (st.data.regs.getXReg .X0).toBitVec = 1#64
    rw [hm.regs .X0 _ rfl]
    sym_simp
    rw [ht]
    decide
  · rw [hd]
    apply ElemsAt.ewsAt
    intro i hi
    rw [Array.length_toList, NativeRustcVm.KeccakGkr.slotRow_size] at hi
    change NativeRustcVm.EWAt m.dmem (cell (rowA m0) i)
      ((NativeRustcVm.KeccakGkr.slotRow segment weights slots).toList.getD i 0)
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]
    exact p.row i hi
  · rw [Writes, hd]
    intro a ha
    exact p.frame.same a (by
      intro hr
      apply ha
      rw [NativeRustcVm.inAny_cons_iff]
      rcases hr with hs | ho
      · exact Or.inl hs
      · right
        rw [NativeRustcVm.inAny_cons_iff]
        left
        rw [NativeRustcVm.region_holds_iff (show NativeRustcVm.NoWrap (rowA m0) 1536 from (row_ok h).2)]
        exact (Sym.inRange_iff (row_ok h).2).mp ho)

/-- `slot_weights` returns the exact opening row, modifying only that row and its own stack. -/
theorem slotWeights_spec (hp : Placed code k)
    (heq : Spec (Kraken.label! NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hmul : Mul) (hmemcpy : Copy)
    (segment weights slots : Array EW) :
    Spec (Kraken.label! NativeRustcVmArm.Vm.SlotWeights.entryLabel)
      (SlotWeightsPre segment weights slots) (SlotWeightsPost segment weights slots) := by
  intro m0 hpre
  have h := Context.of_pre hpre
  have entry : Kraken.Labels.label! NativeRustcVmArm.Vm.SlotWeights.entryLabel = Host.addrOf (k + b0Offset) :=
    hp.label entry_at
  rw [entry]
  refine (prologue hp h heq).bind fun s1 ⟨pc1, p1⟩ ↦ ?_
  refine at_pc pc1 ((initializeRow hp h p1).bind fun s2 ⟨pc2, p2⟩ ↦ ?_)
  have hsz : (eqKernel segment).size = 2 := by rw [NativeVm.Math.Keccak.eqKernel_size, h.segSize]; rfl
  refine at_pc pc2 ((lanes hp h hmul hmemcpy hsz 25 0 rfl (by decide) p2).bind fun s3 ⟨pc3, p3⟩ ↦ ?_)
  exact at_pc pc3 (epilogue hp h p3)

end

end NativeRustcVmArm.KeccakGkr.SlotWeights
