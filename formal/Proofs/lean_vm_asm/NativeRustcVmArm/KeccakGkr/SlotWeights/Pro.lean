module

public import NativeRustcVmArm.KeccakGkr.SlotWeights.Defs
public import Bridge.NativeRustcVmArm.Code.Vm.EqKernel.Names
public import NativeRustcVmArm.Bus.GkrCommon

/-! Save the frame, then form the two segment weights at offsets 80 and 104. -/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.SlotWeights
open NativeRustcVm (Region)

@[expose] public section

abbrev localAddr (m0 : MachineData) (o : Nat) := fb m0 + BitVec.ofNat 64 o

structure Prologue (m0 m : MachineData) (segment : Array EW) : Prop where
  frame : Body m0 m
  slotAddr : NativeRustcVm.WordAt m.dmem (localAddr m0 64) m0.regs.X3
  kernel : NativeRustcVm.EWsAt m.dmem (localAddr m0 80) (eqKernel segment).toList
  x0 : m.regs.X0 = 1
  rowPtr : m.regs.X22.toBitVec = rowA m0
  weightsPtr : m.regs.X20.toBitVec = wA m0
  x23 : m.regs.X23 = m0.regs.X4

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {segment weights slots : Array EW}

/-- The prologue's `eq_kernel` call fits the fixed two-element local buffer. -/
theorem prologue (hp : Placed code k) (h : Context m0 segment weights slots)
    (heq : Spec (label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b1Offset) ∧ Prologue m0 st.data segment)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hn := h.stack.2.1
  have hs : 368 + eqKernelStack ≤ slotWeightsStack := by native_decide
  have hnF : 368 ≤ m0.regs.SP.toNat := Nat.le_trans frame_le hn
  have hframe := frame_mapped h.stack frame_le
  have hwf := Bus.wf_env0 h.stack (F := 368) frame_le
  have hentry : Match (Bus.env0 m0 368) entryS m0 := Bus.match_entry h.stack frame_le rfl
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) e0 hwf hentry fun st hm hpc ↦ ?_
  have hb : Body m0 st.data := Fr.ofPrologue hn frame_le hm hwf rfl (by native_decide) savedSlots_le
    (by native_decide) (by native_decide)
  have w64 := Bus.wordAt_write hm (r := 0) (o := 64) (v := .reg .X3) rfl (by native_decide) (by native_decide)
  have x0 : st.data.regs.X0 = m0.regs.X0 := UInt64.toBitVec_inj.mp (hm.regs .X0 _ rfl)
  have x1 : st.data.regs.X1.toNat = 1 := by
    rw [show st.data.regs.X1 = m0.regs.X1 from UInt64.toBitVec_inj.mp (hm.regs .X1 _ rfl), h.segLen]
  have x2 : st.data.regs.X2.toBitVec = localAddr m0 80 := hm.regs .X2 _ rfl
  have x3 : st.data.regs.X3.toNat = 2 := congrArg BitVec.toNat (hm.regs .X3 _ rfl)
  have r22 : st.data.regs.X22.toBitVec = rowA m0 := hm.regs .X22 _ rfl
  have r20 : st.data.regs.X20.toBitVec = wA m0 := hm.regs .X20 _ rfl
  have r23 : st.data.regs.X23 = m0.regs.X4 := UInt64.toBitVec_inj.mp (hm.regs .X23 _ rfl)
  have ss := hb.stackOk h.stack (by native_decide) hs
  have segOk : Region.Ok m0.dmem (ewsRegion (segA m0) 1) := Areas.ok h.areas (Or.inr (by simp))
  have segApart : Apart (segA m0) 24 (stackBelow m0 slotWeightsStack) slotWeightsStack :=
    (Areas.stack_rs h.areas (r := ewsRegion (segA m0) 1) (by simp)).symm
  have fo : NoWrap (fb m0) 368 := base_noWrap hnF
  have eo : NoWrap (localAddr m0 80) 48 := NativeRustcVm.NoWrap.sub fo (by native_decide)
  have ea : Apart (stackBelow st.data eqKernelStack) eqKernelStack (fb m0) 368 := by
    have hbnd := Nat.le_trans hs hn
    unfold Apart
    rw [stackBelow_eq hb.sp hbnd, base_toNat hbnd, base_toNat hnF]
    omega
  have f80 : (localAddr m0 80).toNat = (fb m0).toNat + 80 :=
    NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at fo; omega)
  have eqPre : EqKernelPre st.data := by
    refine ⟨ss, by rw [x1]; native_decide, ?_, ?_, ?_⟩
    · unfold SliceOk Readable OffStack
      rw [x0, x1]
      exact ⟨⟨fun i hi ↦ hb.kept _ (segOk.1 i hi), segOk.2⟩, hb.apart hn segApart hs⟩
    · unfold SliceOk Readable OffStack
      rw [x2, x3]
      refine ⟨⟨fun i hi ↦ hb.kept _ ?_, eo⟩, ?_⟩
      · rw [NativeRustcVm.addr_add_add]
        exact hframe _ (by omega)
      · exact (NativeRustcVm.Apart.mono_right ea (y := localAddr m0 80) (n' := 48)
          (by rw [f80]; omega) (by rw [f80]; omega)).symm
    · rw [show st.data.regs.X0 = _ from x0, x1, x2, x3]
      have hf := apart_frame hn frame_le segApart
      exact NativeRustcVm.Apart.mono_right hf (x := fb m0) (N := 368)
        (by rw [f80]; omega) (by rw [f80]; omega)
  have sliced : slice st.data st.data.regs.X0 st.data.regs.X1 = segment := by
    rw [slice, x0, x1, ← h.segSize, ← Array.length_toList,
      NativeRustcVm.ewsOf_of_ewsAt (Body.seg_data h hb), Array.toArray_toList]
  have hp0 : st.pc = Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel ∧
      retOf st.data = Host.addrOf (k + b1Offset) := by
    simpa only [PcOk, Nat.add_assoc, b0_next] using hpc
  refine Fr.leafIn hb hn hs (lo := 80) (n := 48) (by native_decide) (by native_decide) (by native_decide)
    (fun q hr ↦ NativeRustcVm.Apart.not_inRange (row_apart h) (row_ok h).2 fo hr)
    heq hp0 eqPre (fun m' hq ↦ ⟨?_, hq.2.2⟩) (fun m' hb' hq hk ↦ .done _ ?_)
  · apply NativeRustcVm.SameOutside.mono hq.2.1
    intro q hq
    rcases hq with hq | hq
    · rw [x2, x3] at hq
      exact Or.inr (Or.inl hq)
    · exact Or.inl hq
  · have eq := hq.1
    rw [x1, x2, x3, sliced, ite_eq_left (by decide : 2 ^ 1 ≤ 2)] at eq
    have wc : NativeRustcVm.WordAt m'.dmem (localAddr m0 64) m0.regs.X3 := by
      refine NativeRustcVm.BytesAt.of_sameOutside w64 hq.2.1 fun i hi hh ↦ ?_
      rw [NativeRustcVm.length_wordBytes] at hi
      rw [NativeRustcVm.addr_add_add] at hh
      rcases hh with hh | hh
      · rw [x2, x3] at hh
        exact NativeRustcVm.not_inRange_sub fo (by decide : 80 + 48 ≤ 368) (by omega)
          (show _ < 80 ∨ 80 + 48 ≤ 64 + i by omega) hh
      · exact NativeRustcVm.Apart.not_inRange ea (noWrap_stackBelow ss) fo hh
          (NativeRustcVm.inRange_add (by omega) (by unfold NoWrap at fo; omega))
    exact ⟨rfl, hb', wc, eq.2.2, eq.1,
      (congrArg UInt64.toBitVec (hk .X22 rfl)).trans r22,
      (congrArg UInt64.toBitVec (hk .X20 rfl)).trans r20, (hk .X23 rfl).trans r23⟩

end

end NativeRustcVmArm.KeccakGkr.SlotWeights
