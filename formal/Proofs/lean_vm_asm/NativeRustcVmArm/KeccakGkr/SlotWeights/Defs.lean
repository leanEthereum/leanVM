module

public import NativeRustcVmArm.KeccakGkr.Common
public import NativeRustcVmArm.KeccakGkr.SlotWeights.Exec
public import NativeRustcVmArm.Bus.Common
public import NativeRustcVmArm.Ring.Frame
public import NativeRustcVm.KeccakGkr.Open

/-! The `slot_weights` frame, its read-only arguments, and the partially accumulated row. -/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVm (Region)
open NativeRustcVm.KeccakGkr (slotLaneFactor slotRowPrefix weightsBytes)

@[expose] public section

abbrev rowA (m : MachineData) := m.regs.X5.toBitVec
abbrev wA (m : MachineData) := m.regs.X2.toBitVec
abbrev slotsA (m : MachineData) := m.regs.X3.toBitVec
abbrev segA (m : MachineData) := m.regs.X0.toBitVec
abbrev fb (m : MachineData) := base m 368
abbrev cell (a : BitVec 64) (i : Nat) := a + BitVec.ofNat 64 (24 * i)

def savedSlots : List (Nat × XReg) :=
  [(272, .X29), (280, .X30), (288, .X28), (296, .X27), (304, .X26), (312, .X25),
    (320, .X24), (328, .X23), (336, .X22), (344, .X21), (352, .X20), (360, .X19)]

abbrev Body (m0 m : MachineData) : Prop :=
  Fr m0 368 slotWeightsStack savedSlots [] (InRange (rowA m0) 1536) m

structure Context (m0 : MachineData) (segment weights slots : Array EW) : Prop where
  stack : StackOk m0 slotWeightsStack
  segSize : segment.size = 1
  segLen : m0.regs.X1.toNat = 1
  weightsSize : weights.size = 1600
  slotsLen : slots.size = m0.regs.X4.toNat
  slotSizes : slots.size = 25 ∨ slots.size = 50
  segAt : NativeRustcVm.EWsAt m0.dmem (segA m0) segment.toList
  weightsAt : NativeRustcVm.EWsAt m0.dmem (wA m0) weights.toList
  slotsAt : NativeRustcVm.EWsAt m0.dmem (slotsA m0) slots.toList
  areas : Areas m0 slotWeightsStack [ewsRegion (rowA m0) 64]
    [ewsRegion (segA m0) 1, ⟨wA m0, weightsBytes⟩, ewsRegion (slotsA m0) slots.size]

/-- The row part way through lane `lane`, with `i` of its slices already added. -/
def partialRow (segments weights slots : Array EW) (lane i z : Nat) : EW :=
  if z < i then (slotRowPrefix segments weights slots (lane + 1)).getD z 0
  else (slotRowPrefix segments weights slots lane).getD z 0

/-- The entry to the column loop. X21 counts the bit weights remaining after this lane. -/
structure Inner (m0 m : MachineData) (segments weights slots : Array EW) (lane i : Nat) : Prop where
  frame : Body m0 m
  nextLane : m.regs.X22.toNat = lane + 1
  remain : m.regs.X21.toNat = 1600 - 64 * (lane + 1)
  weightsPtr : m.regs.X20.toBitVec = cell (wA m0) (64 * lane)
  rowPtr : m.regs.X29.toBitVec = cell (rowA m0) i + 16#64
  offset : m.regs.X28.toNat = 24 * i + 16
  factor : (⟨m.regs.X25, m.regs.X27, m.regs.X19⟩ : EW) = slotLaneFactor segments slots lane
  row : ElemsAt m.dmem (rowA m0) (partialRow segments weights slots lane i) 64

end

public section

variable {m0 m : MachineData} {segment weights slots : Array EW}

/-- Recover the contract's named geometry. -/
theorem Context.of_pre (h : SlotWeightsPre segment weights slots m0) :
    Context m0 segment weights slots := by
  obtain ⟨hS, hseg, hln, hw, hs, hs', ha, hb, hc, hA⟩ := h
  exact ⟨hS, hseg, hln, hw, hs, hs', ha, hb, hc, hA⟩

theorem frame_le : 368 ≤ slotWeightsStack := by native_decide

theorem mul_le : 368 + ewMulStack ≤ slotWeightsStack := by native_decide

theorem savedSlots_le : ∀ p ∈ savedSlots, p.1 + 8 ≤ 368 := by native_decide

theorem row_ok (h : Context m0 segment weights slots) : Region.Ok m0.dmem ⟨rowA m0, 1536⟩ :=
  Areas.ok h.areas (Or.inl List.mem_cons_self)

theorem weights_ok (h : Context m0 segment weights slots) : Region.Ok m0.dmem ⟨wA m0, 38400⟩ :=
  Areas.ok h.areas (r := ⟨wA m0, weightsBytes⟩) (Or.inr (by simp))

theorem row_apart (h : Context m0 segment weights slots) :
    Apart (rowA m0) 1536 (fb m0) 368 :=
  apart_frame h.stack.2.1 frame_le (Areas.apart_stack h.areas List.mem_cons_self)

theorem row_weights (h : Context m0 segment weights slots) : Apart (rowA m0) 1536 (wA m0) 38400 :=
  Areas.apart_rs h.areas (w := ewsRegion (rowA m0) 64) (r := ⟨wA m0, weightsBytes⟩) (by simp) (by simp)

theorem Body.keep_read (h : Context m0 segment weights slots) (hb : Body m0 m)
    {r : Region} (hr : r ∈ [ewsRegion (segA m0) 1, ⟨wA m0, weightsBytes⟩,
      ewsRegion (slotsA m0) slots.size]) {bs : List UInt8}
    (hbs : bs.length = r.size) (hat : BytesAt m0.dmem r.addr bs) : BytesAt m.dmem r.addr bs := by
  have rok := Areas.ok h.areas (Or.inr hr)
  refine NativeRustcVm.BytesAt.of_sameOutside hat hb.same fun i hi hh ↦ ?_
  rw [hbs] at hi
  rcases hh with hh | hh
  · exact NativeRustcVm.Apart.not_inRange_add (Areas.stack_rs h.areas hr).symm rok.2
      (noWrap_stackBelow h.stack) hi hh
  · exact NativeRustcVm.Apart.not_inRange_add (Areas.apart_rs h.areas List.mem_cons_self hr).symm
      rok.2 (row_ok h).2 hi hh

theorem Body.weight_data (h : Context m0 segment weights slots) (hb : Body m0 m) :
    NativeRustcVm.EWsAt m.dmem (wA m0) weights.toList :=
  Body.keep_read h hb (r := ⟨wA m0, weightsBytes⟩) (by simp)
    (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.weightsSize]; rfl) h.weightsAt

theorem Body.slots_data (h : Context m0 segment weights slots) (hb : Body m0 m) :
    NativeRustcVm.EWsAt m.dmem (slotsA m0) slots.toList :=
  Body.keep_read h hb (r := ewsRegion (slotsA m0) slots.size) (by simp)
    (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; rfl) h.slotsAt

theorem Body.seg_data (h : Context m0 segment weights slots) (hb : Body m0 m) :
    NativeRustcVm.EWsAt m.dmem (segA m0) segment.toList :=
  Body.keep_read h hb (r := ewsRegion (segA m0) 1) (by simp)
    (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.segSize]; rfl) h.segAt

theorem partialRow_next (segments weights slots : Array EW) {lane i : Nat} (hi : i < 64) :
    (fun z ↦ if z = i then partialRow segments weights slots lane i i +
      slotLaneFactor segments slots lane * weights.getD (64 * lane + i) 0
      else partialRow segments weights slots lane i z) =
      partialRow segments weights slots lane (i + 1) := by
  funext z
  by_cases hz : z = i
  · subst z
    simp only [partialRow, Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true]
    exact (NativeRustcVm.KeccakGkr.slotRowPrefix_succ _ _ _ _ hi).symm
  · rw [ite_eq_right hz, partialRow, partialRow]
    by_cases h : z < i
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem update_element {d d' : DataMem} {a : BitVec 64} {f : Nat → EW} {N i : Nat} {v : EW}
    (h : ElemsAt d a f N) (hnw : NoWrap a (24 * N)) (hi : i < N)
    (hs : SameOutside d d' (InRange (cell a i) 24)) (hv : NativeRustcVm.EWAt d' (cell a i) v) :
    ElemsAt d' a (fun j ↦ if j = i then v else f j) N := by
  intro j hj
  by_cases he : j = i
  · subst j; simpa using hv
  · simp only [he, ite_false]
    refine NativeRustcVm.BytesAt.of_sameOutside_apart (h j hj) hs ?_ ?_ ?_
    · rw [NativeRustcVm.length_ewBytes]
      rcases Nat.lt_or_gt_of_ne he with hlt | hgt
      · exact apart_in hnw (by omega) (by omega)
      · exact (apart_in hnw (by omega) (by omega)).symm
    · rw [NativeRustcVm.length_ewBytes]
      exact NativeRustcVm.NoWrap.sub hnw (by omega)
    · exact NativeRustcVm.NoWrap.sub hnw (by omega)

end

end NativeRustcVmArm.KeccakGkr.SlotWeights
