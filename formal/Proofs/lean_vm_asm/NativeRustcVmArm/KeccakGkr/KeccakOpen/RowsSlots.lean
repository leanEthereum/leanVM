module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.RowsKernel
public import Bridge.NativeRustcVmArm.Code.Vm.SlotWeights.Names

/-! The two calls to `slot_weights` use disjoint output rows and slices of the shared slot kernel. -/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVm (Region EWsAt)
open NativeRustcVm.KeccakGkr (off claimBytes weightsBytes weightsOff ClaimAt WeightsAt)
open LeanVM.Protocol.Verifier

@[expose] public section

abbrev rowClaim (b : Bool) (first claim : KeccakClaimW) : KeccakClaimW := if b then first else claim
abbrev rowClaimA (b : Bool) (m : MachineData) : BitVec 64 :=
  if b then m.regs.X3.toBitVec else m.regs.X4.toBitVec
abbrev rowWeightsA (b : Bool) (m : MachineData) : BitVec 64 :=
  if b then scA m else off (scA m) weightsOff
abbrev rowDstOff (b : Bool) : Nat := if b then 1536 else 0
abbrev rowDst (b : Bool) (m : MachineData) : BitVec 64 := if b then comRowA m else inRowA m
abbrev rowSlotStart (b : Bool) : Nat := if b then 25 else 0
abbrev rowSlotCount (b : Bool) : Nat := if b then 25 else 50
abbrev rowSegment (c : KeccakClaimW) (n : Nat) : Array EW := c.point.extract (n - 4) c.point.size
abbrev rowSlots (b : Bool) (sl : Array EW) : Array EW := sl.extract (rowSlotStart b) 50

/-- The ABI of either row call. -/
structure RowArgs (b : Bool) (m st : MachineData) (n : Nat) : Prop where
  addr : st.regs.X0.toBitVec = off (rowClaimA b m) (424 + 24 * (n - 4))
  len : st.regs.X1.toNat = 1
  weights : st.regs.X2.toBitVec = rowWeightsA b m
  slots : st.regs.X3.toBitVec = off (eqA m) (24 * rowSlotStart b)
  count : st.regs.X4.toNat = rowSlotCount b
  dst : st.regs.X5.toBitVec = rowDst b m

end

public section

variable [Labels] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 st : MachineData}

/-- The callee's footprints follow from the opening's larger footprints. -/
theorem row_slot_pre (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st) (b : Bool)
    (hr : RowArgs b m0 st inst.size) {sl : Array EW} (hsl : sl.size = 64)
    (he : EWsAt st.dmem (eqA m0) sl.toList) :
    SlotWeightsPre (rowSegment (rowClaim b first claim) inst.size) (rowClaim b first claim).weights
      (rowSlots b sl) st := by
  have hh := row_preFacts h
  have hmax := hh.instMax
  have ha := pre_areas h
  let c := rowClaim b first claim
  let cp : Region := ⟨rowClaimA b m0, claimBytes⟩
  let wp : Region := ⟨rowWeightsA b m0, weightsBytes⟩
  let row : Region := ewsRegion (rowDst b m0) 64
  let o := 424 + 24 * (inst.size - 4)
  let sp : Region := ewsRegion (off cp.addr o) 1
  let so := 24 * rowSlotStart b
  let sr : Region := ewsRegion (off (eqA m0) so) (rowSlotCount b)
  have cpMem : cp ∈ rsOf a inst.size m0 := by cases b <;> simp [cp, rowClaimA]
  have wpMem : wp ∈ rsOf a inst.size m0 := by cases b <;> simp [wp, rowWeightsA]
  have cpOk := Areas.ok ha (Or.inr cpMem)
  have wpOk := Areas.ok ha (Or.inr wpMem)
  have eqOk := Areas.ok ha (Or.inl mem_eq)
  have rowsOk := Areas.ok ha (Or.inl mem_rows)
  have hlo : o + sp.size ≤ cp.size := by
    change 424 + 24 * (inst.size - 4) + 24 ≤ claimBytes
    unfold claimBytes
    omega
  have hso : so + sr.size ≤ (eqR m0).size := by
    change 24 * rowSlotStart b + 24 * rowSlotCount b ≤ 1536
    cases b <;> native_decide
  have hro : rowDstOff b + row.size ≤ (rowsR m0).size := by
    change rowDstOff b + 1536 ≤ 3072
    cases b <;> native_decide
  have hdst : row.addr = off (inRowA m0) (rowDstOff b) := by
    cases b
    · exact (NativeRustcVm.addr_add_zero _).symm
    · exact (NativeRustcVm.addr_add_add ..).symm
  have hsn : 0 < sr.size := by
    change 0 < 24 * rowSlotCount b
    cases b <;> native_decide
  have hrn : 0 < row.size := by show 0 < 1536; native_decide
  have hpn : 0 < sp.size := by show 0 < 24; native_decide
  have hz : c.point.size = inst.size - 4 + 1 := by cases b; exact hh.claimSize; exact hh.firstSize
  have segSz : (rowSegment c inst.size).size = 1 := by
    rw [Array.size_extract, Nat.min_self, hz]
    omega
  have slotSz : (rowSlots b sl).size = rowSlotCount b := by
    rw [Array.size_extract, hsl]
    cases b <;> native_decide
  have hc : ClaimAt m0.dmem cp.addr c := by cases b; exact hh.claimAt; exact hh.firstAt
  have hw : WeightsAt m0.dmem wp.addr c := by cases b; exact hh.claimWeights; exact hh.firstWeights
  have hsegAt : EWsAt st.dmem sp.addr (rowSegment c inst.size).toList := by
    have hx := rows_extract hc.2.2.2.2 (inst.size - 4) c.point.size
    change EWsAt m0.dmem (off (off (off cp.addr 416) 8) (24 * (inst.size - 4))) _ at hx
    simp only [off, NativeRustcVm.addr_add_add] at hx
    exact read_bytes h hb cpMem (o := o) (by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, segSz]; exact hlo) hx
  have hwpAt : EWsAt st.dmem wp.addr c.weights.toList := by
    have hx : EWsAt m0.dmem (off wp.addr 0) c.weights.toList := by simpa only [NativeRustcVm.addr_add_zero] using hw.2
    have hy := read_bytes h hb wpMem (o := 0) (by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hw.1]
      show 0 + 24 * keccakBits ≤ weightsBytes
      native_decide) hx
    change EWsAt st.dmem (wp.addr + BitVec.ofNat 64 0) c.weights.toList at hy
    rwa [NativeRustcVm.addr_add_zero] at hy
  have hstack : 448 + slotWeightsStack ≤ keccakOpenStack := by native_decide
  have rStack : Apart (stackBelow st slotWeightsStack) slotWeightsStack row.addr row.size := by
    rw [hdst]
    exact (rows_slice_stack h hb rowsOk (Areas.apart_stack ha mem_rows) hro hrn hstack).symm
  have spStack : Apart (stackBelow st slotWeightsStack) slotWeightsStack sp.addr sp.size :=
    (rows_slice_stack h hb cpOk (Areas.stack_rs ha cpMem).symm hlo hpn hstack).symm
  have wpStack : Apart (stackBelow st slotWeightsStack) slotWeightsStack wp.addr wp.size :=
    (hb.apart_callee h.1 hstack (Areas.stack_rs ha wpMem).symm).symm
  have srStack : Apart (stackBelow st slotWeightsStack) slotWeightsStack sr.addr sr.size :=
    (rows_slice_stack h hb eqOk (Areas.apart_stack ha mem_eq) hso hsn hstack).symm
  have rsp : Apart row.addr row.size sp.addr sp.size := by
    rw [hdst]
    have hp := sub_apart_rows (r := rowsR m0) (w := cp) (o := rowDstOff b) (n := row.size)
      (o' := o) (n' := sp.size) (Areas.apart_rs ha mem_rows cpMem) rowsOk cpOk hro hlo hrn hpn
    simpa only [ewsRegion, sp] using hp
  have rwp : Apart row.addr row.size wp.addr wp.size := by
    rw [hdst]
    have hp := sub_apart_rows (Areas.apart_rs ha mem_rows wpMem) rowsOk wpOk hro
      (o' := 0) (n' := wp.size) (Nat.zero_add _).le hrn (by decide : 0 < weightsBytes)
    simpa only [ewsRegion, off, NativeRustcVm.addr_add_zero] using hp
  have rsr : Apart row.addr row.size sr.addr sr.size := by
    rw [hdst]
    have hp := sub_apart_rows (r := rowsR m0) (w := eqR m0) (o := rowDstOff b)
      (n := row.size) (o' := so) (n' := sr.size) (eq_rows_apart h).symm rowsOk eqOk hro hso hrn hsn
    simpa only [ewsRegion, sr] using hp
  have hAreas : Areas st slotWeightsStack [row] [sp, wp, sr] := by
    refine ⟨?_, ?_, ?_⟩
    · intro r hr'
      have hrOk : r.Ok m0.dmem := by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl | rfl
        · have hs := rows_sub_ok rowsOk hro
          exact ⟨hdst.symm ▸ hs.1, hdst.symm ▸ hs.2⟩
        · exact rows_sub_ok cpOk hlo
        · exact wpOk
        · have hs := rows_sub_ok (r := eqR m0) (o := so) (n := sr.size) eqOk hso
          simpa only [ewsRegion, sr] using hs
      exact ⟨Mapped.kept' hrOk.1 hb.kept, hrOk.2⟩
    · refine NativeRustcVm.disjoint_cons_iff.mpr ⟨fun _ hmem ↦ (List.mem_singleton.mp hmem) ▸ rStack, ?_⟩
      exact NativeRustcVm.disjoint_cons_iff.mpr ⟨(fun _ hmem ↦ nomatch hmem), NativeRustcVm.disjoint_nil⟩
    · intro u hu r hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hr'
      rcases hu with rfl | rfl <;> rcases hr' with rfl | rfl | rfl
      · exact spStack
      · exact wpStack
      · exact srStack
      · exact rsp
      · exact rwp
      · exact rsr
  have hcases : rowSlotCount b = 25 ∨ rowSlotCount b = 50 := by cases b <;> native_decide
  unfold SlotWeightsPre
  rw [hr.addr, hr.len, hr.weights, hr.slots, hr.count, hr.dst]
  exact ⟨hb.stackOk h.1 (by native_decide) hstack, segSz, rfl, hw.1, slotSz, slotSz.symm ▸ hcases,
    hsegAt, hwpAt, rows_extract he (rowSlotStart b) 50, slotSz.symm ▸ hAreas⟩

omit [Labels] in
/-- The two row destinations are within the opening's scratch row region. -/
theorem row_dst_in (b : Bool) {q : BitVec 64}
    (hq : InRange (rowDst b m0) 1536 q) : (rowsR m0).Holds q := by
  cases b
  · exact Nat.lt_of_lt_of_le hq (by decide : 1536 ≤ 3072)
  · have e : inRowA m0 + 1536#64 = comRowA m0 := NativeRustcVm.addr_add_add ..
    exact inRange_mono (e.symm ▸ hq) (show 1536 + 1536 ≤ 3072 by native_decide)

omit [Labels] in
/-- The `slot_weights` implementation computes the appropriate slice of the abstract slot row. -/
theorem slot_row_model (b : Bool) {sl : Array EW} (h : sl.size = 64) (n : Nat) (c : KeccakClaimW) :
    NativeRustcVm.KeccakGkr.slotRow (rowSegment c n) c.weights (rowSlots b sl) =
      keccakSlotRow n c (if b then 1 else 0) (if b then keccakSegments - 1 else keccakSegments) sl := by
  cases b <;> symm <;> apply NativeRustcVm.KeccakGkr.keccakSlotRow_eq <;> rw [h] <;> native_decide

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
