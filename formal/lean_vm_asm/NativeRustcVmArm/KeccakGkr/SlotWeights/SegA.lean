module

public import NativeRustcVmArm.KeccakGkr.SlotWeights.Defs

/-!
# `slot_weights`: the loops' states

`.LSlotWeights_5` (`b7`) to `.LSlotWeights_4` (`b6`): for each bit `j`, row `25 first + j / 64`
(X29, below `64`), the product of segment `first`'s kernel entry, whose tables the `Scaled` (X19)
holds, and bit weight `j` (X27 - 8) by `Scaled::mul` (`b8`), stored at flat index
`1600 first + j` (`b9`); X25 counts `j`, X28 the bytes left (`SegA`; `SlotWeights.SegAStep`).
-/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model
open NativeRustcVmArm.Vm.SlotWeights NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open NativeRustcVm (Region)
open NativeRustcVm.KeccakGkr (rowsFlat rowsBytes weightsBytes WeightsAt)
open NativeRustcVm.Field (scaledBytes ScaledAt)

@[expose] public section

/-- The frame's locals the loops read: the segment kernel's first two entries at `0` and `16`. -/
structure Loc (m0 : MachineData) (c : KeccakClaimW) (st : MachineData) : Prop where
  s0 : NativeRustcVm.EWAt st.dmem (fbA m0 + BitVec.ofNat 64 0) ((segK m0.regs.X0.toNat c).getD 0 0)
  s1 : NativeRustcVm.EWAt st.dmem (fbA m0 + BitVec.ofNat 64 16) ((segK m0.regs.X0.toNat c).getD 1 0)

/-- The registers kept up to the second segment's loop. -/
structure Keep (m0 st : MachineData) : Prop where
  x19 : st.regs.X19 = m0.regs.X7
  x20 : st.regs.X20 = m0.regs.X6
  x21 : st.regs.X21 = 1
  x22 : st.regs.X22 = m0.regs.X3
  x23 : st.regs.X23 = m0.regs.X4
  x24 : st.regs.X24 = m0.regs.X5

/-- **The first segment's loop head** at bit `j`: the `Scaled` holds segment `first`'s kernel
entry's tables. -/
structure SegA [Labels] (m0 : MachineData) (c : KeccakClaimW) (j : Nat) (st : MachineData) :
    Prop where
  body : Body m0 st
  keep : Keep m0 st
  loc : Loc m0 c st
  j_lt : j < 1600
  x25 : st.regs.X25.toNat = j
  x26 : st.regs.X26.toNat = 25 * m0.regs.X4.toNat
  x27 : st.regs.X27.toBitVec = wA m0 + BitVec.ofNat 64 (8 + 16 * j)
  x28 : st.regs.X28.toNat = 25600 - 16 * j
  sc : ScaledAt st.dmem (scA m0) (Scaled.fill ((segK m0.regs.X0.toNat c).getD 0 0))
  rows : ElemsAt st.dmem (rowsA m0)
    (prog m0.regs.X0.toNat c m0.regs.X4.toNat (1600 * m0.regs.X4.toNat + j)) 4096

/-- **A segment's loop done**: the products up to flat index `b`. -/
structure SegDone [Labels] (m0 : MachineData) (c : KeccakClaimW) (b : Nat) (st : MachineData) :
    Prop where
  body : Body m0 st
  keep : Keep m0 st
  loc : Loc m0 c st
  rows : ElemsAt st.dmem (rowsA m0) (prog m0.regs.X0.toNat c m0.regs.X4.toNat b) 4096

end

public section

variable {c : KeccakClaimW} {m0 st st' : MachineData}

theorem pre_areas (hpre : SlotWeightsPre c m0) :
    Areas m0 slotWeightsStack (wsOf m0)
      [ewsRegion m0.regs.X1.toBitVec c.point.size, ⟨wA m0, weightsBytes⟩] :=
  hpre.2.2.2.2.2.2.2

theorem wsOff (hpre : SlotWeightsPre c m0) :
    WsOff m0 slotWeightsStack (wsOf m0) :=
  wsOff_of_areas (pre_areas hpre) hpre.1

theorem first_le (hpre : SlotWeightsPre c m0) : m0.regs.X4.toNat ≤ 1 := by
  have h1 : 1 ≤ m0.regs.X5.toNat := hpre.2.2.2.2.2.1
  have h2 : m0.regs.X4.toNat + m0.regs.X5.toNat ≤ 2 := hpre.2.2.2.2.2.2.1
  omega

/-- **A bit weight**, in a body. -/
theorem w_at (hpre : SlotWeightsPre c m0) (hb : Body m0 st) {j : Nat} (hj : j < 1600) :
    NativeRustcVm.EWAt st.dmem (wA m0 + BitVec.ofNat 64 (16 * j)) (c.weights.getD j 0) := by
  obtain ⟨hsz, hw⟩ := hpre.2.2.2.1
  have hj' : j < c.weights.toList.length := by
    rw [Array.length_toList, hsz]; exact hj
  have h := NativeRustcVm.EWsAt.getElem hw hj'
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem hj',
    Option.getD_some]
  exact hb.bytesAt (pre_areas hpre) hpre.1 (r := ⟨wA m0, weightsBytes⟩) (by simp)
    (by rw [NativeRustcVm.length_ewBytes]; show 16 * j + 16 ≤ 25600; omega) h

/-- The rows' region is data memory and does not wrap. -/
theorem rows_ok (hpre : SlotWeightsPre c m0) : Region.Ok m0.dmem ⟨rowsA m0, rowsBytes⟩ :=
  Areas.ok (pre_areas hpre) (Or.inl (by simp))

/-- The `Scaled`'s region is data memory and does not wrap. -/
theorem sc_ok (hpre : SlotWeightsPre c m0) : Region.Ok m0.dmem ⟨scA m0, scaledBytes⟩ :=
  Areas.ok (pre_areas hpre) (Or.inl (by simp))

/-- The rows and the `Scaled` are apart. -/
theorem rows_sc (hpre : SlotWeightsPre c m0) :
    NativeRustcVm.Apart (rowsA m0) rowsBytes (scA m0) scaledBytes :=
  Areas.apart_ws (pre_areas hpre) (i := 0) (j := 1) (by simp) (by simp) (by decide)

/-- The frame's locals kept by a change apart from them. -/
theorem Loc.keep (h : Loc m0 c st) {R : BitVec 64 → Prop} (hs : SameOutside st.dmem st'.dmem R)
    (hR : ∀ i < 32, ¬R (fbA m0 + BitVec.ofNat 64 i)) : Loc m0 c st' :=
  ⟨NativeRustcVm.BytesAt.of_sameOutside h.s0 hs fun i hi ↦ by
      rw [NativeRustcVm.length_ewBytes] at hi
      rw [NativeRustcVm.addr_add_add, Nat.zero_add]; exact hR _ (by omega),
    NativeRustcVm.BytesAt.of_sameOutside h.s1 hs fun i hi ↦ by
      rw [NativeRustcVm.length_ewBytes] at hi
      rw [NativeRustcVm.addr_add_add]; exact hR _ (by omega)⟩

/-- The locals are not in a callee's stack below the frame. -/
theorem loc_not_callee (hpre : SlotWeightsPre c m0) (hb : Body m0 st) {n : Nat}
    (hn : 160 + n ≤ slotWeightsStack) {i : Nat} (hi : i < 32) :
    ¬InRange (stackBelow st n) n (fbA m0 + BitVec.ofNat 64 i) := by
  have hN : slotWeightsStack ≤ m0.regs.SP.toBitVec.toNat := hpre.1.2.1
  unfold stackBelow
  rw [hb.sp]
  exact not_inRange_below (by omega)

/-- A local is in the function's stack. -/
theorem loc_inStack (hpre : SlotWeightsPre c m0) {i : Nat} (hi : i < 64) :
    InRange (stackBelow m0 slotWeightsStack) slotWeightsStack (fbA m0 + BitVec.ofNat 64 i) := by
  refine local_inStack hpre.1 (F := 160) (by decide) (lo := 64) (by decide) ?_
  unfold InRange
  rw [show fbA m0 + BitVec.ofNat 64 i - (m0.regs.SP.toBitVec - BitVec.ofNat 64 160) =
    BitVec.ofNat 64 i by unfold fbA; bv_omega, BitVec.toNat_ofNat]
  omega

/-- The locals are not in a written region. -/
theorem loc_not_ws (hpre : SlotWeightsPre c m0) {w : Region} (hw : w ∈ wsOf m0) {o n : Nat}
    (ho : o + n ≤ w.size) {i : Nat} (hi : i < 64) :
    ¬InRange (w.addr + BitVec.ofNat 64 o) n (fbA m0 + BitVec.ofNat 64 i) := by
  have hS := hpre.1
  have hok := Areas.ok (pre_areas hpre) (Or.inl hw)
  have hap := Areas.apart_stack (pre_areas hpre) hw
  intro hc
  exact NativeRustcVm.Apart.not_inRange hap hok.2 (noWrap_stackBelow hS) (inRange_mono hc ho)
    (loc_inStack hpre hi)

/-- The locals are not in the rows. -/
theorem loc_not_rows (hpre : SlotWeightsPre c m0) {o n : Nat} (ho : o + n ≤ rowsBytes) {i : Nat}
    (hi : i < 64) :
    ¬InRange (rowsA m0 + BitVec.ofNat 64 o) n (fbA m0 + BitVec.ofNat 64 i) :=
  loc_not_ws hpre (w := ⟨rowsA m0, rowsBytes⟩) (by simp) ho hi

/-- The locals are not in the `Scaled`. -/
theorem loc_not_sc (hpre : SlotWeightsPre c m0) {i : Nat} (hi : i < 64) :
    ¬InRange (scA m0) scaledBytes (fbA m0 + BitVec.ofNat 64 i) := by
  have := loc_not_ws hpre (w := ⟨scA m0, scaledBytes⟩) (by simp) (o := 0) (n := scaledBytes)
    (by simp) hi
  rwa [NativeRustcVm.addr_add_zero] at this

end

end NativeRustcVmArm.KeccakGkr.SlotWeights
