module

public import X86.Model.Primitives.MultilinearBlocks
public import X86.Pilot.EqSumsModel

/-!
# `eq_sums`' x86 contract states the model

`EqSums.Post` gives column `t`'s sum as `EqSums.sumV m t`, the blocks' XOR over the inputs read at the entry
(`EqSums.insE`). Those inputs agree with `insOf` of the argument values read from memory (`pointOf`, `colsOf`), so
`sumV m t` is `Multilinear.eqSums (pointOf m) (colsOf m)`'s entry `t` (`sumV_eq`). A contract of the stabilized
binary's `eq_sums` (its blocks through `fold_reduce` and `map_collect`) states the model the same way.
-/

namespace X86.Model.Primitives.Multilinear

open X86 X86.Model X86.Pilot.EqSums
open X86.Pilot.NC39Model (xv)

@[expose] public section

/-- The point's coordinates at the entry. -/
def pointOf (m : MachineData) : List V :=
  (List.range (nOf m)).map fun k => word128 m.dmem (pP m + BitVec.ofNat 64 (16 * k))

/-- The columns' words at the entry. -/
def colsOf (m : MachineData) : List (List (BitVec 64)) :=
  (List.range (cN m)).map fun t => (List.range (colL m t)).map (colW m t)

theorem pointOf_length (m : MachineData) : (pointOf m).length = nOf m := by
  rw [pointOf, List.length_map, List.length_range]

theorem rOf_pointOf (m : MachineData) {k : Nat} (hk : k < nOf m) : rOf (pointOf m) k = rV m k := by
  unfold rOf pointOf rV word128
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some,
    BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]

theorem colsOf_getD (m : MachineData) {t : Nat} (ht : t < cN m) :
    (colsOf m).getD t [] = (List.range (colL m t)).map (colW m t) := by
  rw [colsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, Option.map_some,
    Option.getD_some]

/-- **The entry's inputs are `insOf` of the arguments' values.** -/
theorem agree (m : MachineData) : Agree (insE m) (insOf (pointOf m) (colsOf m)) := by
  have hl := pointOf_length m
  have hc : (colsOf m).length = cN m := by rw [colsOf, List.length_map, List.length_range]
  have hnz : ∀ t, t < (insE m).nz → t < cN m := fun t ht => by
    unfold Ins.nz at ht
    exact Nat.lt_of_lt_of_le ht (Nat.min_le_left _ _)
  have hlb : lb (nOf m) ≤ nOf m := Nat.min_le_left _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · show BitVec.ofNat 64 (X86.Pilot.EqSums.nT m) = BitVec.ofNat 64 (ntN (pointOf m).length)
    rw [hl]
    rfl
  · show BitVec.ofNat 64 (X86.Pilot.EqSums.bk m) = BitVec.ofNat 64 (bkN (pointOf m).length)
    rw [hl]
    rfl
  · show BitVec.ofNat 64 (X86.Pilot.EqSums.rows m) = BitVec.ofNat 64 (rowsN (pointOf m).length)
    rw [hl]
    rfl
  · show BitVec.ofNat 64 (2 ^ X86.Pilot.EqSums.nh m) = BitVec.ofNat 64 (2 ^ nh (pointOf m).length)
    rw [hl]
    rfl
  · show X86.Pilot.EqSums.lb m = lb (pointOf m).length
    rw [hl]
    rfl
  · exact hc.symm
  · exact hc.symm
  · show 2 ^ X86.Pilot.EqSums.lb m = 2 ^ lb (pointOf m).length
    rw [hl]
    rfl
  · intro t ht
    show colL m t = ((colsOf m).getD t []).length
    rw [colsOf_getD m (hnz t ht), List.length_map, List.length_range]
  · intro t j ht hj
    show colW m t j = ((colsOf m).getD t []).getD j 0
    rw [colsOf_getD m (hnz t ht), List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show j < colL m t from hj), Option.map_some, Option.getD_some]
  · intro j e _ _
    have hL : X86.Pilot.EqTab.eqTab (rV m) (X86.Pilot.EqSums.lb m) j = loT (pointOf m) j := by
      unfold loT
      rw [hl]
      exact X86.Pilot.EqTab.eqTab_congr _ (fun i hi => (rOf_pointOf m (Nat.lt_of_lt_of_le hi hlb)).symm) j
    show (if e = 0 then _ else _) = (if e = 0 then _ else _)
    unfold X86.Pilot.EqSums.loT
    rw [hL]
  · intro h _
    show X86.Pilot.EqTableSerial.toV (X86.Pilot.EqSums.hiT m h) = X86.Pilot.EqTableSerial.toV (hiT (pointOf m) h)
    unfold X86.Pilot.EqSums.hiT hiT
    rw [hl]
    refine congrArg _ (X86.Pilot.EqTab.eqTab_congr _ (fun i hi => (rOf_pointOf m ?_).symm) h)
    have e1 : X86.Pilot.EqSums.nh m = nOf m - min (nOf m) 10 := rfl
    have e2 : X86.Pilot.EqSums.lb m = min (nOf m) 10 := rfl
    rw [e1] at hi
    rw [e2]
    omega

/-- **`eq_sums`' contract states the model**: column `t`'s sum is the model's entry `t` of the arguments' values. -/
theorem sumV_eq (m : MachineData) (hn : nOf m ≤ 58) {t : Nat} (ht : t < cN m) :
    sumV m t = (eqSums (pointOf m) (colsOf m)).getD t 0 := by
  have hl := pointOf_length m
  have hb : X86.Pilot.EqSums.bk m = bkN (pointOf m).length := by rw [hl]; rfl
  unfold sumV
  rw [xv_congr fun b _ => (agree m).slotV_eq b t, hb]
  exact blocks_eqSums (by rw [hl]; exact hn) (by rw [colsOf, List.length_map, List.length_range]; exact ht)

end

end X86.Model.Primitives.Multilinear
