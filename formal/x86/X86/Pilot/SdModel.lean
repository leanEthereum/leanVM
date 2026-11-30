module

public import X86.Pilot.HashFromState
public import X86.Pilot.HasherModel

/-!
# `hash_from_state` from the zero state is Keccak-256

`keccak256::hash(data)` is `hash_from_state(&[0; 25], data)`: with the state's lanes zero, the state
`HashFromState.final` reads the digest from is `HasherModel.keccak256L` of the data's bytes (`final_eq_keccak256L`).
-/

namespace X86.Pilot.SdModel

open X86.Sym X86.Model.Keccak X86.Pilot.HasherModel
open X86.Pilot.HashFromState (xorBlock blk absorbN tailLane padByte msgOf final dataOf lenOf stOf nbOf tlOf)
open X86.Pilot.KeccakF (lanesAt)

@[expose] public section

/-- A mapped word at `a + o` as the little-endian value of the bytes of `bytesOf d a n` from `o`. -/
theorem word_bytesOf {d : DataMem} {a : BitVec 64} {n o : Nat} (hm : Mapped d a n) (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) =
      BitVec.ofNat 64 (Nat.ofBytes ((List.range 8).map fun u => (bytesOf d a n).getD (o + u) 0)) := by
  rw [word_eq (hm.shift ho)]
  congr 2
  refine List.map_congr_left fun u hu => ?_
  have hu' := List.mem_range.mp hu
  rw [bytesOf_getD (by omega), add_ofNat_add]

theorem absorbN_eq {d : MachineData} (hz : ∀ j < 25, word d.dmem (stOf d + BitVec.ofNat 64 (8 * j)) = 0)
    (hm : Mapped d.dmem (dataOf d) (lenOf d)) :
    ∀ q, q ≤ nbOf d → absorbN d q = absorbL zeroState (bytesOf d.dmem (dataOf d) (lenOf d)) q
  | 0, _ => X86.Pilot.HasherUpdate.lanesAt_eq fun j hj => by rw [hz j hj]; simp only [absorbL]; rw [lane_zero hj]; rfl
  | q + 1, hq => by
    simp only [absorbN, absorbL]
    rw [absorbN_eq hz hm q (by omega)]
    refine congrArg keccakF1600 (xorBlock_congr fun j hj => ?_)
    have hn : 136 * (q + 1) ≤ lenOf d := by
      have := Nat.div_mul_le_self (lenOf d) 136
      unfold nbOf at hq
      omega
    unfold blk laneL
    rw [word_bytesOf hm (by omega)]

theorem tailLane_eq (d : MachineData) (j : Nat) :
    tailLane d j = padLane ((bytesOf d.dmem (dataOf d) (lenOf d)).drop (136 * nbOf d)) j := by
  unfold tailLane padLane
  congr 2
  refine List.map_congr_left fun u _ => ?_
  have hl : ((bytesOf d.dmem (dataOf d) (lenOf d)).drop (136 * nbOf d)).length = tlOf d := by
    rw [List.length_drop, bytesOf_length]
    unfold tlOf nbOf
    omega
  unfold padByte padL
  rw [hl]
  congr 2
  by_cases hi : 8 * j + u < tlOf d
  · have hlt : 136 * nbOf d + (8 * j + u) < lenOf d := by unfold tlOf nbOf at *; omega
    simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [← List.getD_eq_getElem?_getD, bytesOf_getD hlt]
    rfl
  · simp only [hi, ↓reduceIte]

/-- **`hash_from_state` from the zero state**: Keccak-256 of the data's bytes. -/
theorem final_eq_keccak256L {d : MachineData}
    (hz : ∀ j < 25, word d.dmem (stOf d + BitVec.ofNat 64 (8 * j)) = 0)
    (hm : Mapped d.dmem (dataOf d) (lenOf d)) :
    final d = keccak256L (bytesOf d.dmem (dataOf d) (lenOf d)) := by
  unfold final keccak256L finM updM
  simp only [List.nil_append, bytesOf_length]
  rw [absorbN_eq hz hm _ (Nat.le_refl _)]
  exact congrArg keccakF1600 (xorBlock_congr fun j _ => tailLane_eq d j)

end

end X86.Pilot.SdModel
