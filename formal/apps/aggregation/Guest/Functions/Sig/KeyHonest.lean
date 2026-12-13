/-
  Guest.Functions.Sig.KeyHonest

  The grid an honest prover hints for a key: its cells hold the key's values and padding.
-/

module

public import Guest.Functions.Sig.KeyGrid
public import Guest.Statement.LeanVmGuestAdvice
import Guest.Value.Tower
import Iop.ToMathlib.List
import Mathlib.Data.List.GetD
import Isa.Semantics.KeccakBytes
import Mathlib.Tactic.IntervalCases

/-!
# The honest grid

`Prover.keyGrid values` hints grid cell `k ≥ 1` as the padded input's cell `k + 2`, and its edges,
a lane each. `honestGrid values k` is that cell for every `k` (`honestGrid_hint`, `honestGrid_zero`,
`honestGrid_edge`), and its values are `values` (`gridValue_honest`, `gridValues_honest`).
-/

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Guest.Value.Keccak LeanVM.Guest
open Common.KeccakHash Common.Parameters

@[expose] public section

/-- A key's hash input `P ‖ ADRSc ‖ values`, its 40-byte prefix zero, padded as Keccak-256 pads
it (`padFirst` after it, `padLast` in its last block's last byte). -/
def paddedKeyInput (values : List UInt8) : List UInt8 :=
  let input := List.replicate 40 0 ++ values
  let length := (input.length / rate + 1) * rate
  ((input ++ List.replicate (length - input.length) 0).modify input.length (· ^^^ padFirst)).modify
    (length - 1) (· ^^^ padLast)

/-- The padded input `0^40 ‖ values` is Keccak-256's padding of it. -/
theorem paddedKeyInput_eq (values : List UInt8) :
    paddedKeyInput values = padBytes (List.replicate 40 0 ++ values) := by
  set d := List.replicate 40 0 ++ values with hd
  have hlen : (paddedKeyInput values).length = rate * (d.length / rate + 1) := by
    simp only [paddedKeyInput, List.length_modify, List.length_append, List.length_replicate, ← hd]
    have := Nat.lt_div_mul_add (a := d.length) (b := rate) (by simp [rate])
    simp only [rate] at *
    rw [Nat.mul_comm]
    omega
  refine ext_getD (by rw [hlen, length_padBytes]) fun j hj ↦ ?_
  rw [hlen] at hj
  rw [getD_padBytes _ hj]
  simp only [paddedKeyInput, ← hd, List.getD_eq_getElem?_getD (l := List.modify _ _ _),
    List.getElem?_modify]
  have hbase : (d ++ List.replicate ((d.length / rate + 1) * rate - d.length) 0)[j]? = some (d.getD j 0) := by
    by_cases h : j < d.length
    · rw [List.getElem?_append_left h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      rfl
    · rw [List.getElem?_append_right (by omega), List.getElem?_replicate,
        ite_eq_left (by rw [Nat.mul_comm] at hj; omega), getD_of_length_le (by omega)]
  rw [hbase]
  simp only [Option.map_eq_map, Option.map_some, Option.getD_some]
  simp only [rate] at *
  have e1 : (d.length = j) = (j = d.length) := propext eq_comm
  have e2 : ((d.length / 136 + 1) * 136 - 1 = j) = (j = 136 * (d.length / 136 + 1) - 1) :=
    propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  simp only [e1, e2]
  clear hbase e1 e2 hlen
  by_cases h1 : j = d.length <;> by_cases h2 : j = 136 * (d.length / 136 + 1) - 1 <;>
    simp_all [padFirst, padLast, List.getD_eq_getElem?_getD]

/-- **The honest grid**: grid cell `k` is lanes `2 k + 4` and `2 k + 5` of the padded input
`0^40 ‖ values`. -/
def honestGrid (values : List UInt8) (k : ℕ) : E :=
  E.ofLimbs (K.ofLane (littleEndianLane (paddedKeyInput values) (2 * k + 4)))
    (K.ofLane (littleEndianLane (paddedKeyInput values) (2 * k + 5)))

/-- Byte `r` of the honest grid's cell `k`: byte `32 + 16 k + r` of the padded input. -/
theorem honestGrid_byte (values : List UInt8) (k : ℕ) {r : ℕ} (hr : r < 16) :
    (E.toBytes (honestGrid values k)).getD r 0 = (paddedKeyInput values).getD (32 + 16 * k + r) 0 := by
  have hw : ∀ (B : List UInt8) (a i : ℕ), i < 8 → (wordBytes (littleEndianLane B a)).getD i 0 = B.getD (8 * a + i) 0 :=
    fun B a i hi ↦ by rw [getD_wordBytes _ hi, ← byteOf_lane B a hi]; rfl
  simp only [E.toBytes, honestGrid, LeanVM.Guest.Value.ofLimbs_limb0, LeanVM.Guest.Value.ofLimbs_limb1,
    K.toBytes, lane_ofLane]
  by_cases h8 : r < 8
  · rw [getD_append_left' (by simpa using h8), hw _ _ _ h8]
    congr 1; omega
  · rw [getD_append_right' (by simp; omega), length_wordBytes, hw _ _ _ (by omega)]
    congr 1; omega

/-- **The honest grid's values**: value `i` is the values' bytes `18 i` to `18 i + 17`. -/
theorem gridValue_honest {values : List UInt8} {n i : ℕ} (hn : values.length = 18 * n) (hi : i < n) :
    gridValue (honestGrid values) i = (values.drop (18 * i)).take 18 := by
  set m := (8 + 18 * i) / 16
  have hc : 2 * ((4 + i) % 8) + 16 * m = 8 + 18 * i := by omega
  refine ext_getD (by simp [gridValue, placedBytes, E.toBytes, K.toBytes, hn]; omega) fun j hj ↦ ?_
  have hj18 : j < 18 := by simp [gridValue, placedBytes, E.toBytes, K.toBytes] at hj; omega
  have hpk : (paddedKeyInput values).getD (40 + 18 * i + j) 0 = values.getD (18 * i + j) 0 := by
    rw [paddedKeyInput_eq, getD_padBytes _ (by simp [rate, hn]; omega)]
    simp only [List.length_append, List.length_replicate, hn]
    rw [ite_eq_right (by omega), ite_eq_right (by simp only [rate]; omega),
      getD_append_right' (by simp only [List.length_replicate]; omega), List.length_replicate,
      show 40 + 18 * i + j - 40 = 18 * i + j by omega]
    simp
  have hR : ((values.drop (18 * i)).take 18).getD j 0 = values.getD (18 * i + j) 0 := by
    simp [List.getD_eq_getElem?_getD, hj18, List.getElem?_drop]
  have hL : (gridValue (honestGrid values) i).getD j 0 =
      (E.toBytes (honestGrid values m) ++ E.toBytes (honestGrid values (m + 1))).getD
        (2 * ((4 + i) % 8) + j) 0 := by
    simp [gridValue, placedBytes, List.getD_eq_getElem?_getD, hj18, List.getElem?_drop, m]
  rw [hL, hR, ← hpk]
  by_cases h16 : 2 * ((4 + i) % 8) + j < 16
  · rw [getD_append_left' (by simp [E.toBytes, K.toBytes]; omega), honestGrid_byte _ _ h16]
    congr 1; omega
  · rw [getD_append_right' (by simp [E.toBytes, K.toBytes]; omega),
      show (E.toBytes (honestGrid values m)).length = 16 by simp [E.toBytes, K.toBytes],
      honestGrid_byte _ _ (by omega)]
    congr 1; omega

/-- **The honest grid's values are the values.** -/
theorem gridValues_honest {values : List UInt8} {n : ℕ} (hn : values.length = 18 * n) :
    (List.range n).flatMap (gridValue (honestGrid values)) = values := by
  conv_rhs => rw [← List.take_of_length_le (show values.length ≤ 18 * n by omega), take_eq_flatMap_values]
  exact List.flatMap_congr fun i hi ↦ gridValue_honest hn (List.mem_range.mp hi)

/-- Byte `j` of the padded input. -/
theorem paddedKeyInput_getD (values : List UInt8) {j : ℕ}
    (hj : j < rate * ((40 + values.length) / rate + 1)) :
    (paddedKeyInput values).getD j 0 = (List.replicate 40 0 ++ values).getD j 0 ^^^
      (if j = 40 + values.length then 1 else 0) ^^^
      (if j = rate * ((40 + values.length) / rate + 1) - 1 then 0x80 else 0) := by
  rw [paddedKeyInput_eq, getD_padBytes _ (by simp only [List.length_append, List.length_replicate]; exact hj)]
  simp only [List.length_append, List.length_replicate]

/-- A lane of bytes, from its bytes. -/
theorem leLane_of_bytes (B : List UInt8) (l : ℕ) (w : UInt64)
    (h : ∀ r < 8, B.getD (8 * l + r) 0 = byteOf w r) : littleEndianLane B l = w :=
  eq_of_bytes fun r hr ↦ by rw [byteOf_lane B l hr, h r hr]

/-- A lane of the padded input past the prefix inside the values: the values' lane. -/
theorem lane_paddedKeyInput (values : List UInt8) {l : ℕ} (hl : 8 * l + 8 ≤ values.length) :
    littleEndianLane (paddedKeyInput values) (l + 5) = littleEndianLane values l := by
  refine leLane_of_bytes _ _ _ fun r hr ↦ ?_
  rw [byteOf_lane values l hr, paddedKeyInput_eq, getD_padBytes _ (by simp [rate]; omega)]
  simp only [List.length_append, List.length_replicate]
  rw [ite_eq_right (by omega), ite_eq_right (by simp only [rate]; omega),
    getD_append_right' (by simp only [List.length_replicate]; omega), List.length_replicate,
    show 8 * (l + 5) + r - 40 = 8 * l + r by omega]
  simp

/-- **The grid cells the hint holds**: cell `k` from `1` to the last whole cell of values. -/
theorem honestGrid_hint (values : List UInt8) {k : ℕ} (hk : 1 ≤ k)
    (hk' : k + 1 ≤ (8 + values.length) / 16) :
    (Prover.keyGrid values).1.getD (k - 1) 0 = honestGrid values k := by
  simp only [Prover.keyGrid]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range, honestGrid]
  rw [show 2 * k + 4 = 2 * (k - 1) + 1 + 5 by omega, show 2 * k + 5 = 2 * (k - 1) + 2 + 5 by omega,
    lane_paddedKeyInput values (l := 2 * (k - 1) + 1) (by omega),
    lane_paddedKeyInput values (l := 2 * (k - 1) + 2) (by omega)]

/-- **The grid's first cell**: the address word zero, then the first edge. -/
theorem honestGrid_zero {values : List UInt8} (hv : 8 ≤ values.length) :
    honestGrid values 0 = E.ofLimbs 0 (((Prover.keyGrid values).2.getD 0 0).limb 0) := by
  have h5 : littleEndianLane (paddedKeyInput values) 5 = littleEndianLane values 0 :=
    lane_paddedKeyInput values (l := 0) (by omega)
  have h4 : littleEndianLane (paddedKeyInput values) 4 = 0 := by
    refine leLane_of_bytes _ _ _ fun r hr ↦ ?_
    rw [paddedKeyInput_getD _ (by simp only [rate]; omega), ite_eq_right (by omega),
      ite_eq_right (by simp only [rate]; omega), getD_append_left' (by simp; omega),
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate, byteOf_zero]
    decide
  simp only [honestGrid, Prover.keyGrid, h4, h5, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
  rfl

/-- **The edge cell where the values end halfway**: the second edge, then the padding's `0x01`. -/
theorem honestGrid_edge {values : List UInt8} {k : ℕ} (hk : 16 * k = values.length)
    (hroom : 40 + values.length + 8 < rate * ((40 + values.length) / rate + 1)) (hk0 : 0 < k) :
    honestGrid values k = E.ofLimbs (((Prover.keyGrid values).2.getD 1 0).limb 0) (K.ofBits 1) := by
  have h4 : littleEndianLane (paddedKeyInput values) (2 * k + 4) = littleEndianLane values (2 * k - 1) := by
    rw [show 2 * k + 4 = 2 * k - 1 + 5 by omega]
    exact lane_paddedKeyInput values (by omega)
  have h5 : littleEndianLane (paddedKeyInput values) (2 * k + 5) = 1 := by
    refine leLane_of_bytes _ _ _ fun r hr ↦ ?_
    rw [paddedKeyInput_getD _ (by simp only [rate] at *; omega), getD_of_length_le (by simp; omega)]
    simp only [show ¬ 8 * (2 * k + 5) + r = rate * ((40 + values.length) / rate + 1) - 1 by
      simp only [rate] at *; omega, ↓reduceIte]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [show 8 * (2 * k + 5) + 0 = 40 + values.length by omega, ↓reduceIte]
      decide
    · simp only [show ¬ 8 * (2 * k + 5) + r = 40 + values.length by omega, ↓reduceIte]
      interval_cases r <;> first | decide | exact absurd rfl hr0
  have hs : (8 + values.length) % 16 = 8 := by omega
  have hq : (8 + values.length) / 16 = k := by omega
  simp only [honestGrid, Prover.keyGrid, hs, hq, ↓reduceIte, h4, h5, List.getD_cons_succ, List.getD_cons_zero]
  rfl

/-- **The closing cell**: the grid cell holding the padded input's last eight bytes as its high
limb, `(0, 2^63)`, when the values end before it. -/
theorem honestGrid_close {values : List UInt8} {k : ℕ}
    (hk : 16 * k + 48 = rate * ((40 + values.length) / rate + 1)) (hv : 40 + values.length < 16 * k + 32) :
    honestGrid values k = word 0 (2 ^ 63) := by
  have h4 : littleEndianLane (paddedKeyInput values) (2 * k + 4) = 0 := by
    refine leLane_of_bytes _ _ _ fun r hr ↦ ?_
    rw [paddedKeyInput_getD _ (by simp only [rate] at *; omega), getD_of_length_le (by simp; omega)]
    simp only [show ¬ 8 * (2 * k + 4) + r = 40 + values.length by omega,
      show ¬ 8 * (2 * k + 4) + r = rate * ((40 + values.length) / rate + 1) - 1 by
        simp only [rate] at *; omega, ↓reduceIte, byteOf_zero]
    decide
  have h5 : littleEndianLane (paddedKeyInput values) (2 * k + 5) = 0x8000000000000000 := by
    refine leLane_of_bytes _ _ _ fun r hr ↦ ?_
    rw [paddedKeyInput_getD _ (by simp only [rate] at *; omega), getD_of_length_le (by simp; omega)]
    simp only [show ¬ 8 * (2 * k + 5) + r = 40 + values.length by omega, ↓reduceIte]
    by_cases hr7 : r = 7
    · subst hr7
      simp only [show 8 * (2 * k + 5) + 7 = rate * ((40 + values.length) / rate + 1) - 1 by
        simp only [rate] at *; omega, ↓reduceIte]
      decide
    · simp only [show ¬ 8 * (2 * k + 5) + r = rate * ((40 + values.length) / rate + 1) - 1 by
        simp only [rate] at *; omega, ↓reduceIte]
      interval_cases r <;> first | decide | exact absurd rfl hr7
  simp only [honestGrid, h4, h5]
  rfl


end
end LeanVM.Guest.Functions.Sig
