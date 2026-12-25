/-
  LeanVM.Protocol.KeccakPad

  The padded message of a sponge of rate `136` whose message is followed by any domain suffix:
  Keccak-256's at `0x01`, SHAKE256's at `0x1F`.
-/

module

public import Spec.Keccak
import LeanVM.ToMathlib.List
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Basic

/-!
# The padding with a suffix

A sponge of rate `136` pads its message with the byte `suffix`, zeros, and `0x80` XORed into the
last byte of the block (`padBlockWith`, `padBytesWith`). Keccak-256's `padBlock` is `padBlockWith`
at `padFirst`, by definition.

The padded message, a byte at a time (`getD_padBytesWith`), its length (`length_padBytesWith`),
after a prefix of whole blocks (`padBytesWith_append`), and written out where two bytes are left in
the last block (`padBlockWith_of_lt`).
-/

@[expose] public section

namespace LeanVM.Protocol.KeccakHash

/-- The last block of a sponge whose message is followed by the byte `suffix`: the remaining `0`
to `135` bytes, `suffix` after them, zeros, and `padLast` XORed into the last byte. Keccak-256's
`padBlock` is at `padFirst`, SHAKE256's at `0x1F`. -/
def padBlockWith (suffix : UInt8) (remainingBytes : List UInt8) : List UInt8 :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ suffix)).modify (rate - 1) (· ^^^ padLast)

/-- The padded message a sponge with the suffix absorbs: its whole blocks, then the padded last
block. -/
def padBytesWith (suffix : UInt8) (data : List UInt8) : List UInt8 :=
  data.take (rate * (data.length / rate)) ++
    padBlockWith suffix (data.drop (rate * (data.length / rate)))

/-- Byte `i` of the padded last block: the remaining bytes', the suffix after them, `0x80` at the
end. -/
theorem getD_padBlockWith (suffix : UInt8) (rest : List UInt8) (hr : rest.length < rate) {i : ℕ}
    (hi : i < rate) :
    (padBlockWith suffix rest).getD i 0 =
      rest.getD i 0 ^^^ (if i = rest.length then suffix else 0) ^^^
        (if i = rate - 1 then padLast else 0) := by
  have hbase : (rest ++ List.replicate (rate - rest.length) 0)[i]? = some (rest.getD i 0) := by
    by_cases h : i < rest.length
    · rw [List.getElem?_append_left h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      rfl
    · rw [List.getElem?_append_right (by omega), List.getElem?_replicate,
        ite_eq_left (by omega), List.getD_eq_default _ _ (by omega)]
  simp only [padBlockWith, List.getD_eq_getElem?_getD (l := List.modify _ _ _),
    List.getElem?_modify, hbase, Option.map_eq_map, Option.map_some, Option.getD_some]
  have e1 : i = rest.length ↔ rest.length = i := eq_comm
  have e2 : i = rate - 1 ↔ rate - 1 = i := eq_comm
  simp only [e1, e2]
  by_cases h1 : rest.length = i <;> by_cases h2 : rate - 1 = i <;> simp [h1, h2]

theorem length_padBlockWith (suffix : UInt8) (rest : List UInt8) (hr : rest.length ≤ rate) :
    (padBlockWith suffix rest).length = rate := by
  rw [padBlockWith, List.length_modify, List.length_modify, List.length_append,
    List.length_replicate]
  omega

/-- **The padded last block written out**, where at least two bytes are left: the remaining bytes,
the suffix, zeros, `0x80`. -/
theorem padBlockWith_of_lt (suffix : UInt8) (rest : List UInt8) (hr : rest.length + 2 ≤ rate) :
    padBlockWith suffix rest =
      rest ++ suffix :: (List.replicate (rate - 2 - rest.length) 0 ++ [padLast]) := by
  apply List.ext_getD 0
  · rw [length_padBlockWith _ _ (by omega)]
    simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]
    omega
  · intro j hj
    rw [length_padBlockWith _ _ (by omega)] at hj
    rw [getD_padBlockWith _ _ (by omega) hj]
    by_cases h1 : j < rest.length
    · rw [List.getD_append _ _ _ _ h1, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_default rest _ (by omega)]
      by_cases h2 : j = rest.length
      · subst h2
        rw [ite_eq_left rfl, ite_eq_right (by omega), Nat.sub_self]
        simp
      · obtain ⟨k, hk⟩ : ∃ k, j - rest.length = k + 1 := ⟨j - rest.length - 1, by omega⟩
        have hlen : (List.replicate (rate - 2 - rest.length) (0 : UInt8)).length =
            rate - 2 - rest.length := List.length_replicate
        rw [ite_eq_right h2, hk, List.getD_cons_succ]
        by_cases h3 : j = rate - 1
        · rw [ite_eq_left h3, List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen,
            show k - (rate - 2 - rest.length) = 0 by omega, List.getD_cons_zero]
          simp
        · rw [ite_eq_right h3, List.getD_append _ _ _ _ (by rw [hlen]; omega),
            List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left (by omega)]
          simp

/-- Byte `j` of the padded message: the message's, the suffix at its length, `0x80` at the end. -/
theorem getD_padBytesWith (suffix : UInt8) (data : List UInt8) {j : ℕ}
    (hj : j < rate * (data.length / rate + 1)) :
    (padBytesWith suffix data).getD j 0 =
      data.getD j 0 ^^^ (if j = data.length then suffix else 0) ^^^
        (if j = rate * (data.length / rate + 1) - 1 then padLast else 0) := by
  have hq := Nat.mul_div_le data.length rate
  have hq' : data.length < rate * (data.length / rate + 1) := by
    have := Nat.lt_div_mul_add (a := data.length) (b := rate) (by simp [rate])
    simp only [rate] at this ⊢; omega
  have htake : (data.take (rate * (data.length / rate))).length = rate * (data.length / rate) := by
    rw [List.length_take, Nat.min_eq_left hq]
  rw [padBytesWith]
  by_cases hjq : j < rate * (data.length / rate)
  · rw [List.getD_append _ _ _ _ (by rw [htake]; exact hjq), List.getD_eq_getElem?_getD,
      List.getElem?_take, ite_eq_left hjq, ← List.getD_eq_getElem?_getD,
      ite_eq_right (show ¬ j = data.length by omega),
      ite_eq_right (show ¬ j = rate * (data.length / rate + 1) - 1 by
        simp only [rate] at *; omega)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by rw [htake]; omega), htake,
      getD_padBlockWith _ _ (by simp only [List.length_drop, rate] at *; omega)
        (by simp only [rate] at *; omega)]
    rw [List.getD_drop, List.length_drop,
      show rate * (data.length / rate) + (j - rate * (data.length / rate)) = j by omega]
    have c1 : j - rate * (data.length / rate) = data.length - rate * (data.length / rate) ↔
        j = data.length := by omega
    have c2 : j - rate * (data.length / rate) = rate - 1 ↔
        j = rate * (data.length / rate + 1) - 1 := by simp only [rate] at *; omega
    simp only [c1, c2]

theorem length_padBytesWith (suffix : UInt8) (data : List UInt8) :
    (padBytesWith suffix data).length = rate * (data.length / rate + 1) := by
  have hq := Nat.mul_div_le data.length rate
  have hr : data.length - rate * (data.length / rate) < rate := by
    have := Nat.lt_div_mul_add (a := data.length) (b := rate) (by simp [rate])
    simp only [rate] at *; omega
  rw [padBytesWith, List.length_append, List.length_take,
    length_padBlockWith _ _ (by rw [List.length_drop]; omega)]
  simp only [rate] at *; omega

/-- A prefix of whole blocks passes through the padding. -/
theorem padBytesWith_append (suffix : UInt8) (pre data : List UInt8) (n : ℕ)
    (h : pre.length = rate * n) :
    padBytesWith suffix (pre ++ data) = pre ++ padBytesWith suffix data := by
  have hl : (pre ++ data).length / rate = n + data.length / rate := by
    rw [List.length_append, h, Nat.mul_comm, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by simp [rate]), Nat.add_comm]
  rw [padBytesWith, padBytesWith, hl, Nat.mul_add, ← h, List.take_length_add_append,
    List.drop_length_add_append, List.append_assoc]

/-- A message shorter than a block is its one padded block. -/
theorem padBytesWith_of_lt (suffix : UInt8) (data : List UInt8) (h : data.length < rate) :
    padBytesWith suffix data = padBlockWith suffix data := by
  rw [padBytesWith, Nat.div_eq_of_lt h, Nat.mul_zero, List.take_zero, List.drop_zero,
    List.nil_append]

end LeanVM.Protocol.KeccakHash

end
