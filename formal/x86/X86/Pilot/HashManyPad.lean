module

public import X86.Pilot.HashManyModel

/-!
# Pilot: `hash_many_from_state_uninit`, the final block's lanes

`tailAt` lane by lane: the tail's whole words below `w` (`tail_lt`), the partial word with the padding byte at `w`
(`tail_w`, with `END_BIT` when `w = 16`), zeros above (`tail_gt`), `END_BIT` at lane 16 (`tail_16`); the last
permutation's input as `xorBlock` with it (`at_fin`).
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak
open X86.Pilot.HashFromState (xorBlock)

@[expose] public section

/-- A word from its eight bytes, little-endian. -/
def ofW (f : Nat → UInt8) : BitVec 64 := BitVec.ofNat 64 (Nat.ofBytes ((List.range 8).map f))

theorem ofW_congr {f g : Nat → UInt8} (h : ∀ t < 8, f t = g t) : ofW f = ofW g := by
  unfold ofW
  rw [List.map_congr_left fun t ht => h t (List.mem_range.mp ht)]

theorem tb_ofBytes : ∀ (l : List UInt8) (p : Nat),
    (Nat.ofBytes l).testBit p = ((l.getD (p / 8) 0).toNat.testBit (p % 8))
  | [], p => by simp [Nat.ofBytes]
  | b :: l, p => by
    have e : Nat.ofBytes (b :: l) = 2 ^ 8 * Nat.ofBytes l + b.toNat := by
      simp only [Nat.ofBytes, List.foldr_cons]; omega
    rw [e, Nat.testBit_two_pow_mul_add _ (UInt8.toNat_lt b)]
    by_cases hp : p < 8
    · simp [hp, Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp]
    · simp only [hp, ↓reduceIte]
      rw [tb_ofBytes l (p - 8)]
      have h1 : p / 8 = (p - 8) / 8 + 1 := by omega
      have h2 : p % 8 = (p - 8) % 8 := by omega
      rw [h1, h2]
      simp

theorem ofW_bit (f : Nat → UInt8) {p : Nat} (hp : p < 64) :
    (ofW f).getLsbD p = (f (p / 8)).toNat.testBit (p % 8) := by
  rw [ofW, BitVec.getLsbD_ofNat, tb_ofBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega)]
  simp [hp]

theorem ofW_xor (f g : Nat → UInt8) : ofW f ^^^ ofW g = ofW fun t => f t ^^^ g t :=
  BitVec.eq_of_getLsbD_eq fun p hp => by
    rw [BitVec.getLsbD_xor, ofW_bit f hp, ofW_bit g hp, ofW_bit _ hp, UInt8.toNat_xor, Nat.testBit_xor]

theorem ofW_zero : ofW (fun _ => 0) = 0 := by decide

theorem ofW_pad : ∀ p < 8, ofW (fun t => if t = p then 1 else 0) = BitVec.ofNat 64 (2 ^ (8 * p)) := by decide

theorem ofW_end : ofW (fun t => if t = 7 then 128 else 0) = endV := by decide

theorem tail_ofW (d : DataMem) (a : BitVec 64) (len j : Nat) :
    tailAt d a len j = ofW fun t => padAt d a len (8 * j + t) := rfl

theorem pw_ofW (m : MachineData) (i : Nat) :
    pw m i = ofW fun t => if t < ptOf m then msgAt m.dmem (inp m i) (lenOf m) (8 * wOf m + t) else 0 := rfl

theorem word_ofW {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) :
    word d a = ofW fun t => (d.get? (a + BitVec.ofNat 64 t)).getD 0 := word_eq h

/-- Lane `j < w` of the final block: a whole word of the input. -/
theorem tail_lt {m : MachineData} {i j : Nat}
    (hm : Mapped m.dmem (inp m i + BitVec.ofNat 64 (136 * nbOf m + 8 * j)) 8) (hj : j < wOf m) :
    tailAt m.dmem (inp m i) (lenOf m) j = Bk m i (nbOf m) j := by
  rw [tail_ofW, Bk, blkAt, word_ofW hm]
  refine ofW_congr fun t ht => ?_
  have hL : 8 * j + t < lenOf m % 136 := by unfold wOf at hj; omega
  have h1 : 8 * j + t ≠ lenOf m % 136 := by omega
  have h2 : 8 * j + t ≠ 135 := by omega
  simp only [padAt, hL, h1, h2, ↓reduceIte, UInt8.xor_zero]
  rw [← add_ofNat_add, msgAt, nbOf, Nat.add_assoc]

/-- Lane `w` of the final block: the partial word, the padding byte, and `END_BIT` when it is lane 16. -/
theorem tail_w (m : MachineData) (i : Nat) :
    tailAt m.dmem (inp m i) (lenOf m) (wOf m) = pw m i ^^^ padV m ^^^ (if wOf m = 16 then endV else 0) := by
  have hpt : ptOf m < 8 := by unfold ptOf; omega
  have hL : lenOf m % 136 = 8 * wOf m + ptOf m := by unfold wOf ptOf; omega
  have hw17 : wOf m < 17 := by unfold wOf; omega
  have he : ofW (fun t => if 8 * wOf m + t = 135 then 128 else 0) = if wOf m = 16 then endV else 0 := by
    by_cases hw : wOf m = 16
    · simp only [hw, ↓reduceIte]
      decide
    · simp only [hw, ↓reduceIte]
      rw [← ofW_zero]
      exact ofW_congr fun t ht => by simp only [show 8 * wOf m + t ≠ 135 by omega, ↓reduceIte]
  rw [← he, padV, ← ofW_pad _ hpt, pw_ofW, tail_ofW, ofW_xor, ofW_xor]
  refine ofW_congr fun t ht => ?_
  simp only [padAt, hL, Nat.add_lt_add_iff_left, Nat.add_left_cancel_iff]

/-- Lane `j` between `w` and 16: zero. -/
theorem tail_gt {m : MachineData} {i j : Nat} (hj : wOf m < j) (hj16 : j < 16) :
    tailAt m.dmem (inp m i) (lenOf m) j = 0 := by
  rw [tail_ofW, ← ofW_zero]
  refine ofW_congr fun t ht => ?_
  have hL : lenOf m % 136 < 8 * wOf m + 8 := by unfold wOf; omega
  simp only [padAt, show ¬8 * j + t < lenOf m % 136 by omega, show 8 * j + t ≠ lenOf m % 136 by omega,
    show 8 * j + t ≠ 135 by omega, ↓reduceIte, UInt8.xor_zero]

/-- Lane 16 above `w`: `END_BIT`. -/
theorem tail_16 {m : MachineData} {i : Nat} (hw : wOf m < 16) :
    tailAt m.dmem (inp m i) (lenOf m) 16 = endV := by
  rw [tail_ofW, ← ofW_end]
  refine ofW_congr fun t ht => ?_
  have hL : lenOf m % 136 < 8 * wOf m + 8 := by unfold wOf; omega
  simp only [padAt, show ¬8 * 16 + t < lenOf m % 136 by omega, show 8 * 16 + t ≠ lenOf m % 136 by omega,
    ↓reduceIte, UInt8.zero_xor]
  by_cases h7 : t = 7
  · simp [h7]
  · simp only [h7, ↓reduceIte, show 8 * 16 + t ≠ 135 by omega]

/-- The last permutation's input: the final block XORed into the rate of the state after the whole blocks. -/
theorem at_fin {d m : MachineData} {i s : Nat}
    (h : ∀ j < 25, word d.dmem (X86.Pilot.KeccakF.a d + BitVec.ofNat 64 (32 * j + 8 * s)) =
      if j < 17 then (lane (Ab m i (nbOf m)) j).toBitVec ^^^ tailAt m.dmem (inp m i) (lenOf m) j
      else (lane (Ab m i (nbOf m)) j).toBitVec) :
    PermuteAvx2.At d s = xorBlock (Ab m i (nbOf m)) (tailAt m.dmem (inp m i) (lenOf m)) := by
  apply Vector.ext
  intro j hj
  simp only [PermuteAvx2.At, xorBlock, Vector.getElem_ofFn, h j hj]

/-- Input `i`'s digest state, from the state after its whole blocks. -/
theorem fin_eq (m : MachineData) (i : Nat) :
    fin m i = keccakF1600 (xorBlock (Ab m i (nbOf m)) (tailAt m.dmem (inp m i) (lenOf m))) := rfl

end

end X86.Pilot.HashMany
