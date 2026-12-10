module

public import NativeVm.Model.Program
public import NativeVm.Field.Scaled
public import NativeVm.Math.Keccak.Facts
public import NativeRustcVm.Arrays.Read

/-!
# `Program::evaluate`, step by step

`Program.evaluate` after its checks (`evaluate_eq`): the blocks' loop from block `b` with the total
and the cursor `acc` (`rest`), a block at a time (`rest_succ`, `estep`: its weight, its value by
`blockValue`, their product added to the total), then the check that the cursor is at the words'
end (`rest_end`, `fin`). The point's two parts as reads of its elements (`take_ewsOf`, `drop_ewsOf`,
`extract_low`, `extract_high`); the low weights' count (`eqKernelScaled_size`); the block cursor
never past the words' end (`blockValue_le`); the loop's test of the block (`shr_eq_zero`). Shared by
the x86-64 and AArch64 proofs of `evaluate`.
-/

namespace NativeRustcVm.Program.Evaluate


open NativeVm.Model
open NativeRustcVm (ewsOf ewOf)

@[expose] public section

/-- A block's step of `evaluate`'s loop. -/
def estep (p : Program) (low hp : Array EW) (acc : EW × Nat) (block : Nat) : Option (EW × Nat) :=
  (p.blockValue acc.2 low).bind fun x ↦
    some (acc.1 + eqEval (selectorPoint block hp.size) hp * x.1, x.2)

/-- The check after the loop: the cursor at the words' end. -/
def fin (p : Program) (x : EW × Nat) : Option EW := if x.2 = p.words.size then some x.1 else none

/-- The loop from block `b`, then the check. -/
def rest (p : Program) (low hp : Array EW) (b : Nat) (acc : EW × Nat) : Option EW :=
  ((List.range' b (2 ^ hp.size - b)).foldlM (estep p low hp) acc).bind (fin p)

end

public section

theorem rest_succ (p : Program) (low hp : Array EW) {b : Nat} (hb : b < 2 ^ hp.size)
    (acc : EW × Nat) :
    rest p low hp b acc = (estep p low hp acc b).bind (rest p low hp (b + 1)) := by
  unfold rest
  rw [show 2 ^ hp.size - b = (2 ^ hp.size - (b + 1)) + 1 by omega, List.range'_succ,
    List.foldlM_cons]
  cases estep p low hp acc b <;> rfl

theorem rest_end (p : Program) (low hp : Array EW) (acc : EW × Nat) :
    rest p low hp (2 ^ hp.size) acc = fin p acc := by
  unfold rest
  rw [Nat.sub_self]
  rfl

/-- **`evaluate` after its checks**: the loop over the blocks from block `0`. -/
theorem evaluate_eq (p : Program) (point : Array EW) (h64 : point.size < 64)
    (hlen : p.len.toNat = 2 ^ point.size) :
    p.evaluate point = rest p (eqKernelScaled (point.extract 0 (min point.size blockLog)))
      (point.extract (min point.size blockLog) point.size) 0 (0, programHeader) := by
  unfold Program.evaluate rest
  simp only [h64, hlen, and_self, ↓reduceIte, Nat.sub_zero, ← List.range_eq_range']
  rfl

/-- **`evaluate` where its checks fail.** -/
theorem evaluate_none (p : Program) (point : Array EW)
    (h : ¬(point.size < 64 ∧ p.len.toNat = 2 ^ point.size)) : p.evaluate point = none := by
  unfold Program.evaluate
  simp only [h, ↓reduceIte]

end




public section

theorem take_ewsOf (d : Mem 64) (a : BitVec 64) {j n : Nat} (h : j ≤ n) :
    (ewsOf d a n).take j = ewsOf d a j := by
  unfold ewsOf
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

theorem drop_ewsOf (d : Mem 64) (a : BitVec 64) (j n : Nat) :
    (ewsOf d a n).drop j = ewsOf d (a + BitVec.ofNat 64 (16 * j)) (n - j) := by
  unfold ewsOf
  rw [← List.map_drop]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_drop, List.getElem_range]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- The point's low coordinates. -/
theorem extract_low (d : Mem 64) (a : BitVec 64) {j n : Nat} (h : j ≤ n) :
    (ewsOf d a n).toArray.extract 0 j = (ewsOf d a j).toArray := by
  rw [List.extract_toArray, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, take_ewsOf d a h]

/-- The point's high coordinates. -/
theorem extract_high (d : Mem 64) (a : BitVec 64) (j n : Nat) :
    (ewsOf d a n).toArray.extract j (ewsOf d a n).length =
      (ewsOf d (a + BitVec.ofNat 64 (16 * j)) (n - j)).toArray := by
  rw [List.extract_toArray, List.extract_eq_take_drop, List.take_of_length_le (by simp),
    drop_ewsOf]

theorem eqKernelScaled_size (p : Array EW) : (eqKernelScaled p).size = 2 ^ p.size := by
  rw [NativeVm.Model.eqKernelScaled_eq]
  exact NativeVm.Math.Keccak.eqKernel_size p

theorem positionsSum_le (p : Program) (low : Array EW) :
    ∀ left start sum s n, start ≤ p.words.size →
      p.positionsSum low left start sum = some (s, n) → n ≤ p.words.size := by
  intro left
  induction left using Nat.strongRecOn with
  | ind left ih =>
    intro start sum s n hs h
    rw [Program.positionsSum] at h
    by_cases h0 : left = 0
    · rw [dite_eq_left_of_eq_true (eq_true h0)] at h
      cases h
      exact hs
    rw [dite_eq_right_of_eq_false (eq_false h0)] at h
    cases hw : p.words[start]? with
    | none => simp [hw] at h
    | some packed =>
      have hlt : start < p.words.size := by
        rw [Array.getElem?_eq_some_iff] at hw
        exact hw.1
      simp only [hw, Option.bind_eq_bind, Option.bind_some] at h
      revert h
      generalize (List.range (min left packedPositions)).foldlM
        (fun sum k ↦ (low[((packed >>> (16 * k).toUInt64) &&& 0xffff).toNat]?).bind
          fun weight ↦ some (sum + weight)) sum = o
      intro h
      cases o with
      | none => cases h
      | some sum' =>
        exact ih _ (by simp only [packedPositions]; omega) _ _ _ _ (by omega) h

theorem valuesSum_le (p : Program) (low : Array EW) :
    ∀ count start block v n, start ≤ p.words.size →
      p.valuesSum low count start block = some (v, n) → n ≤ p.words.size
  | 0, start, block, v, n, hs, h => by
    rw [Program.valuesSum] at h
    cases h
    exact hs
  | count + 1, start, block, v, n, _, h => by
    rw [Program.valuesSum] at h
    cases hw : p.words[start]? with
    | none => simp [hw] at h
    | some value =>
      cases hl : p.words[start + 1]? with
      | none => simp [hw, hl] at h
      | some left =>
        have hlt : start + 1 < p.words.size := by
          rw [Array.getElem?_eq_some_iff] at hl
          exact hl.1
        cases hp : p.positionsSum low left.toNat (start + 2) 0 with
        | none => simp [hw, hl, hp] at h
        | some x =>
          simp only [hw, hl, hp, Option.bind_eq_bind, Option.bind_some] at h
          exact valuesSum_le p low count _ _ _ _
            (positionsSum_le p low _ _ _ _ _ (by omega) hp) h

/-- **The cursor after a block** is at most the words' count. -/
theorem blockValue_le {p : Program} {start : Nat} {low : Array EW} {v : EW} {n : Nat}
    (h : p.blockValue start low = some (v, n)) : n ≤ p.words.size := by
  unfold Program.blockValue at h
  cases hw : p.words[start]? with
  | none => simp [hw] at h
  | some count =>
    have hlt : start < p.words.size := by
      rw [Array.getElem?_eq_some_iff] at hw
      exact hw.1
    simp only [hw, Option.bind_eq_bind, Option.bind_some] at h
    exact valuesSum_le p low _ _ _ _ _ (by omega) h

/-- The loop's test: block `b + 1` within the `2^n` blocks. -/
theorem shr_eq_zero {b n : Nat} (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 b >>> n = 0#64) ↔ b < 2 ^ n := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact absurd h (Nat.two_pow_pos _).ne'
    · exact h
  · exact .inr

end

end NativeRustcVm.Program.Evaluate
