module

public import LeanCircuitFormal.Xmss.Tables.Chains.Lemmas

/-!
# Helpers for `xmss leaf`

The leaf sponge's stream layout, the chains' tip exponents, and the values of the leaf table's
structure columns.
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss.Leaf

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss Chains

theorem log2Ceil_128 : log2Ceil 128 = 7 := log2Ceil_eq_of_toNat (by decide)

theorem range4 : Array.range 4 = #[0, 1, 2, 3] := by
  apply Array.toList_inj.mp; simp [List.range_succ]

theorem range25 : Array.range 25 = #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 24] := by
  apply Array.toList_inj.mp; simp [List.range_succ]

theorem range2 : List.range 2 = [0, 1] := by simp [List.range_succ]
theorem range9 : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by simp [List.range_succ]
theorem range11 : List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by simp [List.range_succ]
theorem range14 : List.range 14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by
  simp [List.range_succ]
theorem range17 : List.range 17 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := by
  simp [List.range_succ]

/-- A constraint `g (a + b) = 0` under a gate `g = 1`: `a = b`. -/
theorem eq_of_gate_one {g a b : K} (hg : g = 1) (h : g * (a + b) = 0) : a = b := by
  rw [hg, one_mul] at h
  have := congrArg (· + b) h
  simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this

theorem eq_zero_of_gate_one {g a : K} (hg : g = 1) (h : g * a = 0) : a = 0 := by
  rwa [hg, one_mul] at h

/-- The generator's `itemAt` is `leafItem`. -/
theorem itemAt_eq (b k : Nat) :
    (if 17 * b + k ≥ 2 && 17 * b + k - 2 < 58 then some (17 * b + k - 2) else none) =
      leafItem b k := by
  simp only [leafItem, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]

/-- Every cell `k` of a row carries an item on some row of the layer. -/
theorem valid_all (k : Nat) (hk : k < 17) :
    (Array.map (fun b => if (leafItem b k).isSome then (1 : UInt64) else 0) (Array.range 4)).all
      (fun a => a == 0) 0 4 = false := by
  simp only [range4, List.map_toArray, List.map_cons, List.map_nil, List.all_toArray',
    List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, List.all_cons,
    List.all_nil]
  revert k
  decide

theorem forIn_find (p : Nat → Bool) (g : Nat → UInt64) (l : List Nat) :
    (forIn (m := Id) l ((none : Option UInt64), ()) fun k _ =>
      if p k = true then pure (ForInStep.done (some (g k), ()))
      else pure (ForInStep.yield (none, ()))) = ((l.find? p).map g, ()) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons]
    by_cases h : p a
    · simp [h]
      rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte, pure_bind, ih, List.find?_cons_of_neg h]

theorem find_tip : ∀ i < 58,
    (List.range' 0 64).find? (fun k => xmssChainSpec.chainOfRow k == some i) = some (63 - i) := by
  decide +kernel

/-- Chain `i` of a layer ends on its row `63 - i`. -/
theorem tipExponent_eq (i : Nat) (hi : i < 58) :
    ChainsInfo.tipExponent xmssChainSpec 0 i = (63 - i).toUInt64 := by
  unfold ChainsInfo.tipExponent
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, GROUP]
  rw [forIn_find (fun k => xmssChainSpec.chainOfRow k == some i)
    (fun k => (64 : Nat).toUInt64 * 0 + k.toUInt64), Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    find_tip i hi]
  simp
  rfl

/-! ## Structure columns -/

theorem highSteps_toNat (s : UInt64) (hs : s = 1 ∨ s = 64) {k : Nat} (hk : k < 7) :
    ((highSteps 2 s 7)[k]!).toNat = if 2 ≤ k then s.toNat * 2 ^ (k - 2) else 0 := by
  rw [getElem!_pos (highSteps 2 s 7) k (by simpa [highSteps] using hk)]
  simp only [highSteps, Array.getElem_map, Array.getElem_range]
  rcases hs with rfl | rfl <;> interval_cases k <;> decide

/-- The high bits of a row index `z < 128`, scaled by `s`: `s * (z / 4)`. -/
theorem highSteps_sum (s : UInt64) (hs : s = 1 ∨ s = 64) {z : Nat} (hz : z < 128) :
    ((List.range (highSteps 2 s 7).size).map fun k ↦
      if z.testBit k then (highSteps 2 s 7)[k]!.toNat else 0).sum = s.toNat * (z / 4) := by
  have hsize : (highSteps 2 s 7).size = 7 := by simp [highSteps]
  rw [hsize, List.map_congr_left (g := fun k ↦
      if z.testBit k ∧ 2 ≤ k then s.toNat * 2 ^ (k - 2) else 0),
    show 7 = 2 + 5 from rfl, List.range_add, List.map_append, List.sum_append, List.map_map]
  · have h0 : ((List.range 2).map fun k ↦
        if z.testBit k ∧ 2 ≤ k then s.toNat * 2 ^ (k - 2) else 0).sum = 0 := by
      refine List.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have : ¬ 2 ≤ k := by have := List.mem_range.mp hk; omega
      simp [this]
    have h1 : ((List.range 5).map ((fun k ↦
        if z.testBit k ∧ 2 ≤ k then s.toNat * 2 ^ (k - 2) else 0) ∘ (2 + ·))).sum =
          s.toNat * ((List.range 5).map fun k ↦
            if (z / 2 ^ 2).testBit k then 2 ^ k else 0).sum := by
      rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
      rw [Nat.testBit_div_two_pow, Nat.add_comm k 2]
      by_cases hb : z.testBit (2 + k) <;> simp [hb]
    rw [h0, h1, sum_testBit', Nat.mod_eq_of_lt (by omega)]
    simp
  · intro k hk
    have hk := List.mem_range.mp hk
    rw [highSteps_toNat s hs hk]
    by_cases hb : z.testBit k <;> by_cases h2 : 2 ≤ k <;> simp [hb, h2]

theorem first_eval (z : Nat) : structureEval (Structure.pattern 0 2) z = ind (z % 4 = 0) := by
  rw [structureEval_pattern (by decide)]
  rfl

theorem notFirst_eval (z : Nat) :
    structureEval ((Structure.constant 1).add (Structure.pattern 0 2)) z = ind (z % 4 ≠ 0) := by
  rw [structureEval_add (isSeparable_constant 1) (isSeparable_pattern 0 2), structureEval_constant,
    first_eval, word_one]
  unfold ind
  by_cases h : z % 4 = 0
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false]
    exact CharTwo.add_self_eq_zero 1
  · simp [h]

theorem groupId_eval {z : Nat} (hz : z < 128) :
    structureEval (Structure.gpowAffine 0 (highSteps 2 1 7)) z = gp (z / 4) := by
  rw [structureEval_gpowAffine, highSteps_sum 1 (.inl rfl) hz, Nat.mod_eq_of_lt (by simp; omega)]
  simp

theorem padding_eval {z : Nat} (hz : z < 128) :
    structureEval ((Structure.pattern (Nat.toUInt64 3) 2).times (Structure.lessThan 128 7)) z =
      ind (z % 4 = 3) := by
  rw [structureEval_times (isSeparable_pattern _ _) (isSeparable_lessThan _ _),
    structureEval_pattern (by decide), structureEval_lessThan (by decide) (by decide) hz]
  simp only [show z < (128 : UInt64).toNat from hz, ↓reduceIte, mul_one]
  rfl

theorem rowIds_eval7 (base : UInt64) {z : Nat} (hz : z < 128) (hb : base.toNat < 2 ^ 32) :
    structureEval (rowIds base 2 7) z = gp (base.toNat + 2 * z) := by
  rw [rowIds, structureEval_gpowIndex (by decide) hz, Nat.mod_eq_of_lt (by simp; omega)]
  simp

theorem byLowBits4_eval (f : Nat → UInt64) (z : Nat) :
    structureEval (Structure.byLowBits ((Array.range 4).map f)) z = word (f (z % 4)) := by
  rw [structureEval_byLowBits_of_size (bits := 2) (by decide) (by simp)]
  have h : z % 4 < 4 := Nat.mod_lt _ (by decide)
  simp [Array.getD, h]

theorem gate_eval (k z : Nat) :
    structureEval (Structure.byLowBits ((Array.range 4).map fun b ↦
      if (leafItem b k).isSome then 1 else 0)) z = ind (leafItem (z % 4) k).isSome := by
  rw [byLowBits4_eval]
  exact word_ite _

theorem id_eval (f : Nat → UInt64) {z : Nat} (hz : z < 128) :
    structureEval ((Structure.gpowAffine 0 (highSteps 2 64 7)).times
      (Structure.byLowBits ((Array.range 4).map fun b ↦ gpowWord (f b)))) z =
      gp (64 * (z / 4)) * word (gpowWord (f (z % 4))) := by
  rw [structureEval_times (isSeparable_gpowAffine _ _) (isSeparable_byLowBits _), byLowBits4_eval,
    structureEval_gpowAffine, highSteps_sum 64 (.inr rfl) hz, Nat.mod_eq_of_lt (by simp; omega)]
  simp

/-- An item's identifier: `g^(64 (z / 4) + 63 - i)`. -/
theorem item_id {z i : Nat} (hi : i < 58) :
    gp (64 * (z / 4)) * word (gpowWord (ChainsInfo.tipExponent xmssChainSpec 0 i)) =
      gp (64 * (z / 4) + (63 - i)) := by
  have h63 : (63 - i).toUInt64.toNat = 63 - i :=
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  rw [tipExponent_eq i hi, word_gpowWord, word_two_pow_mod, h63, gp, gp, pow_add]

end LeanCircuitFormal.Xmss.Leaf

end
