module

public import LeanCircuitFormal.Structure

/-!
# A structure column's table of values

`Ir.Structure.values` evaluates a separable structure column on every row with the generator's
word arithmetic: its row `z` is the word of `structureEval` at `z` (`word_values`), so a column
whose value is nonzero on some row is not `allZero` (`allZero_eq_false`).
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir

theorem foldl_setIfInBounds (f : Nat → UInt64) (N : Nat) : ∀ k, k ≤ N →
    (List.foldl (fun b a ↦ b.setIfInBounds a (f a)) (Array.replicate N 0)
      (List.range' 0 k)).size = N ∧
      ∀ i < N, (List.foldl (fun b a ↦ b.setIfInBounds a (f a)) (Array.replicate N 0)
        (List.range' 0 k))[i]? = some (if i < k then f i else 0)
  | 0, _ => by simp +contextual
  | k + 1, hk => by
    obtain ⟨hs, hg⟩ := foldl_setIfInBounds f N k (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add,
      Nat.one_mul]
    generalize List.foldl (fun b a ↦ b.setIfInBounds a (f a)) (Array.replicate N 0)
      (List.range' 0 k) = A at hs hg ⊢
    refine ⟨by simp [hs], fun i hi ↦ ?_⟩
    rw [Array.getElem?_setIfInBounds, hg i hi]
    by_cases hik : k = i
    · subst hik; simp [hs, hi]
    · by_cases h1 : i < k
      · simp [hik, h1, (by omega : i < k + 1)]
      · have h2 : ¬ i < k + 1 := by omega
        simp only [hik, h1, h2, ite_false]

theorem shiftRight_and_one_eq_zero {z a : Nat} (hz : z < 2 ^ 64) (ha : a < 64) :
    (UInt64.ofNat z >>> UInt64.ofNat a &&& 1 = 0) ↔ z.testBit a = false := by
  rw [← UInt64.toNat_inj]
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hz,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt ha, UInt64.toNat_one,
    UInt64.toNat_zero]
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_two_eq_zero_or_one (z / 2 ^ a)
  constructor <;> intro h <;> simp_all

theorem word_foldl_mulKWord (g : Nat → UInt64) : ∀ (k : Nat) (acc : UInt64),
    word (List.foldl (fun b a ↦ mulKWord b (g a)) acc (List.range' 0 k)) =
      word acc * ((List.range k).map fun a ↦ word (g a)).prod
  | 0, acc => by simp
  | k + 1, acc => by
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, word_mulKWord,
      word_foldl_mulKWord g k, List.range_succ, List.map_append, List.prod_append]
    simp [mul_assoc]

/-- A term's value on row `z`, computed with words. -/
theorem word_at (t : Separable) {z : Nat} (hz : z < 2 ^ 64) (hs : t.factors.size ≤ 64) :
    word (t.at (UInt64.ofNat z)) = separableEval t z := by
  simp only [Separable.at, Nat.toUInt64_eq, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, bind_pure, Id.run_pure]
  rw [word_foldl_mulKWord, separableEval_eq, factorsEval_eq]
  congr 2
  refine List.map_congr_left fun a ha ↦ ?_
  have ha := List.mem_range.mp ha
  rw [getElem!_pos t.factors a ha, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ha,
    Option.getD_some, factorEval]
  by_cases hb : z.testBit a
  · have : ¬ (UInt64.ofNat z >>> UInt64.ofNat a &&& 1 = 0) := by
      rw [shiftRight_and_one_eq_zero hz (by omega)]; simp [hb]
    simp [this, hb]
  · have : UInt64.ofNat z >>> UInt64.ofNat a &&& 1 = 0 := by
      rw [shiftRight_and_one_eq_zero hz (by omega)]; simpa using hb
    simp [this, hb]

theorem values_separable (ts : Array Separable) (n : Nat) :
    (Structure.separable ts).values n =
      List.foldl (fun b a ↦ b.setIfInBounds a (ts.foldl (fun b t ↦ b ^^^ t.at (UInt64.ofNat a)) 0))
        (Array.replicate (2 ^ n) 0) (List.range' 0 (2 ^ n)) := by
  simp only [Structure.values, Nat.toUInt64_eq, Array.forIn_pure_yield_eq_foldl,
    Array.set!_eq_setIfInBounds, bind_pure_comp, map_pure, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, bind_pure, Id.run_pure, Nat.shiftLeft_eq, one_mul]

theorem word_foldl_xor (ts : List Separable) (z : Nat) (hz : z < 2 ^ 64)
    (hs : ∀ t ∈ ts, t.factors.size ≤ 64) : ∀ acc : UInt64,
    word (ts.foldl (fun b t ↦ b ^^^ t.at (UInt64.ofNat z)) acc) =
      word acc + (ts.map fun t ↦ separableEval t z).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    intro acc
    rw [List.foldl_cons, ih (fun t' h ↦ hs t' (List.mem_cons_of_mem _ h)), word_xor,
      word_at t hz (hs t List.mem_cons_self)]
    simp [add_assoc]

/-- **A column nonzero on some row is not `allZero`.** -/
theorem allZero_eq_false {ts : Array Separable} {n z : Nat} (hz : z < 2 ^ n) (hn : n ≤ 64)
    (hs : ∀ t ∈ ts, t.factors.size ≤ 64) (h : structureEval (.separable ts) z ≠ 0) :
    (Structure.separable ts).allZero n = false := by
  have hz64 : z < 2 ^ 64 := lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) hn)
  obtain ⟨hsz, hg⟩ := foldl_setIfInBounds
    (fun a ↦ ts.foldl (fun b t ↦ b ^^^ t.at (UInt64.ofNat a)) 0) (2 ^ n) (2 ^ n) le_rfl
  rw [Structure.allZero, values_separable, Bool.eq_false_iff]
  intro hall
  rw [Array.all_eq_true] at hall
  have hzs : z < _ := hsz ▸ hz
  have h0 := hall z hzs
  have hz' := hg z hz
  rw [Array.getElem?_eq_getElem hzs, ite_eq_left hz, Option.some_inj] at hz'
  rw [hz', beq_iff_eq] at h0
  apply h
  have := word_foldl_xor ts.toList z hz64 (fun t ht ↦ hs t (by simpa using ht)) 0
  rw [Array.foldl_toList, h0] at this
  rw [word_zero, zero_add] at this
  rw [structureEval_separable, ← this]

/-- The column without terms is `allZero`. -/
theorem allZero_empty (n : Nat) : (Structure.separable #[]).allZero n = true := by
  obtain ⟨hsz, hg⟩ := foldl_setIfInBounds
    (fun a ↦ (#[] : Array Separable).foldl (fun b t ↦ b ^^^ t.at (UInt64.ofNat a)) 0)
    (2 ^ n) (2 ^ n) le_rfl
  rw [Structure.allZero, values_separable, Array.all_eq_true]
  intro i hi
  have hi' := hg i (hsz ▸ hi)
  rw [Array.getElem?_eq_getElem hi, Option.some_inj] at hi'
  rw [hi']
  split <;> simp

end LeanCircuitFormal.Xmss

end
