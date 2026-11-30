module

public import X86.Pilot.ToBytesSort

/-!
# `binary_search_by_key` as the binary runs it

`bsLoop kAt x base size`: while `size > 1`, `mid = base + size / 2`, `base` stays if `kAt mid > x` and moves to `mid`
otherwise, `size -= size / 2`. On an array strictly increasing below `n` from `(0, n)` (`bs_spec`): the result `b` is
below `n`, its key is `x` exactly when some key is, and `b` plus one when `kAt b < x` is the number of keys below `x`
(an index is below it exactly when its key is below `x`). `takeWhile_length`: that number over a list increasing by
key is the length of its `takeWhile`.
-/

namespace X86.Pilot.ToBytesSearch

open X86.Pilot.ToBytesSort

@[expose] public section

/-- `binary_search_by`'s loop. -/
def bsLoop (kAt : Nat → Nat) (x : Nat) (base size : Nat) : Nat :=
  if size ≤ 1 then base
  else bsLoop kAt x (if x < kAt (base + size / 2) then base else base + size / 2) (size - size / 2)
termination_by size
decreasing_by omega

theorem bsLoop_step {kAt : Nat → Nat} {x base size : Nat} (h : 1 < size) :
    bsLoop kAt x base size =
      bsLoop kAt x (if x < kAt (base + size / 2) then base else base + size / 2) (size - size / 2) := by
  rw [bsLoop]
  simp only [show ¬size ≤ 1 by omega, ↓reduceIte]

theorem bsLoop_one {kAt : Nat → Nat} {x base size : Nat} (h : size ≤ 1) : bsLoop kAt x base size = base := by
  rw [bsLoop]
  simp only [h, ↓reduceIte]

/-- Strictly increasing below `n`. -/
def StrictBelow (kAt : Nat → Nat) (n : Nat) : Prop := ∀ i j, i < j → j < n → kAt i < kAt j

/-- The loop's invariant: the answer in `[base, base + size)`. -/
theorem bs_inv {kAt : Nat → Nat} {x n : Nat} (hs : StrictBelow kAt n) :
    ∀ size base, 1 ≤ size → base + size ≤ n → (base = 0 ∨ kAt base ≤ x) →
      (base + size = n ∨ x < kAt (base + size)) →
      bsLoop kAt x base size < n ∧ (bsLoop kAt x base size = 0 ∨ kAt (bsLoop kAt x base size) ≤ x) ∧
        (bsLoop kAt x base size + 1 = n ∨ x < kAt (bsLoop kAt x base size + 1)) := by
  intro size
  induction size using Nat.strongRecOn with
  | ind size ih =>
    intro base h1 h2 h3 h4
    by_cases hs1 : size ≤ 1
    · rw [bsLoop_one hs1]
      obtain rfl : size = 1 := by omega
      exact ⟨by omega, h3, h4⟩
    · rw [bsLoop_step (by omega)]
      have hmid : base + size / 2 < n := by omega
      by_cases hc : x < kAt (base + size / 2)
      · simp only [hc, ↓reduceIte]
        refine ih (size - size / 2) (by omega) base (by omega) (by omega) h3 (.inr ?_)
        by_cases he : base + (size - size / 2) = base + size / 2
        · rw [he]
          exact hc
        · have := hs (base + size / 2) (base + (size - size / 2)) (by omega) (by omega)
          omega
      · simp only [hc, ↓reduceIte]
        refine ih (size - size / 2) (by omega) (base + size / 2) (by omega) (by omega) (.inr (by omega)) ?_
        rw [show base + size / 2 + (size - size / 2) = base + size by omega]
        exact h4

/-- **The search** from `(0, n)` on keys strictly increasing below `n > 0`. -/
theorem bs_spec {kAt : Nat → Nat} {x n : Nat} (hs : StrictBelow kAt n) (hn : 0 < n) :
    bsLoop kAt x 0 n < n ∧ (kAt (bsLoop kAt x 0 n) = x ↔ ∃ i < n, kAt i = x) ∧
      ∀ i < n, (i < bsLoop kAt x 0 n + (if kAt (bsLoop kAt x 0 n) < x then 1 else 0) ↔ kAt i < x) := by
  have hI := bs_inv (x := x) hs n 0 hn (by omega) (.inl rfl) (.inl (by omega))
  obtain ⟨b, hbd⟩ : ∃ b, bsLoop kAt x 0 n = b := ⟨_, rfl⟩
  rw [hbd] at hI ⊢
  obtain ⟨hb, hlo, hhi⟩ := hI
  have hbelow : ∀ i, i < b → kAt i < x ∨ (kAt i < kAt b ∧ kAt b ≤ x) := fun i hi => by
    rcases hlo with h0 | h0
    · omega
    · exact .inr ⟨hs i b hi hb, h0⟩
  have habove : ∀ i, b < i → i < n → x < kAt i := fun i hi hin => by
    rcases hhi with e | e
    · omega
    · by_cases e' : b + 1 = i
      · subst e'
        exact e
      · have := hs (b + 1) i (by omega) hin
        omega
  refine ⟨hb, ⟨fun h => ⟨b, hb, h⟩, fun ⟨i, hi, he⟩ => ?_⟩, fun i hi => ?_⟩
  · rcases Nat.lt_trichotomy i b with h | rfl | h
    · rcases hbelow i h with h' | h' <;> omega
    · exact he
    · have := habove i h hi
      omega
  · rcases Nat.lt_trichotomy i b with h | rfl | h
    · have h' := hbelow i h
      have : kAt i < x := by omega
      constructor
      · intro
        exact this
      · intro
        omega
    · by_cases hc : kAt i < x
      · simp [hc]
      · simp [hc]
    · have hge := habove i h hi
      constructor
      · intro hlt
        split at hlt <;> omega
      · intro
        omega

/-- Over a list increasing by key, the indices whose keys are below `v` are those below its `takeWhile`'s length. -/
theorem takeWhile_length {key : Nat → Nat} {l : List Nat} (hl : Inc key l) (v : Nat) :
    ∀ i < l.length, (i < (l.takeWhile fun x => decide (key x < v)).length ↔ key l[i]! < v) := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons c r ih =>
    unfold Inc at hl
    rw [List.pairwise_cons] at hl
    intro i hi
    by_cases hc : key c < v
    · rw [List.takeWhile_cons_of_pos (by simpa using hc), List.length_cons]
      cases i with
      | zero => simp [hc]
      | succ i =>
        have := ih hl.2 i (by simp at hi; omega)
        simp only [List.getElem!_cons_succ]
        omega
    · rw [List.takeWhile_cons_of_neg (by simpa using hc)]
      simp only [List.length_nil, Nat.not_lt_zero, false_iff]
      cases i with
      | zero => simpa using hc
      | succ i =>
        have hm : r[i]! ∈ r := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hi; omega)]
          exact List.getElem_mem _
        have := hl.1 _ hm
        simp only [List.getElem!_cons_succ]
        omega

end

end X86.Pilot.ToBytesSearch
