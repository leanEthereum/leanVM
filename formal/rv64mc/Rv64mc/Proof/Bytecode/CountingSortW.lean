/-
  Rv64mc.Proof.Bytecode.CountingSortW

  `Model.countingSortRust` pass by pass, in `StartsB`'s terms, for the functional contracts of the two
  `counting_sort`s: after the counting loop's first `j` items the `starts` list is `cntG` (`counts_eq`), after the
  prefix sums' first `k` words `preG` (`prefix_eq`), and in the placing loop `plcG` (`place_starts`). The sorted
  list after `j` placements (`place`) is the items with each placed item set at its key's start (`place_succ`); after
  all of them it is the model's result (`place_all`). Every key is below `K`, the keys' count.

  ## Main definitions

  * `stepC`, `stepP`, `stepL`, `fk`, `counts`, `starts`, `place`

  ## Main results

  * `getD_set_nat`, `counts_eq`, `prefix_eq`, `place_starts`, `place_length`, `place_zero`, `place_succ`,
    `place_all`
-/

import Rv64mc.Proof.Bytecode.StartsB
import Rv64mc.Model.Bytecode

namespace Rv64mc.Proof.Bytecode.CountingSortW

open Rv64mc.Proof.Bytecode.StartsB

variable {α : Type} (key : α → Nat)

/-- The counting loop's step. -/
def stepC (st : List Nat) (x : α) : List Nat := st.set (key x + 1) (st.getD (key x + 1) 0 + 1)

/-- The prefix sums' step. -/
def stepP (st : List Nat) (k : Nat) : List Nat := st.set k (st.getD k 0 + st.getD (k - 1) 0)

/-- The placing loop's step. -/
def stepL (acc : List α × List Nat) (x : α) : List α × List Nat :=
  (acc.1.set (acc.2.getD (key x) 0) x, acc.2.set (key x) (acc.2.getD (key x) 0 + 1))

/-- Item `j`'s key, `0` past the end. -/
def fk (items : List α) (j : Nat) : Nat := (items[j]?.map key).getD 0

/-- The `starts` list after the counting loop's first `j` items. -/
def counts (items : List α) (K j : Nat) : List Nat := (items.take j).foldl (stepC key) (List.replicate (K + 1) 0)

/-- The `starts` list after the prefix sums. -/
def starts (items : List α) (K : Nat) : List Nat :=
  (List.range' 1 K).foldl stepP (counts key items K items.length)

/-- The sorted list and the `starts` list after the placing loop's first `j` items. -/
def placeAcc (items : List α) (K j : Nat) : List α × List Nat :=
  (items.take j).foldl (stepL key) (items, starts key items K)

/-- The sorted list after the placing loop's first `j` items. -/
def place (items : List α) (K j : Nat) : List α := (placeAcc key items K j).1

theorem getD_set_nat (l : List Nat) {i : Nat} (v b : Nat) (hi : i < l.length) :
    (l.set i v).getD b 0 = if b = i then v else l.getD b 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : b = i
  · subst h; simp [hi]
  · simp [Ne.symm h, h]

theorem fk_of_lt {items : List α} {j : Nat} (hj : j < items.length) : fk key items j = key items[j] := by
  simp [fk, List.getElem?_eq_getElem hj]

theorem foldl_take_succ {β : Type} (f : β → α → β) (b : β) {items : List α} {j : Nat} (hj : j < items.length) :
    (items.take (j + 1)).foldl f b = f ((items.take j).foldl f b) items[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append]
  rfl

variable {key}

/-- **The counting loop's `starts`**: `cntG`. -/
theorem counts_eq {items : List α} {K : Nat} (hk : ∀ x ∈ items, key x < K) :
    ∀ j, j ≤ items.length → (counts key items K j).length = K + 1 ∧
      ∀ b, b ≤ K → (counts key items K j).getD b 0 = cntG (fk key items) j b
  | 0, _ => ⟨by simp [counts], fun b _ => by simp [counts, cntG_zero]⟩
  | j + 1, hj => by
    obtain ⟨h1, h2⟩ := counts_eq hk j (by omega)
    have hx := hk _ (List.getElem_mem (show j < items.length by omega))
    have e : counts key items K (j + 1) = stepC key (counts key items K j) items[j] :=
      foldl_take_succ _ _ (by omega)
    rw [e]
    refine ⟨by simp [stepC, h1], fun b hb => ?_⟩
    rw [stepC, getD_set_nat _ _ _ (by omega), h2 _ (by omega), ← cntG_step, fk_of_lt key (by omega),
      h2 _ (by omega)]

/-- **The prefix sums' `starts`**: `preG`, from a list of length `K + 1` holding `cntG` of all `n` items. -/
theorem prefix_eq {f : Nat → Nat} {n K : Nat} {c0 : List Nat} (hl : c0.length = K + 1)
    (hc : ∀ b, b ≤ K → c0.getD b 0 = cntG f n b) :
    ∀ k, k ≤ K → ((List.range' 1 k).foldl stepP c0).length = K + 1 ∧
      ∀ b, b ≤ K → ((List.range' 1 k).foldl stepP c0).getD b 0 = preG f n k b
  | 0, _ => ⟨hl, fun b hb => by rw [List.range'_zero, List.foldl_nil, hc b hb, preG_zero]⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := prefix_eq hl hc k (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simp [stepP, h1], fun b hb => ?_⟩
    rw [stepP, getD_set_nat _ _ _ (by omega), show 1 + 1 * k = k + 1 by omega, show k + 1 - 1 = k by omega,
      h2 _ (by omega), h2 _ (by omega), h2 _ (by omega), ← preG_step]

/-- The model's `starts` after the prefix sums: `plcG` with nothing placed. -/
theorem starts_eq {items : List α} {K : Nat} (hk : ∀ x ∈ items, key x < K) :
    (starts key items K).length = K + 1 ∧
      ∀ b, b ≤ K → (starts key items K).getD b 0 = plcG (fk key items) items.length 0 b := by
  obtain ⟨h1, h2⟩ := counts_eq hk items.length le_rfl
  obtain ⟨p1, p2⟩ := prefix_eq h1 h2 K le_rfl
  exact ⟨p1, fun b hb => by rw [starts, p2 b hb, plcG_zero _ hb]⟩

/-- **The placing loop's lists**: the sorted list keeps its length, the `starts` list is `plcG`. -/
theorem place_starts {items : List α} {K : Nat} (hk : ∀ x ∈ items, key x < K) :
    ∀ j, j ≤ items.length → (placeAcc key items K j).1.length = items.length ∧
      (placeAcc key items K j).2.length = K + 1 ∧
      ∀ b, b ≤ K → (placeAcc key items K j).2.getD b 0 = plcG (fk key items) items.length j b
  | 0, _ => by
    obtain ⟨h1, h2⟩ := starts_eq hk
    exact ⟨rfl, h1, h2⟩
  | j + 1, hj => by
    obtain ⟨h1, h2, h3⟩ := place_starts hk j (by omega)
    have hx := hk _ (List.getElem_mem (show j < items.length by omega))
    have e : placeAcc key items K (j + 1) = stepL key (placeAcc key items K j) items[j] :=
      foldl_take_succ _ _ (by omega)
    rw [e]
    refine ⟨by simp [stepL, h1], by simp [stepL, h2], fun b hb => ?_⟩
    simp only [stepL]
    rw [getD_set_nat _ _ _ (by omega), h3 _ (by omega), h3 _ (by omega), ← plcG_step, fk_of_lt key (by omega)]

theorem place_length {items : List α} {K : Nat} (hk : ∀ x ∈ items, key x < K) {j : Nat} (hj : j ≤ items.length) :
    (place key items K j).length = items.length := (place_starts hk j hj).1

theorem place_zero (items : List α) (K : Nat) : place key items K 0 = items := rfl

/-- **One placement**: item `j` set at its key's start, the keys below and the keys `fk j` placed before. -/
theorem place_succ {items : List α} {K : Nat} (hk : ∀ x ∈ items, key x < K) {j : Nat} (hj : j < items.length) :
    place key items K (j + 1) =
      (place key items K j).set (plcG (fk key items) items.length j (fk key items j)) items[j] := by
  have hx := hk _ (List.getElem_mem hj)
  have e : placeAcc key items K (j + 1) = stepL key (placeAcc key items K j) items[j] := foldl_take_succ _ _ hj
  rw [place, e, stepL, (place_starts hk j hj.le).2.2 _ (by omega), fk_of_lt key hj]
  rfl

/-- **All placed: the model's counting sort.** -/
theorem place_all (items : List α) (K : Nat) : place key items K items.length = Model.countingSortRust items K key := by
  simp only [place, placeAcc, List.take_length, starts, counts]
  rfl

end Rv64mc.Proof.Bytecode.CountingSortW
