module

public import NativeVm.Math.Layout
public import NativeRustcVm.Layout.Values

/-!
# `stack_offsets`' model facts

For `n` blocks of log-sizes `sizes`: the order `insertion_sort` leaves in the order array (`ord`, a
permutation of the indices, `ord_perm`), and the layout after its first `k` blocks (`P`, the
model's fold `placeStep` along it). Where `n` is the number of sizes, `stackOffsets` is `P` after
all (`stackOffsets_eq`), and `OffsetsFit` fails where the code fails: a size past `63`
(`not_fit_size`), a sum past `u64` (`not_fit_sum`), and holds where the sum stays a `u64`
(`fit_end`).
-/

namespace NativeRustcVm.Layout.StackOffsets

open NativeVm.Model NativeRustcVm.Layout
open NativeVm.Math.Layout (placeStep getD_set! stackOffsets_order)
open LeanVM (log2Ceil)

@[expose] public section

/-- The order `insertion_sort` leaves in the order array. -/
def ord (n : Nat) (sizes : Array Nat) : Array Nat :=
  insertionSort (sortLt (sizes.getD · 0)) (Array.range n)

/-- The layout after the first `k` blocks of the order. -/
def P (n : Nat) (sizes : Array Nat) (k : Nat) : Array Nat × Nat :=
  ((ord n sizes).toList.take k).foldl (placeStep (sizes.getD · 0)) (Array.replicate n 0, 0)

end

public section

variable {n : Nat} {sizes : Array Nat}

theorem ord_perm (n : Nat) (sizes : Array Nat) : (ord n sizes).toList.Perm (List.range n) := by
  have h := NativeVm.Equiv.insertionSort_perm (sortLt (sizes.getD · 0)) (Array.range n)
  rwa [Array.toList_range] at h

theorem ord_size (n : Nat) (sizes : Array Nat) : (ord n sizes).size = n := by
  simpa using (ord_perm n sizes).length_eq

theorem ord_mem {i : Nat} (h : i ∈ (ord n sizes).toList) : i < n :=
  List.mem_range.mp ((ord_perm n sizes).mem_iff.mp h)

theorem ord_lt {k : Nat} (hk : k < (ord n sizes).size) : (ord n sizes)[k] < n :=
  ord_mem (Array.getElem_mem_toList hk)

private theorem foldl_snd (sz : Nat → Nat) :
    ∀ (L : List Nat) (acc : Array Nat × Nat),
      (L.foldl (placeStep sz) acc).2 = acc.2 + (L.map (2 ^ sz ·)).sum
  | [], acc => by simp
  | x :: L, acc => by
    rw [List.foldl_cons, foldl_snd sz L, List.map_cons, List.sum_cons, placeStep]
    simp only
    omega

private theorem foldl_size (sz : Nat → Nat) :
    ∀ (L : List Nat) (acc : Array Nat × Nat), (L.foldl (placeStep sz) acc).1.size = acc.1.size
  | [], acc => rfl
  | x :: L, acc => by
    rw [List.foldl_cons, foldl_size sz L, placeStep]
    simp

theorem P_snd (n : Nat) (sizes : Array Nat) (k : Nat) :
    (P n sizes k).2 = (((ord n sizes).toList.take k).map (2 ^ sizes.getD · 0)).sum := by
  rw [P, foldl_snd, Nat.zero_add]

theorem P_size (n : Nat) (sizes : Array Nat) (k : Nat) : (P n sizes k).1.size = n := by
  rw [P, foldl_size]; simp

theorem P_zero (n : Nat) (sizes : Array Nat) : P n sizes 0 = (Array.replicate n 0, 0) := by
  simp [P]

theorem P_succ {k : Nat} (hk : k < (ord n sizes).size) :
    P n sizes (k + 1) = placeStep (sizes.getD · 0) (P n sizes k) (ord n sizes)[k] := by
  simp [P, List.take_add_one, List.foldl_append, hk]

theorem P_succ_snd {k : Nat} (hk : k < (ord n sizes).size) :
    (P n sizes (k + 1)).2 = (P n sizes k).2 + 2 ^ sizes.getD (ord n sizes)[k] 0 := by
  rw [P_succ hk, placeStep]

theorem P_succ_getD {k : Nat} (hk : k < (ord n sizes).size) (i : Nat) :
    (P n sizes (k + 1)).1.getD i 0 =
      if i = (ord n sizes)[k] then (P n sizes k).2 else (P n sizes k).1.getD i 0 := by
  rw [P_succ hk, placeStep, getD_set!, P_size]
  have := ord_lt hk
  by_cases h : i = (ord n sizes)[k] <;> simp [h, this]

theorem take_length_ord (n : Nat) (sizes : Array Nat) :
    (ord n sizes).toList.take n = (ord n sizes).toList :=
  List.take_of_length_le (by simp [ord_size])

/-! ## The sizes, `n` of them -/

private theorem le_sum_of_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | _ :: _, _, .head _ => by simp
  | y :: _, _, .tail _ h => by have := le_sum_of_mem h; simp; omega

private theorem sum_take_le (f : Nat → Nat) (L : List Nat) (j : Nat) :
    ((L.take j).map f).sum ≤ (L.map f).sum := by
  conv_rhs => rw [← List.take_append_drop j L]
  rw [List.map_append, List.sum_append]
  omega

section
variable (hn : sizes.size = n)
include hn

/-- **The model's `stackOffsets`** is `P` after every block. -/
theorem stackOffsets_eq :
    stackOffsets sizes = ((P n sizes n).1, log2Ceil (P n sizes n).2) := by
  subst hn
  have e : stackOffsets sizes =
      (((ord sizes.size sizes).toList.foldl (placeStep (sizes.getD · 0))
          (Array.replicate sizes.size 0, 0)).1,
        log2Ceil ((ord sizes.size sizes).toList.foldl (placeStep (sizes.getD · 0))
          (Array.replicate sizes.size 0, 0)).2) := by
    rw [Array.foldl_toList]
    rfl
  rw [e, P, take_length_ord]

/-- The total of the sizes, along the order. -/
theorem total_eq :
    (sizes.toList.map (2 ^ ·)).sum = ((ord n sizes).toList.map (2 ^ sizes.getD · 0)).sum := by
  subst hn
  have e : sizes.toList.map (2 ^ ·) = (List.range sizes.size).map (2 ^ sizes.getD · 0) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < sizes.size := by simpa using h1
    simp [Array.getD, hi]
  rw [e, ((ord_perm _ _).map _).sum_eq]

/-- A size past `63`: the blocks do not fit. -/
theorem not_fit_size {i : Nat} (hi : i < n) (h : 64 ≤ sizes.getD i 0) : ¬OffsetsFit sizes :=
  fun hf ↦ by
  subst hn
  have := hf.1 _ (Array.getElem_mem hi)
  have e : sizes.getD i 0 = sizes[i] := by simp [Array.getD, hi]
  omega

/-- A sum past `u64`: the blocks do not fit. -/
theorem not_fit_sum {k : Nat} (hk : k < (ord n sizes).size)
    (h : 2 ^ 64 ≤ (P n sizes k).2 + 2 ^ sizes.getD (ord n sizes)[k] 0) : ¬OffsetsFit sizes :=
  fun hf ↦ by
  have h1 := hf.2
  rw [total_eq hn] at h1
  have h2 := sum_take_le (2 ^ sizes.getD · 0) (ord n sizes).toList (k + 1)
  rw [← P_snd, P_succ_snd hk] at h2
  omega

/-- The sum a `u64`: the blocks fit. -/
theorem fit_end (h : (P n sizes n).2 < 2 ^ 64) : OffsetsFit sizes := by
  have ht : (sizes.toList.map (2 ^ ·)).sum = (P n sizes n).2 := by
    rw [total_eq hn, P_snd, take_length_ord]
  refine ⟨fun s hs ↦ ?_, by rw [ht]; exact h⟩
  have h1 := le_sum_of_mem (List.mem_map_of_mem (f := (2 ^ ·)) (Array.mem_toList_iff.mpr hs))
  rw [ht] at h1
  by_contra hc
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_not_lt hc)
  omega

end

end

end NativeRustcVm.Layout.StackOffsets
