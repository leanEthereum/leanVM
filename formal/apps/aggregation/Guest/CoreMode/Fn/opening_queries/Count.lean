/-
  Guest.CoreMode.Fn.opening_queries.Count

  The marked queries counted by position (`geCnt`, `ltCnt`): the splits the opening functions' return sets rest on.
-/

module

public import Guest.CoreMode.Fam.OpenSemDefs
import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting the marked queries by position

* `geCnt_add_ltCnt`: the marked queries at or above a position and below it are all of them;
* `geCnt_pos`: a marked query counts itself;
* `top_split`: at a loop iteration, `L = c·(N - i)` marked queries at increasing positions from the iteration's own
  (the iterations from `i` on), at least `odd + c·i` below it and at most `odd + c·N` in all: a marked query among the
  top `L` by position is among the top `L - c` or is one of the iteration's first `c`;
* `main_split`: at most `odd + c·N` marked, `odd ≤ 1`: a marked query is among the top `c·N` or is the lowest.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core
open Common.Parameters

public section

variable {rd : Reader} {Q : E} {n : ℕ}

theorem mem_marked {j : ℕ} : j ∈ marked rd Q n ↔ j < n ∧ Mk rd Q j := by
  classical
  simp [marked, Finset.mem_filter, Finset.mem_range]

theorem mem_geSet {j j' : ℕ} :
    j' ∈ ((marked rd Q n).filter fun j' ↦ posOf rd Q j ≤ posOf rd Q j') ↔
      j' < n ∧ Mk rd Q j' ∧ posOf rd Q j ≤ posOf rd Q j' := by
  rw [Finset.mem_filter, mem_marked, and_assoc]

/-- **The marked queries split at a position.** -/
theorem geCnt_add_ltCnt (j : ℕ) : geCnt rd Q n j + ltCnt rd Q n j = (marked rd Q n).card := by
  classical
  unfold geCnt ltCnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext j'
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h
      by_cases hle : posOf rd Q j ≤ posOf rd Q j'
      · exact .inl ⟨h, hle⟩
      · exact .inr ⟨h, by omega⟩
  · rw [Finset.disjoint_left]
    intro j' h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

/-- **A marked query counts itself** among those at or above its position. -/
theorem geCnt_pos {j : ℕ} (hj : j < n) (hm : Mk rd Q j) : 1 ≤ geCnt rd Q n j := by
  classical
  unfold geCnt
  exact Finset.card_pos.mpr ⟨j, mem_geSet.mpr ⟨hj, hm, le_rfl⟩⟩

/-- **The marked queries at or below a position `q` under `j`'s** are below `j`'s. -/
theorem card_le_ltCnt {q j : ℕ} (hq : q < posOf rd Q j) :
    ((marked rd Q n).filter fun j' ↦ posOf rd Q j' ≤ q).card ≤ ltCnt rd Q n j := by
  classical
  unfold ltCnt
  exact Finset.card_le_card fun j' h ↦ by
    simp only [Finset.mem_filter] at h ⊢
    exact ⟨h.1, by omega⟩

/-- **A marked query among the top `L` by position**, `L = c·(N - i)`: the `L` queries `sl m` are marked, at
increasing positions from `sl 0`'s; at least `k` marked queries lie below `sl 0`'s position and at most `k + L` are
marked. Then a marked `j` with at most `L` marked at or above it is among the top `L - c`, or is at the position of
one of `sl 0`, …, `sl (c - 1)`. -/
theorem top_split {L c k : ℕ} {sl : ℕ → ℕ} (hsl : ∀ m < L, sl m < n ∧ Mk rd Q (sl m))
    (hinc : ∀ m m', m < m' → m' < L → posOf rd Q (sl m) < posOf rd Q (sl m'))
    (hlt : k ≤ ltCnt rd Q n (sl 0)) (htot : (marked rd Q n).card ≤ k + L) {j : ℕ} (hj : j < n)
    (hm : Mk rd Q j) (hge : geCnt rd Q n j ≤ L) :
    geCnt rd Q n j ≤ L - c ∨ ∃ m < c, m < L ∧ posOf rd Q j = posOf rd Q (sl m) := by
  classical
  -- the queries `sl m` are the marked ones at or above `sl 0`'s position
  set G := (marked rd Q n).filter fun j' ↦ posOf rd Q (sl 0) ≤ posOf rd Q j' with hG
  set S := (Finset.range L).image sl with hS
  have hinj : ∀ m < L, ∀ m' < L, sl m = sl m' → m = m' := fun m hm m' hm' h ↦ by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact absurd (h ▸ hinc m m' h' hm') (lt_irrefl _)
    · exact absurd (h ▸ hinc m' m h' hm) (lt_irrefl _)
  have hSc : S.card = L := by
    rw [hS, Finset.card_image_of_injOn fun m hm m' hm' h ↦ hinj m (by simpa using hm) m' (by simpa using hm') h]
    simp
  have hSG : S ⊆ G := fun x hx ↦ by
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hm'
    refine mem_geSet.mpr ⟨(hsl m hm').1, (hsl m hm').2, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · exact le_rfl
    · exact (hinc 0 m h0 hm').le
  have hGc : G.card ≤ L := by
    have := geCnt_add_ltCnt (rd := rd) (Q := Q) (n := n) (sl 0)
    have : geCnt rd Q n (sl 0) = G.card := rfl
    omega
  have hGS : G = S := (Finset.eq_of_subset_of_card_le hSG (by omega)).symm
  -- `j` is at or above `sl 0`'s position, else it would add to the top `L`
  have hpos : posOf rd Q (sl 0) ≤ posOf rd Q j := by
    by_contra hlt'
    have hsub : insert j G ⊆ (marked rd Q n).filter fun j' ↦ posOf rd Q j ≤ posOf rd Q j' := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact mem_geSet.mpr ⟨hj, hm, le_rfl⟩
      · obtain ⟨h1, h2, h3⟩ := mem_geSet.mp hx
        exact mem_geSet.mpr ⟨h1, h2, by omega⟩
    have hjG : j ∉ G := fun h ↦ hlt' (mem_geSet.mp h).2.2
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hjG] at this
    have : geCnt rd Q n j = ((marked rd Q n).filter fun j' ↦ posOf rd Q j ≤ posOf rd Q j').card := rfl
    have : G.card = L := by rw [hGS, hSc]
    omega
  obtain ⟨m, hmL, rfl⟩ : ∃ m < L, sl m = j := by
    have : j ∈ S := hGS ▸ mem_geSet.mpr ⟨hj, hm, hpos⟩
    obtain ⟨m, hm', h⟩ := Finset.mem_image.mp this
    exact ⟨m, Finset.mem_range.mp hm', h⟩
  by_cases hmc : m < c
  · exact .inr ⟨m, hmc, hmL, rfl⟩
  · -- the queries `sl m'`, `m' < m`, lie below it
    left
    have hsub : ((marked rd Q n).filter fun j' ↦ posOf rd Q (sl m) ≤ posOf rd Q j') ⊆
        ((Finset.range L).filter (m ≤ ·)).image sl := fun x hx ↦ by
      obtain ⟨h1, h2, h3⟩ := mem_geSet.mp hx
      have hxS : x ∈ S := hGS ▸ mem_geSet.mpr ⟨h1, h2, le_trans hpos h3⟩
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hxS
      rw [Finset.mem_range] at hm'
      refine Finset.mem_image.mpr ⟨m', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm', ?_⟩, rfl⟩
      by_contra h'
      exact absurd h3 (not_le.mpr (hinc m' m (by omega) hmL))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := (Finset.range L).filter (m ≤ ·)) (f := sl)
    have h3 : ((Finset.range L).filter (m ≤ ·)).card = L - m := by
      rw [show (Finset.range L).filter (m ≤ ·) = Finset.Ico m L by ext; simp [Finset.mem_Ico]; omega]
      simp
    have : geCnt rd Q n (sl m) =
        ((marked rd Q n).filter fun j' ↦ posOf rd Q (sl m) ≤ posOf rd Q j').card := rfl
    omega

/-- **A query at the specialization**: at most `odd + c·N` marked, `odd ≤ 1`: at most `c·N` marked lie at or above
its position, or `odd = 1` and none below it. -/
theorem main_split {odd cN : ℕ} (hodd : odd ≤ 1) (htot : (marked rd Q n).card ≤ odd + cN) (j : ℕ) :
    geCnt rd Q n j ≤ cN ∨ odd = 1 ∧ ltCnt rd Q n j = 0 := by
  have := geCnt_add_ltCnt (rd := rd) (Q := Q) (n := n) j
  by_cases h : geCnt rd Q n j ≤ cN
  · exact .inl h
  · exact .inr ⟨by omega, by omega⟩

end

end LeanVM.Guest.CoreMode
