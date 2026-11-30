module

public import X86.Pilot.LeafBalanceCuts

/-!
# `prove_balance`: `mu` below 60

The GKR's points stay short enough for `eq_table` (at most 58 coordinates): `mu` is at most 59, since tree 0's first
level, the leaves padded, is a vector of 16-byte elements (`mu_le`); the levels the layers start with are `⌈mu / 2⌉`
(`stack_len_eq`), the first of them the padded leaves (`stack_head`).
-/

namespace X86.Pilot.LeafBalanceMuBound

open X86 X86.Model X86.Pilot.PushKit X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel
open X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.StackOpenDefs (vecE esAt)

@[expose] public section

theorem stack_len_eq (mu : Nat) (lv : List V) (ones : Ones) :
    (stackOf mu (levelsOf mu lv ones)).length = mu / 2 + mu % 2 := by
  unfold stackOf levelsOf
  split <;> simp <;> omega

theorem levels_drop (mu : Nat) (lv : List V) (ones : Ones) :
    (levelsOf mu lv ones).dropLast = (List.range (mu / 2)).map fun l => (lev lv ones l, coarsenR ones (4 * 4 ^ l)) := by
  unfold levelsOf
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.dropLast_concat]

theorem head_map {k : Nat} (hk : 0 < k) (f : Nat → List V × Ones) (X : List (List V × Ones)) :
    ((List.range k).map f ++ X).getD 0 ([], []) = f 0 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [List.range_succ_eq_map]
  rfl

/-- The levels' first, while any: the leaves padded. -/
theorem stack_head (mu : Nat) (lv : List V) (ones : Ones) (h : stackOf mu (levelsOf mu lv ones) ≠ []) :
    ((stackOf mu (levelsOf mu lv ones)).getD 0 ([], [])).1 = padL lv := by
  unfold stackOf at *
  by_cases ho : mu % 2 = 1
  · simp only [ho, ↓reduceIte] at h ⊢
    rw [levels_drop]
    by_cases h2 : mu / 2 = 0
    · simp only [h2, List.range_zero, List.map_nil, List.nil_append]
      simp [levelsOf, h2, lev]
    · rw [head_map (by omega)]; rfl
  · simp only [ho, ↓reduceIte] at h ⊢
    rw [levels_drop] at h ⊢
    have h2 : mu / 2 ≠ 0 := fun h0 => h (by simp [h0])
    rw [← List.append_nil ((List.range (mu / 2)).map _), head_map (by omega)]
    rfl

theorem log2Ceil_le {n : Nat} (h : n < 2 ^ 59) : log2Ceil n ≤ 59 := by
  unfold log2Ceil
  split
  · omega
  · have := (Nat.log2_lt (by omega)).mpr (show n - 1 < 2 ^ 59 by omega)
    omega

theorem padL_len (v : List V) : v.length ≤ (padL v).length := by
  simp [padL]

theorem getElem_getD {α : Type} (l : List α) (x : α) (h : 0 < l.length) : l[0]'h = l.getD 0 x := by
  cases l with
  | nil => exact absurd h (Nat.lt_irrefl 0)
  | cons a l => rfl

section
variable [AllocModel]

/-- **`mu` at most 59**, from tree 0's first level in memory. -/
theorem mu_le {I : In} {al : List V} {be : V} {d : DataMem} {v : BitVec 64}
    (h0 : 0 < (stackOf (muP I al be) (levelsT I al be 0)).length)
    (hv : LvAt d v ((stackOf (muP I al be) (levelsT I al be 0))[0]'h0)) : muP I al be ≤ 59 := by
  have hne := List.ne_nil_of_length_pos h0
  have hg := getElem_getD _ ([], []) h0
  have hV : VecAt d v 16 := hv.1
  have hE : vecE d v = ((stackOf (muP I al be) (levelsT I al be 0)).getD 0 ([], [])).1 := hg ▸ hv.2.1
  have hs := stack_head (muP I al be) (leavesT I al be 0).1 (leavesT I al be 0).2 hne
  rw [← show levelsT I al be 0 = levelsOf (muP I al be) (leavesT I al be 0).1 (leavesT I al be 0).2 from rfl,
    ← hE] at hs
  have hl : (vecE d v).length = lenAt d v := by
    unfold vecE esAt; rw [List.length_map, List.length_range]
  have h1 := padL_len (leavesT I al be 0).1
  rw [← hs, hl] at h1
  have := hV.le
  have := hV.capOk
  unfold muP
  exact log2Ceil_le (n := (leavesT I al be 0).1.length) (by omega)

/-- **The first layer's bound**: the levels the layers start with, twice, at most 60. -/
theorem stack_bound {I : In} {al : List V} {be : V} {d : DataMem} {v : BitVec 64}
    (h0 : 0 < (stackOf (muP I al be) (levelsT I al be 0)).length)
    (hv : LvAt d v ((stackOf (muP I al be) (levelsT I al be 0))[0]'h0)) :
    2 * (stackOf (muP I al be) (levelsT I al be 0)).length ≤ 61 := by
  have := mu_le h0 hv
  unfold levelsT
  rw [stack_len_eq]
  omega

end

end

end X86.Pilot.LeafBalanceMuBound
