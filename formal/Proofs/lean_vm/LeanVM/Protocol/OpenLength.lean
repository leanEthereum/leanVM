/-
  LeanVM.Protocol.OpenLength

  The length of a phase's pruned bytes.
-/

module

public import LeanVM.Protocol.OpenDecode
import LeanVM.Protocol.KeccakHash
import LeanVM.Facts.LanesOf
import Mathlib.Tactic.Ring

/-!
# Lengths of the pruned bytes

`length_prunedBytes_le`, **`length_prunedOfOpenings_le`**: a phase's pruned bytes, of leaves of at
most `width` words, are at most `8 * width + 32 * height` a query: `8 * width` a distinct position,
`32` a sibling, at most one a level and a distinct position. In a tree of digests of `w` words a
sibling is `8 * w` bytes.
-/

@[expose] public section

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash
open LeanVM.Prover (sibling)

variable {w : ℕ}

theorem length_flatMap_le {α β : Type} (f : α → List β) (c : ℕ) : ∀ l : List α,
    (∀ a ∈ l, (f a).length ≤ c) → (l.flatMap f).length ≤ c * l.length
  | [], _ => by simp
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    have ih := length_flatMap_le f c l fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

/-! ## The pruned bytes -/

theorem length_levelSiblings_le (lookup : ℕ → Digest w) (is : List ℕ) :
    (levelSiblings lookup is).flatten.length ≤ 8 * w * is.length := by
  unfold levelSiblings
  rw [← List.flatMap_def]
  have h := length_flatMap_le (fun i ↦ Merkle.digestBytes (lookup (sibling i))) (8 * w)
    (is.filter fun i ↦ sibling i ∉ is) fun i _ ↦ (Merkle.digestBytes_length _).le
  have hf := List.length_filter_le (fun i ↦ decide (sibling i ∉ is)) is
  exact h.trans (Nat.mul_le_mul_left _ hf)

theorem length_parentsOf_le (is : List ℕ) : (parentsOf is).length ≤ is.length := by
  have h := length_distinctPositions_le (is.map (· / 2))
  rwa [distinctPositions, List.length_mergeSort, List.length_map] at h

theorem length_prunedSiblings_le (node : ℕ → ℕ → Digest w) : ∀ (h l : ℕ) (is : List ℕ),
    (prunedSiblings node l h is).flatten.length ≤ 8 * w * (h * is.length)
  | 0, _, _ => by simp [prunedSiblings]
  | h + 1, l, is => by
    have h1 := length_levelSiblings_le (node l) is
    have h2 := length_prunedSiblings_le node h (l + 1) (parentsOf is)
    have h3 := Nat.mul_le_mul_left h (length_parentsOf_le is)
    rw [prunedSiblings, List.flatten_append, List.length_append]
    calc _ ≤ 8 * w * is.length + 8 * w * (h * is.length) :=
          Nat.add_le_add h1 (h2.trans (Nat.mul_le_mul_left _ h3))
      _ = 8 * w * ((h + 1) * is.length) := by ring

/-- **A pruned opening's length**, its leaves of at most `width` words: at most
`8 * width + 8 * w * height` bytes a position. -/
theorem length_prunedBytes_le (node : ℕ → ℕ → Digest w) (leafAt : ℕ → List K)
    (height width : ℕ) (positions : List ℕ) (hleaf : ∀ q ∈ positions, (leafAt q).length ≤ width) :
    (prunedBytes node leafAt height positions).length ≤
      positions.length * (8 * width + 8 * w * height) := by
  have hd := length_distinctPositions_le positions
  have h1 := length_flatMap_le (fun q ↦ (leafAt q).flatMap K.toBytes) (8 * width)
    (distinctPositions positions) fun q hq ↦ by
      rw [length_flatMap_toBytes]
      have := hleaf q (mem_distinctPositions.mp hq)
      omega
  have h2 := length_prunedSiblings_le node height 0 (distinctPositions positions)
  have hrev (l : List Bytes) : l.reverse.flatten.length = l.flatten.length := by simp
  unfold prunedBytes prunedTokens leafRows
  rw [hrev, List.flatten_append, List.length_append, ← List.flatMap_def]
  calc _ ≤ 8 * width * (distinctPositions positions).length +
        8 * w * (height * (distinctPositions positions).length) := Nat.add_le_add h1 h2
    _ = (distinctPositions positions).length * (8 * width + 8 * w * height) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hd

variable (H : Bytes → Digest256)

/-- The leaf the openings give at one of their positions is one of theirs. -/
theorem leafOf_mem {ops : List Opening} {q : ℕ} (hq : q ∈ ops.map (·.leafIndex)) :
    ∃ o ∈ ops, leafOf ops q = o.leaf := by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
  cases hf : ops.find? (·.leafIndex = o.leafIndex) with
  | none => exact absurd (List.find?_eq_none.mp hf o ho) (by simp)
  | some o' => exact ⟨o', List.mem_of_find?_eq_some hf, by simp [leafOf, hf]⟩

/-- **A phase's pruned bytes**, its leaves of at most `width` words: at most
`8 * width + 32 * height` bytes a query. -/
theorem length_prunedOfOpenings_le (root : Digest256) (height width : ℕ) (ops : List Opening)
    (hleaf : ∀ o ∈ ops, o.leaf.length ≤ width) :
    (prunedOfOpenings H root height ops).length ≤ ops.length * (8 * width + 32 * height) := by
  have h := length_prunedBytes_le (labelOf H root height ops) (leafOf ops) height width
    (ops.map (·.leafIndex)) fun q hq ↦ by
      obtain ⟨o, ho, he⟩ := leafOf_mem hq
      exact he ▸ hleaf o ho
  rwa [List.length_map] at h

end LeanVM.Protocol.Compile

end
