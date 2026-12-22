/-
  LeanVM.Protocol.Pcs.OpenLength

  The length of a phase's pruned bytes of leanPCS openings.
-/

module

public import LeanVM.Protocol.Pcs.OpenDecode
import LeanVM.Protocol.OpenLength
import Mathlib.Tactic.Ring

/-!
# Lengths of the pruned bytes of leanPCS

The sibling of `LeanVM.Protocol.OpenLength` for leanPCS's tree of five-word digests.
`length_prunedBytes_le`, **`length_prunedOfOpenings_le`**: a phase's pruned bytes are at most
`8 * row + 40 * height` a query: `8 * row` a distinct position, `40` a sibling, at most one a level
and a distinct position.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile
open LeanVM.Prover (sibling)

/-! ## The pruned bytes -/

theorem length_levelSiblings_le (lookup : ℕ → Digest320) (is : List ℕ) :
    (levelSiblings lookup is).flatten.length ≤ 40 * is.length := by
  unfold levelSiblings
  rw [← List.flatMap_def]
  have h := length_flatMap_le (fun i ↦ digestBytes (lookup (sibling i))) 40
    (is.filter fun i ↦ sibling i ∉ is) fun i _ ↦ (digestBytes_length _).le
  have hf := List.length_filter_le (fun i ↦ decide (sibling i ∉ is)) is
  omega

theorem length_prunedSiblings_le (node : ℕ → ℕ → Digest320) : ∀ (h l : ℕ) (is : List ℕ),
    (prunedSiblings node l h is).flatten.length ≤ 40 * (h * is.length)
  | 0, _, _ => by simp [prunedSiblings]
  | h + 1, l, is => by
    have h1 := length_levelSiblings_le (node l) is
    have h2 := length_prunedSiblings_le node h (l + 1) (parentsOf is)
    have h3 := Nat.mul_le_mul_left h (length_parentsOf_le is)
    have h4 : (h + 1) * is.length = h * is.length + is.length := Nat.succ_mul _ _
    rw [prunedSiblings, List.flatten_append, List.length_append]
    omega

/-- **A pruned opening's length**: at most `8 * row + 40 * height` bytes a position. -/
theorem length_prunedBytes_le (node : ℕ → ℕ → Digest320) (leafAt : ℕ → List K)
    (height row : ℕ) (positions : List ℕ) :
    (prunedBytes node leafAt height row positions).length ≤
      positions.length * (8 * row + 40 * height) := by
  have hd := length_distinctPositions_le positions
  have h1 := length_flatMap_le
    (fun q ↦ ((leafAt q).drop ((leafAt q).length - row)).flatMap K.toBytes) (8 * row)
    (distinctPositions positions) fun q _ ↦ by
      rw [length_flatMap_toBytes, List.length_drop]
      omega
  have h2 := length_prunedSiblings_le node height 0 (distinctPositions positions)
  have hrev (l : List Bytes) : l.reverse.flatten.length = l.flatten.length := by simp
  unfold prunedBytes prunedTokens leafRows
  rw [hrev, List.flatten_append, List.length_append, ← List.flatMap_def]
  calc _ ≤ 8 * row * (distinctPositions positions).length +
        40 * (height * (distinctPositions positions).length) := Nat.add_le_add h1 h2
    _ = (distinctPositions positions).length * (8 * row + 40 * height) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hd

variable (H : Bytes → Digest320)

/-- **A phase's pruned bytes**: at most `8 * row + 40 * height` bytes a query. -/
theorem length_prunedOfOpenings_le (root : Digest320) (height row : ℕ) (ops : List Opening) :
    (prunedOfOpenings H root height row ops).length ≤ ops.length * (8 * row + 40 * height) := by
  have h := length_prunedBytes_le (labelOf H root height ops) (leafOf ops) height row
    (ops.map (·.leafIndex))
  rwa [List.length_map] at h

end LeanPcs

end
