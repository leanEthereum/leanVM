/-
  Zkvm.OpenLength

  The length of a phase's pruned bytes.
-/

module

public import Zkvm.OpenDecode
import Snark.Sponge.KeccakHash
import Mathlib.Tactic.Ring

/-!
# Lengths of the pruned bytes

`length_prunedBytes_le`, **`length_prunedOfOpenings_le`**: a phase's pruned bytes are at most
`8 * row + 32 * height` a query: `8 * row` a distinct position, `32` a sibling, at most one a level
and a distinct position.
-/

@[expose] public section

namespace LeanVM.Protocol.Compile

open Common.KeccakHash Snark.KeccakHash Common Common.Parameters Common.Transcript Iop Snark Snark.Rom
open Snark.Prover (sibling)

theorem length_flatMap_le {α β : Type} (f : α → List β) (c : ℕ) : ∀ l : List α,
    (∀ a ∈ l, (f a).length ≤ c) → (l.flatMap f).length ≤ c * l.length
  | [], _ => by simp
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    have ih := length_flatMap_le f c l fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

/-! ## The pruned bytes -/

theorem length_levelSiblings_le (lookup : ℕ → Digest256) (is : List ℕ) :
    (levelSiblings lookup is).flatten.length ≤ 32 * is.length := by
  unfold levelSiblings
  rw [← List.flatMap_def]
  have h := length_flatMap_le (fun i ↦ digestBytes (lookup (sibling i))) 32
    (is.filter fun i ↦ sibling i ∉ is) fun i _ ↦ (digestBytes_length _).le
  have hf := List.length_filter_le (fun i ↦ decide (sibling i ∉ is)) is
  omega

theorem length_parentsOf_le (is : List ℕ) : (parentsOf is).length ≤ is.length := by
  have h := length_distinctPositions_le (is.map (· / 2))
  rwa [distinctPositions, List.length_mergeSort, List.length_map] at h

theorem length_prunedSiblings_le (node : ℕ → ℕ → Digest256) : ∀ (h l : ℕ) (is : List ℕ),
    (prunedSiblings node l h is).flatten.length ≤ 32 * (h * is.length)
  | 0, _, _ => by simp [prunedSiblings]
  | h + 1, l, is => by
    have h1 := length_levelSiblings_le (node l) is
    have h2 := length_prunedSiblings_le node h (l + 1) (parentsOf is)
    have h3 := Nat.mul_le_mul_left h (length_parentsOf_le is)
    have h4 : (h + 1) * is.length = h * is.length + is.length := Nat.succ_mul _ _
    rw [prunedSiblings, List.flatten_append, List.length_append]
    omega

/-- **A pruned opening's length**: at most `8 * row + 32 * height` bytes a position. -/
theorem length_prunedBytes_le (node : ℕ → ℕ → Digest256) (leafAt : ℕ → List K)
    (height row : ℕ) (positions : List ℕ) :
    (prunedBytes node leafAt height row positions).length ≤
      positions.length * (8 * row + 32 * height) := by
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
        32 * (height * (distinctPositions positions).length) := Nat.add_le_add h1 h2
    _ = (distinctPositions positions).length * (8 * row + 32 * height) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hd

variable (H : Bytes → Digest256)

/-- **A phase's pruned bytes**: at most `8 * row + 32 * height` bytes a query. -/
theorem length_prunedOfOpenings_le (root : Digest256) (height row : ℕ) (ops : List Opening) :
    (prunedOfOpenings H root height row ops).length ≤ ops.length * (8 * row + 32 * height) := by
  have h := length_prunedBytes_le (labelOf H root height ops) (leafOf ops) height row
    (ops.map (·.leafIndex))
  rwa [List.length_map] at h

end LeanVM.Protocol.Compile

end
