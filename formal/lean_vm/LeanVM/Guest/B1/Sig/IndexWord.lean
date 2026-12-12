/-
  LeanVM.Guest.B1.Sig.IndexWord

  The hinted Q cells as the arms' address words: entry `z` of a window's Q cells is the `be_word`
  its arm sets.
-/

module

public import LeanVM.Guest.B1.Sig.SpValues
public import Statement.LeanVmGuestProver
import Mathlib.Data.List.GetD

/-!
# Index words

A window's mask keeps its bits in place, so entry `z` of `Prover.windowQ` is the `be_word` an arm
sets for node `z + 1` (`windowQ_getD`). A hint of equal-length chunks, as `Prover.lxQ` is, reads
chunk `m`'s entry `z` at `k m + z` (`getD_flatMap_range`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Guest LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-- Chunks `f 0, …, f (n - 1)`, each `k` long, are `k n` long. -/
theorem length_flatMap_chunks {α : Type} {k : ℕ} (f : ℕ → List α) (hf : ∀ m, (f m).length = k) :
    ∀ n, ((List.range n).flatMap f).length = k * n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_chunks f hf n]
    simp [hf, Nat.mul_succ]

/-- Entry `k m + z` of the chunks `f 0, …, f (n - 1)`, each `k` long, is entry `z` of `f m`. -/
theorem getD_flatMap_range {α : Type} {k : ℕ} (f : ℕ → List α) (hf : ∀ m, (f m).length = k) (d : α) :
    ∀ {n m z : ℕ}, m < n → z < k → ((List.range n).flatMap f).getD (k * m + z) d = (f m).getD z d
  | 0, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, m, z, hm, hz => by
    have hl : ∀ n, ((List.range n).flatMap f).length = k * n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf, Nat.mul_succ]
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
    · rw [List.getD_append _ _ _ _ (by
        rw [hl]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hz _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h))]
      exact getD_flatMap_range f hf d h hz
    · rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]
      simp

/-- **Entry `z` of a window's Q cells** is the `be_word` an arm of bits `b` sets for node `z + 1`, `b`
the window's bits of `index`. -/
theorem windowQ_getD (index k lo nodes : ℕ) {z : ℕ} (hz : z < nodes) :
    (Prover.windowQ index ((2 ^ k - 1) * 2 ^ lo) nodes).getD z 0 =
      word (beWordN (index / 2 ^ lo % 2 ^ k) lo (z + 1)) 0 := by
  rw [Prover.windowQ, List.getD_eq_getElem _ _ (by simpa using hz), List.getElem_map, List.getElem_range,
    and_mask, word_beWordN]

end
end LeanVM.Guest.B1.Sig
