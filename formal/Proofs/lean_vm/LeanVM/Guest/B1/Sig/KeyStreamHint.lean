/-
  LeanVM.Guest.B1.Sig.KeyStreamHint

  The words of a key's stream as the prover hints it: value `i`'s are at its place in the stream.
-/

module

public import LeanVM.Guest.B1.Sig.Names
public import Spec.Guest.Prover
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.SplitIfs

/-!
# The hinted stream

`Prover.keyStream values` writes the values one after the other, each as one word or, across two
blocks, two (`cutWords`). So value `i`'s words start at `streamAt i` (`streamCells_keyStream`), and
there are `streamWords n` of them (`length_keyStream`), for any number of values.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

theorem length_cutWords (cut : ℕ) (v : List UInt8) : (cutWords cut v).length = if cut = 0 then 1 else 2 := by
  unfold cutWords
  split <;> rfl

/-- The next value starts after this one's words. -/
theorem streamAt_succ (i : ℕ) : streamAt (i + 1) = streamAt i + if streamCut i = 0 then 1 else 2 := by
  unfold streamAt streamCut
  split_ifs <;> omega

/-- **The hinted stream**: each value's words, cut where a block ends. -/
theorem keyStream_eq (vs : List (List UInt8)) :
    Prover.keyStream vs = vs.zipIdx.flatMap fun p ↦ cutWords (streamCut p.2) p.1 := by
  refine List.flatMap_congr fun p _ ↦ ?_
  simp only [cutWords, streamCut, HashSig.valueBytes, rate]
  by_cases h : 20 ≤ 136 - (42 + 20 * p.2) % 136
  · have hc : (42 + 20 * p.2) / 136 = (42 + 20 * p.2 + 19) / 136 := by omega
    simp only [h, hc, ↓reduceIte]
    rfl
  · have hc : ¬ (42 + 20 * p.2) / 136 = (42 + 20 * p.2 + 19) / 136 := by omega
    have h0 : ¬ 136 - (42 + 20 * p.2) % 136 = 0 := by omega
    simp only [h, hc, h0, ↓reduceIte]

/-- The words of the values from the `s`-th on: value `s + i`'s are `streamAt (s + i) - streamAt s`
words in. -/
private theorem stream_from : ∀ (vs : List (List UInt8)) (s : ℕ),
    streamAt s + ((vs.zipIdx s).flatMap fun p ↦ cutWords (streamCut p.2) p.1).length = streamAt (s + vs.length) ∧
      ∀ (i : ℕ) (hi : i < vs.length), streamAt s ≤ streamAt (s + i) ∧
        ∀ r < (cutWords (streamCut (s + i)) vs[i]).length,
          ((vs.zipIdx s).flatMap fun p ↦ cutWords (streamCut p.2) p.1).getD (streamAt (s + i) - streamAt s + r) 0 =
            (cutWords (streamCut (s + i)) vs[i]).getD r 0
  | [], s => ⟨rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | v :: vs, s => by
    obtain ⟨hl, hg⟩ := stream_from vs (s + 1)
    have hs := streamAt_succ s
    rw [← length_cutWords (streamCut s) v] at hs
    simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_cons]
    refine ⟨by rw [← Nat.add_assoc, ← hs, hl]; congr 1; omega, fun i hi ↦ ?_⟩
    rcases i with _ | i
    · refine ⟨Nat.le_refl _, fun r hr ↦ ?_⟩
      simp only [Nat.add_zero, Nat.sub_self, Nat.zero_add, List.getElem_cons_zero] at hr ⊢
      exact List.getD_append _ _ _ _ hr
    · obtain ⟨hle, hg⟩ := hg i (by omega)
      have e : s + (i + 1) = s + 1 + i := by omega
      simp only [e, List.getElem_cons_succ]
      refine ⟨by omega, fun r hr ↦ ?_⟩
      rw [List.getD_append_right _ _ _ _ (by omega), ← hg r hr]
      congr 1
      omega

theorem length_keyStream (vs : List (List UInt8)) : (Prover.keyStream vs).length = streamWords vs.length := by
  have := (stream_from vs 0).1
  rw [show streamAt 0 = 0 from rfl, Nat.zero_add, Nat.zero_add] at this
  rw [keyStream_eq, this]
  unfold streamAt streamWords
  omega

/-- **Value `i`'s words in the hinted stream.** -/
theorem streamCells_keyStream {vs : List (List UInt8)} {i : ℕ} (hi : i < vs.length) :
    streamCells (fun k ↦ (Prover.keyStream vs).getD k 0) i = cutWords (streamCut i) vs[i] := by
  have h := ((stream_from vs 0).2 i hi).2
  simp only [Nat.zero_add, show streamAt 0 = 0 from rfl, Nat.sub_zero, ← keyStream_eq] at h
  unfold streamCells
  split
  · rename_i h0
    have := h 0 (by rw [length_cutWords, ite_eq_left h0]; omega)
    rw [Nat.add_zero] at this
    dsimp only
    rw [this, cutWords, ite_eq_left h0]
    rfl
  · rename_i h0
    have hl : (cutWords (streamCut i) vs[i]).length = 2 := by rw [length_cutWords, ite_eq_right h0]
    have h1 := h 0 (by omega)
    rw [Nat.add_zero] at h1
    dsimp only
    rw [h1, h 1 (by omega), cutWords, ite_eq_right h0]
    rfl

end
end LeanVM.Guest.B1.Sig
