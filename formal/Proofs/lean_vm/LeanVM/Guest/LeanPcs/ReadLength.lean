/-
  LeanVM.Guest.LeanPcs.ReadLength

  The length of a leanPCS proof written from any scalars and openings.
-/

module

public import LeanVM.Guest.LeanPcs.Counts

/-!
# The length of a proof written from any scalars and openings

The walk's output is short whatever scalars it is given, and whatever openings of leaves of at most
`96` words: a scalar is `24` bytes, and a phase's pruned bytes are at most `8 * 96 + 40 * height` an
opening (`length_prunedOfOpenings_le`). So `proofOfRead` has at most `24 * openScalars n` bytes and
`1848` an opening (`length_proofOfRead_count_le`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound

/-- Whether an operation is a commitment of at most `27` levels, or any other operation. -/
def commitFit : Op → Bool
  | .commit h _ => decide (h ≤ 27)
  | _ => true

/-- **The walk's bytes, whatever scalars it is given**: along a skeleton whose commitments have at
most `27` levels, from roots of such commitments, of openings whose leaves have at most `96` words,
at most `24` bytes a scalar of the skeleton and `1848 = 8 * 96 + 40 * 27` an opening. -/
theorem length_skelBytesF_le : ∀ (sk : List Op) (roots : List (Digest320 × ℕ × ℕ))
    (xs : List E) (os : List (List Opening)), (∀ op ∈ sk, commitFit op = true) →
    (∀ e ∈ roots, e.2.1 ≤ 27) → (∀ ph ∈ os, ∀ o ∈ ph, o.leaf.length ≤ 96) →
    (skelBytesF sk roots xs os).1.length + (skelBytesF sk roots xs os).2.length ≤
      24 * skScalars sk + 1848 * (os.map List.length).sum := by
  intro sk
  induction sk with
  | nil => intro roots xs os _ _ _; simp [skelBytesF]
  | cons op sk ih =>
    intro roots xs os hsk hr hos
    have ih' := fun roots xs os hr hos ↦
      ih roots xs os (fun o ho ↦ hsk o (List.mem_cons_of_mem _ ho)) hr hos
    cases op with
    | read =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesF]
      · have := ih' roots xs os hr hos
        rw [skelBytesF, skScalars]
        dsimp only
        rw [List.length_append, length_toBytes]
        omega
    | sample =>
      rw [skelBytesF, skScalars]
      exact ih' roots xs os hr hos
    | grind bits =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesF]
      · have := ih' roots xs os hr hos
        rw [skelBytesF, skScalars]
        dsimp only
        rw [List.length_append, length_toBytes]
        omega
    | commit ht w =>
      rcases xs with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
      · simp [skelBytesF]
      · simp [skelBytesF]
      · have hc : ht ≤ 27 := of_decide_eq_true (hsk _ List.mem_cons_self)
        have := ih' (roots ++ [(rootOfScalars (x0, x1), ht, w)]) xs os (fun e he ↦ by
          rcases List.mem_append.1 he with he | he
          · exact hr e he
          · obtain rfl := List.mem_singleton.1 he
            exact hc) hos
        rw [skelBytesF, skScalars]
        dsimp only
        rw [List.length_append, List.length_append, length_toBytes, length_toBytes]
        omega
    | query i depth count =>
      rcases os with _ | ⟨phase, os⟩
      · simp [skelBytesF]
      · rw [skelBytesF, skScalars]
        rcases hri : roots[i]? with _ | ⟨root, ht, w⟩
        · simp
        · have hf : ht ≤ 27 := hr _ (List.mem_of_getElem? hri)
          have hp := length_prunedOfOpenings_le (fun _ ↦ root) root ht 96 phase
            (hos phase List.mem_cons_self)
          rw [← prunedOfOpeningsF_eq] at hp
          have := ih' roots xs os hr fun ph hph ↦ hos ph (List.mem_cons_of_mem _ hph)
          have hle : phase.length * (8 * 96 + 40 * ht) ≤ phase.length * 1848 :=
            Nat.mul_le_mul_left _ (by omega)
          dsimp only
          rw [List.length_append, List.map_cons, List.sum_cons]
          omega

private theorem skOpen_commitFit_all :
    sizes.all (fun n ↦ (skOpen n).all commitFit) = true := by decide +kernel

/-- **The proof written from any scalars and openings of leaves of at most `96` words is short**:
for `16 ≤ n ≤ 32`, at most `24 * openScalars n` bytes and `1848` an opening of `os`. -/
theorem length_proofOfRead_count_le {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (root : Digest320)
    (xs : List E) (os : List (List Opening)) (hos : ∀ ph ∈ os, ∀ o ∈ ph, o.leaf.length ≤ 96) :
    (proofOfRead n root xs os).length ≤
      24 * openScalars n + 1848 * (os.map List.length).sum := by
  have hd := (level_bounds h16 h32 (i := 0) (by have := levelCount_bounds h16 h32; omega)).2.2.2.2
  have hall := List.all_eq_true.mp skOpen_commitFit_all n (mem_sizes h16 h32)
  rw [proofOfRead, List.length_append]
  exact length_skelBytesF_le _ _ xs os (List.all_eq_true.mp hall) (fun e he ↦ by
      obtain rfl := List.mem_singleton.1 he
      exact hd) hos

end LeanPcs

end
