/-
  LeanVM.Guest.Pcs.ReadLength

  The length of a leanPCS proof written from any scalars and openings.
-/

module

public import LeanVM.Guest.Pcs.Counts

/-!
# The length of a proof written from any scalars and openings

The walk's
output is short whatever it is given: a scalar is `24` bytes, and a phase's pruned bytes are at
most `8 * row + 40 * height` an opening (`length_prunedOfOpenings_le`), `row` and `height` those
of a commitment of the skeleton.

* `length_skelBytesF_le`: along a skeleton whose commitments have at most `27` levels and `96`
  words a row, the walk writes at most `24` bytes a scalar and `1848` an opening it is given.
* **`length_proofOfRead_count_le`**: for `16 ≤ n ≤ 32`, `proofOfRead` has at most
  `24 * openScalars n` bytes and `1848` an opening.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound

/-- Whether an operation is a commitment of at most `27` levels and `96` words a row, or any other
operation. -/
def commitFit : Op → Bool
  | .commit h _ r => decide (h ≤ 27 ∧ r ≤ 96)
  | _ => true

/-- **The walk's bytes, whatever it is given**: along a skeleton whose commitments have at most
`27` levels and `96` words a row, from roots of such commitments, at most `24` bytes a scalar of
the skeleton and `1848 = 8 * 96 + 40 * 27` an opening. -/
theorem length_skelBytesF_le : ∀ (sk : List Op) (roots : List (Digest320 × ℕ × ℕ × ℕ))
    (xs : List E) (os : List (List Opening)), (∀ op ∈ sk, commitFit op = true) →
    (∀ e ∈ roots, e.2.1 ≤ 27 ∧ e.2.2.2 ≤ 96) →
    (skelBytesF sk roots xs os).1.length + (skelBytesF sk roots xs os).2.length ≤
      24 * skScalars sk + 1848 * (os.map List.length).sum := by
  intro sk
  induction sk with
  | nil => intro roots xs os _ _; simp [skelBytesF]
  | cons op sk ih =>
    intro roots xs os hsk hr
    have ih' := fun roots xs os hr ↦
      ih roots xs os (fun o ho ↦ hsk o (List.mem_cons_of_mem _ ho)) hr
    cases op with
    | read =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesF]
      · have := ih' roots xs os hr
        rw [skelBytesF, skScalars]
        dsimp only
        rw [List.length_append, length_toBytes]
        omega
    | sample =>
      rw [skelBytesF, skScalars]
      exact ih' roots xs os hr
    | grind bits =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesF]
      · have := ih' roots xs os hr
        rw [skelBytesF, skScalars]
        dsimp only
        rw [List.length_append, length_toBytes]
        omega
    | commit ht w r =>
      rcases xs with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
      · simp [skelBytesF]
      · simp [skelBytesF]
      · have hc : ht ≤ 27 ∧ r ≤ 96 := of_decide_eq_true (hsk _ List.mem_cons_self)
        have := ih' (roots ++ [(rootOfScalars (x0, x1), ht, w, r)]) xs os fun e he ↦ by
          rcases List.mem_append.1 he with he | he
          · exact hr e he
          · obtain rfl := List.mem_singleton.1 he
            exact hc
        rw [skelBytesF, skScalars]
        dsimp only
        rw [List.length_append, List.length_append, length_toBytes, length_toBytes]
        omega
    | query i depth count =>
      rcases os with _ | ⟨phase, os⟩
      · simp [skelBytesF]
      · rw [skelBytesF, skScalars]
        rcases hri : roots[i]? with _ | ⟨root, ht, w, r⟩
        · simp
        · have hf : ht ≤ 27 ∧ r ≤ 96 := hr _ (List.mem_of_getElem? hri)
          have hp := length_prunedOfOpenings_le (fun _ ↦ root) root ht r phase
          rw [← prunedOfOpeningsF_eq] at hp
          have := ih' roots xs os hr
          have hle : phase.length * (8 * r + 40 * ht) ≤ phase.length * 1848 :=
            Nat.mul_le_mul_left _ (by omega)
          dsimp only
          rw [List.length_append, List.map_cons, List.sum_cons]
          omega

private theorem skOpen_commitFit_all :
    (List.range' 16 17).all (fun n ↦ (skOpen n).all commitFit) = true := by decide +kernel

/-- **The proof written from any scalars and openings is short**: for `16 ≤ n ≤ 32`, at most
`24 * openScalars n` bytes and `1848` an opening of `os`. -/
theorem length_proofOfRead_count_le {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (root : Digest320)
    (xs : List E) (os : List (List Opening)) :
    (proofOfRead n root xs os).length ≤
      24 * openScalars n + 1848 * (os.map List.length).sum := by
  have hd := (level_bounds h16 h32 (i := 0) (by have := levelCount_bounds h16 h32; omega)).2.2.2.2
  have hall := List.all_eq_true.mp skOpen_commitFit_all n (List.mem_range'_1.mpr ⟨h16, by omega⟩)
  rw [proofOfRead, List.length_append]
  exact length_skelBytesF_le _ _ xs os (List.all_eq_true.mp hall) fun e he ↦ by
      obtain rfl := List.mem_singleton.1 he
      exact ⟨hd, by norm_num⟩

end LeanPcs

end
