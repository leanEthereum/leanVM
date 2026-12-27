/-
  LeanVM.Guest.LeanPcs.Bytes

  A run of leanPCS's verifier on a proof's bytes is a typed run on the scalars and the openings it
  records.
-/

module

public import LeanVM.Guest.LeanPcs.Typed
public import LeanVM.Protocol.LeanPcs.OpenPruned

/-!
# From the bytes to a typed run of leanPCS

The sibling of `LeanVM.Guest.B1.Common.Bytes` for leanPCS's tree of five-word digests.

* `openPhase_of_openWithHash`: an opening read off the bytes (`openWithHash`) is an opened phase.
* **`runTyped_of_run`**: a run on the bytes is a typed run on the scalars and the openings it
  records (`Read`), to the same value, sponge and roots, whatever follows them.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

variable (H : Bytes → Id Digest320) (F : KeccakState → Id KeccakState)

/-- **An opening read off the bytes is an opened phase**, of the commitment's shape. -/
theorem openPhase_of_openWithHash {root : Digest320} {height width row : ℕ} {ps : List ℕ}
    {bytes rest : Bytes} {ops : List Opening}
    (h : openWithHash (m := Id) H root height width row ps bytes = some (ops, rest)) :
    Id.run (openPhaseWithHash (m := Id) H root height width row ps ops) =
      some (ops.map (·.leaf)) := by
  obtain ⟨⟨leafAt, pathAt, rfl⟩, -, hok⟩ := openWithHash_id H h
  have hidx : (ps.map fun q ↦ (⟨q, leafAt q, pathAt q⟩ : Opening)).map Opening.leafIndex = ps := by
    simp [Function.comp_def]
  refine openPhase_eq_leaves H (by simp) (fun o ho ↦ ?_) (fun k hk ho ↦ ?_) hidx
  · obtain ⟨words, -, hw⟩ := (hok o ho).1
    rw [hw]
    simp
  have := (hok _ (List.getElem_mem ho)).2
  simp only [List.getElem_map] at this ⊢
  exact this

/-- **A run on the bytes is a typed run on the scalars and the openings it records**, to the same
value, sponge and roots, whatever follows them. -/
theorem runTyped_of_run {α : Type} : ∀ (p : VerifierProgram α) (s : LeanPcsState)
    (r : α × LeanPcsState), runWithHash (m := Id) H F p s = some r →
    ∃ (xs : List E) (os : List (List Opening)),
      r.2.read.scalars = s.read.scalars ++ xs ∧ r.2.read.openings = s.read.openings ++ os ∧
      ∀ (rest : List E) (orest : List (List Opening)),
        runTyped (m := Id) H F p ⟨s.sponge, xs ++ rest, os ++ orest, s.roots⟩ =
          some (r.1, ⟨r.2.sponge, rest, orest, r.2.roots⟩) := by
  intro p
  induction p with
  | ret a =>
    intro s r h
    obtain rfl : (a, s) = r := Option.some.inj h
    exact ⟨[], [], by simp, by simp, fun _ _ ↦ rfl⟩
  | fail =>
    intro s r h
    simp [runWithHash, pure] at h
  | read k ih =>
    intro s r h
    obtain ⟨x, bytes, -, hg, h⟩ := (runWithHash_read_eq_some_iff H F k s r).mp h
    obtain ⟨xs, os, h1, h2, hrun⟩ := ih x _ r h
    refine ⟨x :: xs, os, by simpa using h1, h2, fun rest orest ↦ ?_⟩
    simp only [runTyped, List.cons_append, hg]
    exact hrun rest orest
  | sample k ih =>
    intro s r h
    exact ih _ _ r h
  | grind bits k ih =>
    intro s r h
    obtain ⟨n, bytes, -, hg, hp, h⟩ := (runWithHash_grind_eq_some_iff H F bits k s r).mp h
    obtain ⟨xs, os, h1, h2, hrun⟩ := ih _ r h
    refine ⟨n :: xs, os, by simpa using h1, h2, fun rest orest ↦ ?_⟩
    simp only [runTyped, List.cons_append, hg]
    change (if powOk bits (absorbNonce (m := Id) F s.sponge n).1 = true then _ else _) = _
    rw [ite_eq_left hp]
    exact hrun rest orest
  | commit height width row k ih =>
    intro s r h
    obtain ⟨root, low, high, bytes, ht, hg, h⟩ :=
      (runWithHash_commit_eq_some_iff H F height width row k s r).mp h
    obtain ⟨rfl, -, hc, -⟩ := takeRoot_eq_some ht
    obtain ⟨xs, os, h1, h2, hrun⟩ := ih _ r h
    refine ⟨low :: high :: xs, os, by simpa using h1, h2, fun rest orest ↦ ?_⟩
    simp only [runTyped, List.cons_append, hg]
    rw [ite_eq_left hc]
    exact hrun rest orest
  | query i ps k ih =>
    intro s r h
    obtain ⟨root, height, width, row, ops, bytes, hr, hop, h⟩ :=
      (runWithHash_query_eq_some_iff H F i ps k s r).mp h
    obtain ⟨xs, os, h1, h2, hrun⟩ := ih _ _ r h
    refine ⟨xs, ops :: os, h1, by simpa using h2, fun rest orest ↦ ?_⟩
    have hphase : openPhaseWithHash (m := Id) H root height width row ps ops =
        some (ops.map (·.leaf)) := openPhase_of_openWithHash H hop
    exact (runTyped_query_eq_some_iff H F i ps k _ _).mpr
      ⟨root, height, width, row, ops, os ++ orest, _, hr, rfl, hphase, hrun rest orest⟩

end LeanPcs

end
