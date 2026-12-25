/-
  LeanVM.Guest.B1.Pcs.LevelBuf

  The words of a level's query records' buffer, region by region, and a run read inside a run.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelAt
public import LeanVM.Guest.B1.KeccakGkr.LoopRuns

/-!
# The query records' buffer, read

`levelQueriesW pos wins marks folds` is one entry of the level's own block. Its callees read and
write runs inside it.

* `levelQueriesW_pos`, `levelQueriesW_wins`, `levelQueriesW_marks`, `levelQueriesW_folds`: the
  buffer's word at an index of each region.
* `readsAt_sub`: a memory that holds a run holds the runs inside it.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Core.Value LeanVM.Core.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.VerifySub (ptr loadHolds_ptr_add)

@[expose] public section

private theorem pad_length {l : List E} {m : ℕ} (h : l.length ≤ m) :
    (l ++ List.replicate (m - l.length) (0 : E)).length = m := by
  rw [List.length_append, List.length_replicate]
  omega

/-- The buffer's word at a position's index. -/
theorem levelQueriesW_pos (pos wins marks folds : List E) {k : ℕ} (hk : k < pos.length) :
    (levelQueriesW pos wins marks folds)[k]? = pos[k]? := by
  unfold levelQueriesW
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left hk]

/-- The buffer's word at a windows' pointer's index. -/
theorem levelQueriesW_wins (pos wins marks folds : List E) (hp : pos.length ≤ qWins) {k : ℕ}
    (hk : k < wins.length) : (levelQueriesW pos wins marks folds)[qWins + k]? = wins[k]? := by
  have hP := pad_length hp
  unfold levelQueriesW
  rw [List.getElem?_append_left
      (by rw [List.length_append, List.length_append, hP]; simp only [List.length_append]; omega),
    List.getElem?_append_left
        (by rw [List.length_append, hP]; simp only [List.length_append]; omega),
    List.getElem?_append_right (by rw [hP]; omega), hP, Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

/-- The buffer's word at a mark's index. -/
theorem levelQueriesW_marks (pos wins marks folds : List E) (hp : pos.length ≤ qWins)
    (hw : wins.length ≤ qMark - qWins) (hqm : qWins ≤ qMark) {k : ℕ} (hk : k < marks.length) :
    (levelQueriesW pos wins marks folds)[qMark + k]? = marks[k]? := by
  have hP := pad_length hp
  have hW := pad_length hw
  have hPW : ((pos ++ List.replicate (qWins - pos.length) (0 : E)) ++
      (wins ++ List.replicate (qMark - qWins - wins.length) 0)).length = qMark := by
    rw [List.length_append, hP, hW]
    omega
  unfold levelQueriesW
  rw [List.getElem?_append_left
      (by rw [List.length_append, hPW]; simp only [List.length_append]; omega),
    List.getElem?_append_right (by rw [hPW]; omega), hPW, Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

/-- The buffer's word at a fold's index. -/
theorem levelQueriesW_folds (pos wins marks folds : List E) (hp : pos.length ≤ qWins)
    (hw : wins.length ≤ qMark - qWins) (hm : marks.length ≤ qFold - qMark) (hqm : qWins ≤ qMark)
    (hmf : qMark ≤ qFold) (k : ℕ) :
    (levelQueriesW pos wins marks folds)[qFold + k]? = folds[k]? := by
  have hP := pad_length hp
  have hW := pad_length hw
  have hM := pad_length hm
  have hAll : (((pos ++ List.replicate (qWins - pos.length) (0 : E)) ++
      (wins ++ List.replicate (qMark - qWins - wins.length) 0)) ++
      (marks ++ List.replicate (qFold - qMark - marks.length) 0)).length = qFold := by
    rw [List.length_append, List.length_append, hP, hW, hM]
    omega
  unfold levelQueriesW
  rw [List.getElem?_append_right (by rw [hAll]; omega), hAll, Nat.add_sub_cancel_left]

/-- **A memory that holds a run holds the runs inside it**: the words `ys` from the offset `k`. -/
theorem readsAt_sub {rd : Reader} {a k : ℕ} {xs ys : List E} (h : ReadsAt rd (ptr a) xs)
    (hy : ∀ j (hj : j < ys.length), xs[k + j]? = some ys[j]) : ReadsAt rd (ptr (a + k)) ys := by
  intro j hj
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp (hy j hj)
  have hx := h (k + j) hlt
  rw [he] at hx
  exact loadHolds_ptr_add.mpr hx

end
end LeanVM.Guest.B1.Pcs
