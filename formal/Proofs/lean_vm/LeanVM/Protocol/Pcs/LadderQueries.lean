/-
  LeanVM.Protocol.Pcs.LadderQueries

  Every level of leanPCS's opening at the rate exponent `1` has at least `14` queries: one kernel
  check of the query table.
-/

module

public import LeanVM.Protocol.Pcs.Ladder

/-!
# A floor on a level's queries

A guest sums a level's queries by batches, and its batched sum asks at least one batch
(`level_residual`, `level_residual_slow`). `levelQueries_ge` is the floor the query table gives
them: `14` queries at every level of every size.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier

/-- Whether every level of `2^n` words has at least `14` queries. -/
def levelQueriesCheck (n : ℕ) : Bool :=
  (List.range (levelCount n)).all fun i ↦ decide (14 ≤ levelQueries n i)

theorem levelQueriesCheck_all : (List.range' 16 17).all levelQueriesCheck = true := by
  decide +kernel

/-- **Every level has at least `14` queries.** -/
theorem levelQueries_ge {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    14 ≤ levelQueries n i :=
  of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp levelQueriesCheck_all n (List.mem_range'_1.mpr ⟨h16, by omega⟩)) i
    (List.mem_range.mpr hi))

end LeanPcs

end
