/-
  LeanVM.Guest.B1.LeanPcs.TreePlacedDefs

  What `lean_pcs_tree`'s placed lemma takes of `lean_pcs_queries`' placed lemma, and what the levels take of
  `lean_pcs_tree`'s.
-/

module

public import LeanVM.Guest.B1.LeanPcs.CapPushes
public import LeanVM.Guest.B1.LeanPcs.Placed

/-!
# `lean_pcs_queries` and `lean_pcs_tree`, placed: the statements their callers take

`lean_pcs_tree` hands `lean_pcs_queries` three runs of the buffers above it, each at its honest final
content: the cap's leaves, their flags and what the rows fold by. Everything else the call reads
or writes is the level's (the tables, the query records), a layout `Lq` that `lean_pcs_tree` passes
through with the two words it got.

* `QueriesPlacedW`: `lean_pcs_queries`' placed lemma in that form.
* `TreePlacedW`: `lean_pcs_tree`'s placed lemma on the same `Lq` and the level's fold challenges, what
  a level's placed lemma takes of its tree (`lean_pcs_tree_placedW` proves it from `QueriesPlacedW`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open _root_.LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-- **What the tree's placed lemma takes of `lean_pcs_queries`** at level `i` of `2^n` words, on the
phase `openings` and the fold challenges `alphas`: on any layout that holds `Lq`, what the call
reads and writes of the level's memory, and the cap's leaves at `capE`, their flags at `flagsE` and
what its rows fold by at `eqwE`, the call on those three runs, the query records `queries`, the
tables `tabs` and the level's count of queries is complete, placed, by a tree of the leaf of its
arm at that count that pops the queries' pushes and is exact at every node. -/
def QueriesPlacedW (cert : FnId → V → ℕ) (n i : ℕ) (openings : List Opening) (alphas : List E)
    (queries tabs : E)
    (Lq : Main.Layout) : Prop :=
  ∀ (capE flagsE eqwE : ℕ) (Lin : Main.Layout), (∀ e ∈ Lq, e ∈ Lin) →
    (capE, capLeafCells (levelDepth n i) (levelCapDepth n i)
      ((Prover.leanPcsOpenedQueries openings).map (·.1))) ∈ Lin →
    (flagsE, capLeafFlags (levelDepth n i) (levelCapDepth n i)
      ((Prover.leanPcsOpenedQueries openings).map (·.1))) ∈ Lin →
    (eqwE, foldTabW (levelBase i) alphas) ∈ Lin →
    PlacedAt cert (queriesFn i (levelWindows n i)) Lin
      [ptr capE, ptr flagsE, ptr eqwE, queries, tabs, gen ^ levelQueries n i] (Returns [0])
      (armShp (if i = 0 then leanPcsQueriesArms0 else leanPcsQueriesArms) (levelWindows n i - 1)
        [(5, levelQueries n i)])
      (queryPushes (levelDepth n i) openings)

/-- **What a level's placed lemma takes of `lean_pcs_tree`** at level `i` of `2^n` words, on the phase
`openings`, the fold challenges `alphas` and the tree's root `root`: on any layout that holds `Lq`,
what `lean_pcs_queries` reads and writes of the level's memory, and the challenges at `ptE`, the call on
the query records `queries`, the challenges, the tables `tabs` and the level's counts
(`treeShapeArgs`) is complete, placed, returning the root's cells, by a tree of the level's tree's
shape that pops the level's pushes and is exact at every node. -/
def TreePlacedW (cert : FnId → V → ℕ) (n i : ℕ) (openings : List Opening) (alphas : List E)
    (root : Digest320)
    (queries tabs : E) (Lq : Main.Layout) : Prop :=
  ∀ (ptE : ℕ) (Lin : Main.Layout), (∀ e ∈ Lq, e ∈ Lin) → (ptE, alphas) ∈ Lin →
    PlacedAt cert (treeFn i) Lin ([queries, ptr ptE, tabs] ++ treeShapeArgs n i)
      (Returns (digestOdd root)) (treeShp n i)
      (Prover.leanPcsLevelHints openings)

end
end LeanVM.Guest.B1.LeanPcs
