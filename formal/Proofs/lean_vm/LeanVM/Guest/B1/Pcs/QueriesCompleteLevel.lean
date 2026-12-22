/-
  LeanVM.Guest.B1.Pcs.QueriesCompleteLevel

  `pcs_queries` at a level of an opening, conversely, its leaves' calls from their rows.
-/

module

public import LeanVM.Guest.B1.Pcs.QueriesComplete
public import LeanVM.Guest.B1.Pcs.LeafPlaced
import LeanVM.Guest.B1.Pcs.QueriesSound

/-!
# `pcs_queries` at a level, conversely

`pcsQueries_rel_level`: the function of level `i` at `w` windows holds on a level's record chain
(`ChainHeld`) and its queries' records (`SlotHeld`), each path's fold its row's against the eq
table's words (`leafFoldW`), from the paths' calls alone: a leaf's call holds on its row
(`pcs_leaf_rel`), where the memory holds the run of the leaf's frame (`leafRunW`) behind the
pointer the path's record holds.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

variable {rd : Reader} {w cd n κ : ℕ} {cap flags eqw queries tabs links : E}

/-- **`pcs_queries` holds at level `i` of an opening**, at `w` windows, for `n ≥ 1` queries walked
as the paths `ws`, of rows `rows`: on a memory defined below `2^κ` holding the eq table's words
`tw`, the record chain, each path's query with the fold of its row, and behind the leaf's pointer
of each path's record the run of the leaf's frame (`leafRunW`); from the paths' calls. -/
theorem pcsQueries_rel_level (i : ℕ) (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (hlow : LowDef κ rd)
    (hn : n ≤ 2 ^ κ) (hwκ : 3 + qw * w ≤ 2 ^ κ) (hn0 : 0 < n) {ws : List Walked}
    {folds : List E} (hlen : ws.length = n) (hchain : ChainHeld rd w cd links ws folds)
    (hties : ∀ j (hj : j < ws.length), ws[j].tie.code < 3 + qw * w) {slots : ℕ → ℕ}
    (hslots : ∀ j < n, SlotHeld rd n queries links j (slots j) (folds.getD j 0))
    {rows : ℕ → List K} {tw : List E}
    (hrows : ∀ j < n, (rows j).length = rowLen (levelBase i) (levelFolds i))
    (htw : tw.length = 2 ^ levelFolds i) (heqw : WordsAt rd eqw tw)
    (hfolds : ∀ j < n, folds.getD j 0 = leafFoldW i (rows j) tw)
    (hruns : ∀ j < n, ∀ leaf, LoadHolds rd (pathRecPtr links j) recLeaf leaf →
      ReadsAt rd leaf (leafRunW i (rows j)))
    (hpath : ∀ j (hj : j < ws.length), ∀ leaf, LoadHolds rd (pathRecPtr links j) recLeaf leaf →
      coreProgram.Rel rd (pcsPathName ws[j].tie.code w)
        [leaf, pathRecPtr links j, links * gen ^ (pcsRec * j), links, gen ^ j, tabs, cap, flags]
        [0]) :
    coreProgram.Rel rd (queriesFn i w) [cap, flags, eqw, queries, tabs, gen ^ n] [0] := by
  have hb : levelBase i ≤ 1 := by unfold levelBase; split <;> omega
  rw [(queriesFn_eq i hw1 hw4).1]
  refine pcsQueries_rel hb hw1 hw4 hlow hn hwκ hn0 hlen hchain hties hslots
    (fun j hj leaf hl ↦ ?_) hpath
  rw [leafFn_eq]
  have hrun := hruns j hj leaf hl
  have hK : IsInK leaf := (hrun 0 (by simp [leafRunW])).1
  refine pcs_leaf_rel i (hrows j hj) htw heqw (loadHolds_query ?_) (leafAddr_of_readsAt hrun hK)
  rw [← hfolds j hj]
  exact (hslots j hj).fold

end

end LeanVM.Guest.B1.Pcs
