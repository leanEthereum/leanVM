/-
  LeanVM.Guest.B1.Pcs.QueriesRel

  `pcs_queries` on the relation, conversely, from the honest memory alone.
-/

module

public import LeanVM.Guest.B1.Pcs.PathComplete
public import LeanVM.Guest.B1.Pcs.QueriesCompleteLevel

/-!
# `pcs_queries`, conversely

**`pcsQueries_rel_honest`**: at level `i` of an opening, of `w` windows below a cap of depth
`cd`, `pcs_queries` holds of `n ≥ 1` queries walked as the paths `ws`, on a memory that holds the
record chain, the runs of each path's own call, the split tables, the cap leaf's node of each path
that reaches the cap, each path's query with the fold of its row, the eq table's words and the run
of each leaf's frame; where the walked paths pass the guest's checks and a path at the position of
the path before has its fold.

It is `pcsQueries_rel_level` with each path's call given by `pcsPath_rel`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

variable {rd : Reader}

/-- A walked path's tie's number is below `3 + QW · w`, of `w` windows below the cap. -/
theorem tieCode_lt {capf : ℕ → ℕ → Digest320} {flagf : ℕ → ℕ → Prop} {w height j : ℕ}
    {ws : List Walked} {p : Walked} (hok : p.Ok treeHash capf flagf (qw * w) height ws j) :
    p.tie.code < 3 + qw * w := by
  have hT := hok.tie
  rcases ht : p.tie with _ | _ | _ | d
  · show 0 < 3 + qw * w
    omega
  · show 1 < 3 + qw * w
    omega
  · show 2 < 3 + qw * w
    omega
  · rw [ht] at hT
    obtain ⟨hd, -⟩ := hT
    show d + 3 < 3 + qw * w
    omega

/-- **`pcs_queries` holds of an honest level's walk**, on a memory defined below `2^κ`, `8 ≤ κ`,
of at most `2^κ` queries. -/
theorem pcsQueries_rel_honest (i : ℕ) {κ w cd n : ℕ} (hκ : 8 ≤ κ) (hlow : LowDef κ rd)
    (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (hcd : cd ≤ 8) (hn : n ≤ 2 ^ κ) (hn0 : 0 < n)
    {cap flags eqw queries tabs links : E} {ws : List Walked} {folds : List E}
    (hlen : ws.length = n) (hchain : ChainHeld rd w cd links ws folds)
    {capf : ℕ → ℕ → Digest320}
    (hwalk : WalkOk treeHash capf (capLeafFlag rd flags) (qw * w) (qw * w + cd) ws)
    (hown : ∀ (j : ℕ) (p : Walked), ws[j]? = some p → OwnRunsHeld rd (pathRecPtr links j) p)
    (hsplit : SplitTabs rd tabs)
    (hcapN : ∀ (j : ℕ) (p : Walked), ws[j]? = some p → p.tie.code < 2 →
      NodeAt rd (cap * gen ^ (3 * (p.leafIndex / 2 ^ (qw * w)))) (p.nodes.getD (qw * w) default))
    (hsame : ∀ (j : ℕ) (p : Walked), ws[j]? = some p → p.tie = .same →
      ∃ k, j = k + 1 ∧ folds.getD j 0 = folds.getD k 0)
    {slots : ℕ → ℕ} (hslots : ∀ j < n, SlotHeld rd n queries links j (slots j) (folds.getD j 0))
    {rows : ℕ → List K} {tw : List E}
    (hrows : ∀ j < n, (rows j).length = rowLen (levelBase i) (levelFolds i))
    (htw : tw.length = 2 ^ levelFolds i) (heqw : WordsAt rd eqw tw)
    (hfolds : ∀ j < n, folds.getD j 0 = leafFoldW i (rows j) tw)
    (hruns : ∀ j < n, ∀ leaf, LoadHolds rd (pathRecPtr links j) recLeaf leaf →
      ReadsAt rd leaf (leafRunW i (rows j))) :
    coreProgram.Rel rd (queriesFn i w) [cap, flags, eqw, queries, tabs, gen ^ n] [0] := by
  have h8 : 2 ^ 8 ≤ 2 ^ κ := Nat.pow_le_pow_right (by decide) hκ
  have hwκ : 3 + qw * w ≤ 2 ^ κ := by
    rw [qw_eq]
    omega
  refine pcsQueries_rel_level i hw1 hw4 hlow hn hwκ hn0 hlen hchain
    (fun j hj ↦ tieCode_lt (hwalk j ws[j] (List.getElem?_eq_getElem hj))) hslots hrows htw heqw
    hfolds hruns fun j hj leaf hl ↦ ?_
  have hp : ws[j]? = some ws[j] := List.getElem?_eq_getElem hj
  exact pcsPath_rel hκ hlow hw1 hw4 hcd (by omega) hp hchain hwalk (hown j _ hp) hl hsplit
    (hcapN j _ hp) (hsame j _ hp)

end

end LeanVM.Guest.B1.Pcs
