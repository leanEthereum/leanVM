/-
  LeanVM.Guest.B1.LeanPcs.PathSlots

  The paths of a leanPCS level's queries, each query's walk index read off its mark.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Paths
public import LeanVM.Guest.B1.Main.Interface

/-!
# A query's walk index, off its mark

`lean_pcs_queries` marks each query's record with `g^j`, `j` the place of its path in the walk.
**`pathsOut_of_queries_marks`**: the level's paths (`PathsOut`) with the slot of query `s` the
exponent of its mark, the cell `qMark + s` read by a logarithm exact below the level's query count,
as the witness of an opening proof reads it (`leanPcsPhaseOf`, by `idxLog`).
-/

@[expose] public section

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

/-- **The level's paths from `lean_pcs_queries`, each query's walk index the exponent of its mark**, of
a level of fewer than `2^34` queries, the mark read by a logarithm `lg` exact below the query
count. -/
theorem pathsOut_of_queries_marks {base folds w cd n : ℕ} {rd : Reader} {ws : List Walked}
    {leaves reached eqw queries tabs nG : E} {rets : List E}
    (hm : MeaningLeanPcsQueries base folds w cd n rd ws [leaves, reached, eqw, queries, tabs, nG] rets)
    {root : Digest320} {capK : ℕ → ℕ → Digest320} {flagK : ℕ → ℕ → Prop}
    (hcap : CapOk treeHash root (qw * w) (qw * w + cd) capK flagK)
    (hleaf : ∀ i, capLeafFlag rd reached (qw * w) i →
      flagK (qw * w) i ∧ capK (qw * w) i = capLeafAt rd leaves (qw * w) i)
    (hd : qw * w + cd ≤ 64) (hn : n < 2 ^ 34) {lg : E → ℕ} (hlg : ∀ e < n, lg (gen ^ e) = e)
    {positions : List ℕ} (hpl : positions.length = n) (hp64 : ∀ q ∈ positions, q < 2 ^ 64)
    (hpos : ∀ j (hj : j < positions.length), LoadHolds rd queries j (eOfNat positions[j]))
    {alphas : List E} (hal : alphas.length = folds) (hE : FoldTabAt rd base eqw alphas) :
    PathsOut rd queries base alphas (qw * w) (qw * w + cd) (rowLen base folds) capK flagK positions
      ws ((List.range n).map fun s ↦ lg (memRead rd queries (qMark + s))) := by
  obtain ⟨sl, hmark, h⟩ := pathsOut_of_queries_idx hm hcap hleaf hd
    (lt_trans hn (by decide)) hpl hp64 hpos hal hE
  have e : ((List.range n).map fun s ↦ lg (memRead rd queries (qMark + s))) =
      (List.range n).map sl.idxOf :=
    List.map_congr_left fun s hs ↦ by
      obtain ⟨hlt, hl⟩ := hmark s (List.mem_range.mp hs)
      rw [memRead_of_load hl, hlg _ hlt]
  rw [e]
  exact h

end LeanVM.Guest.B1.LeanPcs

end
