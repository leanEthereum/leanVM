/-
  LeanVM.Guest.B1.Pcs.PathComplete

  `pcs_path` on the relation, conversely, at every tie.
-/

module

public import LeanVM.Guest.B1.Pcs.PathReachRel
public import LeanVM.Guest.B1.Pcs.PathMergeRel

/-!
# `pcs_path`, conversely

**`pcsPath_rel`**: the `j`-th walked path `p` of a level of `w` windows below a cap of depth `cd`
has the call of `pcs_path` at its tie's number, on a memory that holds

* the record chain of the walked paths (`ChainHeld`), the path's own record with its leaf pointer
  the call's;
* the runs of the path's own call (`OwnRunsHeld`);
* the split tables;
* under the first tie and the cap tie, the path's node at the cap's leaves in its cap leaf's
  cells;

where the walked paths pass the guest's checks (`WalkOk`) and, under the tie at one position, the
path's fold is the fold of the path before. The cap of `WalkOk` is free: of the cap the checks'
converse reads the flags only.

The three shapes are `ppReach_rel`, `ppSame_rel` (`PathReachRel.lean`) and `ppMerge_rel`
(`PathMergeRel.lean`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

variable {rd : Reader}

/-- **`pcs_path` holds of an honest walked path**, at its tie: on a memory defined below `2^κ`,
`8 ≤ κ`, the path's place `j` at most `2^κ`, of a level of `1 ≤ w ≤ 4` windows below a cap of
depth `cd ≤ 8`. -/
theorem pcsPath_rel {κ w cd j : ℕ} (hκ : 8 ≤ κ) (hlow : LowDef κ rd) (hw1 : 1 ≤ w) (hw4 : w ≤ 4)
    (hcd : cd ≤ 8) (hj : j ≤ 2 ^ κ) {links tabs cap flags leaf : E} {ws : List Walked}
    {folds : List E} {p : Walked} (hp : ws[j]? = some p)
    (hchain : ChainHeld rd w cd links ws folds) {capf : ℕ → ℕ → Digest320}
    (hwalk : WalkOk treeHash capf (capLeafFlag rd flags) (qw * w) (qw * w + cd) ws)
    (hown : OwnRunsHeld rd (pathRecPtr links j) p)
    (hleaf : LoadHolds rd (pathRecPtr links j) recLeaf leaf) (hsplit : SplitTabs rd tabs)
    (hcapN : p.tie.code < 2 → NodeAt rd (cap * gen ^ (3 * (p.leafIndex / 2 ^ (qw * w))))
      (p.nodes.getD (qw * w) default))
    (hsame : p.tie = .same → ∃ k, j = k + 1 ∧ folds.getD j 0 = folds.getD k 0) :
    coreProgram.Rel rd (pcsPathName p.tie.code w)
      [leaf, pathRecPtr links j, links * gen ^ (pcsRec * j), links, gen ^ j, tabs, cap, flags]
      [0] := by
  rcases ht : p.tie with _ | _ | _ | d
  · exact ppReach_rel (c := 0) hκ hlow hw1 hw4 hcd hp hchain hwalk hown hleaf
      (hcapN (by rw [ht]; decide)) (by decide) ht
  · exact ppReach_rel (c := 1) hκ hlow hw1 hw4 hcd hp hchain hwalk hown hleaf
      (hcapN (by rw [ht]; decide)) (by decide) ht
  · exact ppSame_rel hw1 hw4 hp hchain hwalk hleaf ht (hsame ht)
  · show coreProgram.Rel rd (pcsPathName (d + 3) w) _ _
    rw [Nat.add_comm d 3]
    exact ppMerge_rel (by omega) hlow hw1 hw4 hp hchain hwalk hown hleaf hsplit hj ht

end

end LeanVM.Guest.B1.Pcs
