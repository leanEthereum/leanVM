/-
  LeanVM.Guest.B1.Pcs.PathMergeRel

  `pcs_path` on the relation, for a path that parts from the path before below the cap.
-/

module

public import LeanVM.Guest.B1.Pcs.PathMergeComplete2
public import LeanVM.Guest.B1.Pcs.PathReachRel
import LeanVM.Guest.B1.Pcs.PathMerge
import LeanVM.Guest.B1.Pcs.ShakeBody
import LeanVM.Guest.B1.Pcs.ShakeComplete
import LeanVM.Guest.B1.Pcs.SameDigest
import LeanVM.Guest.Value.Bits

/-!
# A merged path, on the relation

* `ppMerge_rel_of`: `pcs_path` at a tie `3 + d` has its call on the relation, at the honest frame
  (`ppMergeVal`), where the memory holds the call's loads and the `shake` calls are on the
  relation; `pcs_same_digest`'s is (`pcs_same_digest_complete`);
* `partRun_node`: the node above the part's levels lies in the part's run;
* **`ppMerge_rel`**: so does it for the `j`-th walked path of a walk that passes the guest's
  checks (`WalkOk`), on a memory that holds the record chain (`ChainHeld`), the runs of the path's
  own call (`OwnRunsHeld`) and the split tables. The tie's check gives the path before and the
  owner, earlier paths from which the position parts at the tie's level; the owner hashes that
  level, so its record holds the run of the parting window and its sibling there, which is the
  path's node (`Walked.TieOk`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

variable {rd : Reader}

/-- **The node above a part's levels lies in the part's run**: for a walked path that hashes `b`
levels of window `v`, `b < QW`, its node there lies `PCS_BLK · b` cells into the run of the part's
call. -/
theorem partRun_node {cap : ℕ → ℕ → Digest320} {flag : ℕ → ℕ → Prop} {depth height j : ℕ}
    {ws : List Walked} {p : Walked} (hok : p.Ok treeHash cap flag depth height ws j) {v b : ℕ}
    (hb : b < qw) (hlen : p.siblings.length = qw * v + b) {run : E}
    (hrun : ReadsAt rd run (shakeRunW (pathWindow p.leafIndex v % 2 ^ b) b
      (p.nodes.getD (qw * v) default) (p.siblings.drop (qw * v)))) :
    NodeAt rd (run * gen ^ (pcsBlk * b)) (p.nodes.getD (qw * v + b) default) := by
  have hb6 : b ≤ 6 := Nat.le_of_lt hb
  have hl : (p.siblings.drop (qw * v)).length = b := by
    rw [List.length_drop, hlen]
    omega
  have h := (runAt_shakeRunW hl hb6 hrun).1 b (le_of_eq hl.symm)
  rw [hok.window_node (v := v) (r := b) (by rw [← hok.siblings, hlen]) hb.le,
    List.take_of_length_le (by rw [hl]; exact hb.le),
    climbNode_low _ _ (le_refl b) (Nat.mod_mod _ _).symm]
  exact h

end

end LeanVM.Guest.B1.Pcs
