/-
  Guest.Functions.Da.DvAtP

  `da_verify` placed on a witness by trees that pop the honest hints: its blobs' cell loops by trees whose cell checks
  hold the witness's symbols (`cellL_completeAtTB`), so every valid instance of the tree pops the blob count, the challenge
  and the cells' symbols blob by blob.

  `da_verify` checks Benedikt Wagner's LeanDA witnesses (`Da.MatrixWitness.Opens`), as ported here.
-/

module

public import Guest.Functions.Da.DaPops
public import Guest.Data.NameStrings

/-!
# `da_verify`, popping its hints

`daPopsW z w`: the check's entries on a witness; `da_verify_completeAtTBP`: `da_verify` complete within `dvB` by
trees of its honest shape whose valid instances pop them.
-/

namespace LeanVM.Guest.Functions.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open Common.Parameters
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Digest
open Common.KeccakHash
open Common.KeccakHash (digestCells)
open LeanVM.Guest.Functions (CompleteAtDTB Returns)

@[expose] public section

/-- The check's entries on a witness `w`, its challenge `z`: its blob count, its challenge, its blobs' cells. -/
def daPopsW (z : E) (w : LeanVM.Da.MatrixWitness) : List Pop :=
  ("da_n_blobs", [gen ^ w.rows.length]) :: ("da_challenge", [z]) :: daSymPops w

variable {fs SB SK : FnId → ℕ} (cert : FnId → V → ℕ)

/-- **`da_verify` is complete, placed, on a witness opening `(root, z)`, by a tree of its honest shape whose valid
instances pop its hints**, within `dvB`. -/
theorem da_verify_completeAtTBP (hrf : Lift.RunsFit fs cert) {w : LeanVM.Da.MatrixWitness}
    {root : Common.Digest256} {z : E} (hw : w.Opens root z) (hS : DvStaticB fs SB SK)
    {Lin : Functions.Main.Layout} {tb : ℕ} (hbt : ∀ rd, Functions.Main.MemL rd Lin → CountWords rd (gen ^ tb))
    (hbr : ∀ v ≤ LeanDa.maxRows, Functions.Main.RegionL Lin (tb + v)) :
    CompleteAtDTB fs cert 16 fn_idx% «da_verify» Lin [gen ^ tb]
      (Returns (digestCells root ++ [z]))
      (fun t => dvNH w.rows.length (wLog w) t ∧ ∀ (rd : Reader) (args rets : List E),
        t.Valid coreProgram rd args rets → t.pops coreProgram rd = daPopsW z w)
      (dvB fs SB SK w.rows.length (wLog w)) := by
  have hr1 := hw.1
  have hr : w.rows.length ≤ 1024 := le_trans hw.2.1 (by decide)
  have hL : 2 ^ wLog w = LeanDa.maxRows := rfl
  have hsl := wSyms_len hw
  rw [opens_eq hw]
  refine (dv_completeAtB_z fs cert hrf hS hr1 hw.2.1 hL hsl (wDot hw) hbt hbr).mono le_rfl
    fun t ht => ⟨dvNH_of_zC ht, fun rd args rets hv => ?_⟩
  obtain ⟨k3, args3, v3, t3, e⟩ := dv_pops hr1 hr ht hv
  rw [e, blobL_pops (fun j tc args' rets' _ htc hv' => blob_pops (hsl j) htc hv') _ 0 k3 args3 [] (by omega) t3 v3,
    daPopsW, daSymPops, List.range_eq_range']

end
end LeanVM.Guest.Functions.Da
