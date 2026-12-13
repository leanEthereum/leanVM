/-
  Guest.Functions.Tables.VerifyTablesComplete.Pops

  What `verify_tables`' honest node pops: its block group order and its round count.
-/

module

public import Guest.Functions.VerifySub.NodePops
public import Guest.Functions.Tables.VerifyTablesComplete.ADefs
import Guest.ValRef
import Guest.Data.ValNames.verify_tables

/-!
# `verify_tables`' pops

`VtPops H rd t`: `t` pops `H`'s block group order (`vtGOrdW`) and its round count `g^n`, the entries `Hints.childHints`
pushes for it. `vtPops_of`: a valid `verify_tables` node does, its group order's pointer at a run of `vtGOrdW` and its
round count `g^n`.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory LeanVM.Protocol.Verifier
open Common.Parameters

@[expose] public section

/-- **`verify_tables`' honest entries**: its block group order, its round count. -/
def VtPops (H : VtHonest) (rd : Reader) (t : Memory.Tree) : Prop :=
  t.pops coreProgram rd = [("block_group_order", vtGOrdW H.lm H.τ), ("zc_tau_max", [gen ^ H.n])]

theorem vtGOrdW_length (lm : ℕ) (τ : ℕ → ℕ) : (vtGOrdW lm τ).length = 24 := by
  rw [vtGOrdW, List.length_map, List.length_range]

/-- **A valid `verify_tables` node pops its honest entries**, its group order's pointer at a run of `vtGOrdW` and its
round count `g^n`. -/
theorem vtPops_of {H : VtHonest} {rd : Reader} {σ : Val} {bufs : List ℕ} {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_tables» σ bufs ks).Valid coreProgram rd args rets)
    (hg : ReadsAt rd (σ (.n (val% «verify_tables» "group_order"))) (vtGOrdW H.lm H.τ))
    (hz : σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ H.n) :
    VtPops H rd (.node fn_idx% «verify_tables» σ bufs ks) := by
  have hl := vtGOrdW_length H.lm H.τ
  rw [VtPops, VerifySub.vt_pops hv, VerifySub.vtPops, VerifySub.heap_words hg (by rw [hl]; decide +kernel),
    List.drop_zero, List.take_of_length_le (by rw [hl]), hz]

end
end LeanVM.Guest.Functions.Tables
