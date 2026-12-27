/-
  LeanVM.Guest.B1.LeanPcs.Tail

  B1 for `lean_pcs_shake_tail`: the last block of a hash, at every specialization.
-/

module

public import LeanVM.Guest.B1.LeanPcs.TailRef
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Family
import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.LeanPcs.TailRef

/-!
# The tails, linked

`lean_pcs_shake_tail__L{sel}`, `sel = j + 9 odd < LEAN_PCS_TAILS`, is linked to `stailRef j odd`
(`stail_linked`: one kernel evaluation of the specializations' link checks, each against a map
computed when this module is elaborated).

* `stailFns`: the specializations, by `sel`; `stailMaps`: their maps.
* **`lean_pcs_shake_tail_iff`**: from a record holding `S`, a specialization's core relation is `STailM`
  at its `sel`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for TlName

/-- `st_map% sel`: the map of `lean_pcs_shake_tail__L{sel}`'s core function and `stailRef`, as a
literal. -/
syntax (name := stMapStx) "st_map% " num : term

open Lean Elab Term in
def elabStMap : TermElab := fun stx _ => do
  let s := stx[1].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn s!"lean_pcs_shake_tail__L{s}") "core"
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) (stailRef (s % 9) (decide (9 ≤ s))))

end

attribute [local term_elab stMapStx] elabStMap

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.B1 LeanVM.Guest.B1.Digest
open LeanVM.Protocol

@[expose] public section

/-- **`lean_pcs_shake_tail`'s specializations**, by `sel`. -/
def stailFns : List FnId :=
  [fn_idx% «lean_pcs_shake_tail__L0», fn_idx% «lean_pcs_shake_tail__L1», fn_idx% «lean_pcs_shake_tail__L2»,
    fn_idx% «lean_pcs_shake_tail__L3», fn_idx% «lean_pcs_shake_tail__L4», fn_idx% «lean_pcs_shake_tail__L5»,
    fn_idx% «lean_pcs_shake_tail__L6», fn_idx% «lean_pcs_shake_tail__L7», fn_idx% «lean_pcs_shake_tail__L8»,
    fn_idx% «lean_pcs_shake_tail__L9», fn_idx% «lean_pcs_shake_tail__L10», fn_idx% «lean_pcs_shake_tail__L11»,
    fn_idx% «lean_pcs_shake_tail__L12», fn_idx% «lean_pcs_shake_tail__L13», fn_idx% «lean_pcs_shake_tail__L14»,
    fn_idx% «lean_pcs_shake_tail__L15», fn_idx% «lean_pcs_shake_tail__L16», fn_idx% «lean_pcs_shake_tail__L17»]

/-- The maps of `lean_pcs_shake_tail`'s specializations, computed at elaboration. -/
noncomputable def stailMaps : List (Map TlName) :=
  [st_map% 0, st_map% 1, st_map% 2, st_map% 3, st_map% 4, st_map% 5,
    st_map% 6, st_map% 7, st_map% 8, st_map% 9, st_map% 10, st_map% 11,
    st_map% 12, st_map% 13, st_map% 14, st_map% 15, st_map% 16, st_map% 17]

/-- **Every `lean_pcs_shake_tail__L{sel}` is linked to `stailRef`** at its `sel`. -/
private theorem stail_linked :
    coreRunB (idxs% «lean_pcs_shake_tail__L» 0 18) (stailFns.getD · 0)
      (fun s fn ↦ (stailMaps.getD s ⟨[]⟩).check fn (stailRef (tailJ s) (tailOdd s))) = true := by
  decide +kernel

/-- **`lean_pcs_shake_tail`'s core IR is its meaning**, at every specialization, from a record holding
`S`. -/
theorem lean_pcs_shake_tail_iff {s : ℕ} (hs : s < leanPcsTails) {rd : Reader} {st blk pad : E}
    {S : KeccakState} (hS : RecState rd st S) (rets : List E) :
    coreProgram.Rel rd (stailFns.getD s 0) [st, blk, pad] rets ↔
      STailM (tailJ s) (tailOdd s) rd S blk pad rets := by
  obtain ⟨fn, hf, hl⟩ := coreRunB_find stail_linked hs
  exact ((rel_iff_sem hf _ _).trans (Map.check_sem_iff hl _ _)).trans
    (stailRef_sem (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) _ hS rets)

end
end LeanVM.Guest.B1.LeanPcs
