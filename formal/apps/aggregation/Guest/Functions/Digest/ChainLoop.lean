/-
  Guest.Functions.Digest.ChainLoop

  The function level for `claim_list_chain_loop0` and `_loop1`: a claim list's frames.
-/

module

public import Guest.Functions.Digest.ChainLoopRef
public import Guest.Functions.Common.Basic
public import Guest.Data.NameStrings
public import Guest.CoreData
import Guest.Functions.Common.Find
meta import Guest.Ref.Elab
meta import Guest.Functions.Digest.ChainLoopRef

/-!
# `claim_list_chain`'s loops, linked

`claim_list_chain_loop0` hashes the frames of `CLAIM_BIG` claims, and `claim_list_chain_loop1` those
of `CLAIM_GROUP` claims after them: `lpBig`, `lpGroup`, `lpRef` at those sizes and their whole
blocks. Each is linked (`lp_linked0`, `lp_linked1`: one kernel evaluation of the link check, calls
included, against a map computed at elaboration). Unfolded one level under any call relation
(`Map.checkC_semC_iff`, `lpRef_semC`), the loop from `g^k` holds exactly when it ends at `n = g^m`
and every frame `g^j`, `k ≤ j < m`, holds (`loop_iff`).
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for LpName

/-- `lp_map% f big`: the map of the core function `f` and `lpRef` at a big frame (`big = 1`) or a
group frame, as a literal. -/
syntax (name := lpMapStx) "lp_map% " ident num : term

open Lean Elab Term in
def elabLpMap : TermElab := fun stx _ => do
  let f := stx[1].getId
  let big := stx[2].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn f.toString) "core"
  let r := if big = 1 then lpRef claimBig bigBlocks 0 (fun _ _ _ => True)
    else lpRef claimGroup groupBlocks 0 (fun _ _ _ => True)
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) r)

end

attribute [local term_elab lpMapStx] elabLpMap

open LeanVM.Parameters Common.Parameters LeanVM.Semantics
open Common.Parameters (gen)

@[expose] public section

/-- The big frames' loop body, `CLAIM_BIG` claims in `bigBlocks` blocks. -/
abbrev lpBig (self : FnId) (R : Reader → List E → List E → Prop) : Func LpName :=
  lpRef claimBig bigBlocks self R

/-- The group frames' loop body, `CLAIM_GROUP` claims in `groupBlocks` blocks. -/
abbrev lpGroup (self : FnId) (R : Reader → List E → List E → Prop) : Func LpName :=
  lpRef claimGroup groupBlocks self R

/-- `claim_list_chain_loop0`'s map, computed at elaboration. -/
noncomputable def lpMap0 : Map LpName := lp_map% claim_list_chain_loop0 1

/-- **`claim_list_chain_loop0`'s core function is linked to `lpBig`.** -/
theorem lp_linked0 : lpMap0.checkC Fn.«claim_list_chain_loop0».core
    (lpBig fn_idx% «claim_list_chain_loop0» fun rd => coreProgram.Rel rd fn_idx% «claim_list_chain_loop0») =
      true := by
  decide +kernel

/-- `claim_list_chain_loop1`'s map, computed at elaboration. -/
noncomputable def lpMap1 : Map LpName := lp_map% claim_list_chain_loop1 0

/-- **`claim_list_chain_loop1`'s core function is linked to `lpGroup`.** -/
theorem lp_linked1 : lpMap1.checkC Fn.«claim_list_chain_loop1».core
    (lpGroup fn_idx% «claim_list_chain_loop1» fun rd => coreProgram.Rel rd fn_idx% «claim_list_chain_loop1») =
      true := by
  decide +kernel

/-- **`claim_list_chain_loop0` from `g^k`**: the loop ends at `n = g^m`, the first `m > k` it
reaches, and every big frame `g^j`, `k ≤ j < m`, holds. -/
theorem claim_list_chain_loop0_iff (rd : Reader) (k : ℕ) (n e c : E) :
    coreProgram.Rel rd fn_idx% «claim_list_chain_loop0» [gen ^ k, n, e, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → LoopFrameM claimBig bigBlocks rd c e (gen ^ j) :=
  loop_iff (fun d x => (relN_succ_iff (coreProgram_find?_at (j := idx% «claim_list_chain_loop0») rfl)
    d _ _).trans ((Map.checkC_semC_iff lp_linked0 _ _).trans (lpRef_semC _ _ (by decide) _ _ x n e c))) k

/-- **`claim_list_chain_loop1` from `g^k`**: as `claim_list_chain_loop0_iff`, group frames. -/
theorem claim_list_chain_loop1_iff (rd : Reader) (k : ℕ) (n e c : E) :
    coreProgram.Rel rd fn_idx% «claim_list_chain_loop1» [gen ^ k, n, e, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → LoopFrameM claimGroup groupBlocks rd c e (gen ^ j) :=
  loop_iff (fun d x => (relN_succ_iff (coreProgram_find?_at (j := idx% «claim_list_chain_loop1») rfl)
    d _ _).trans ((Map.checkC_semC_iff lp_linked1 _ _).trans (lpRef_semC _ _ (by decide) _ _ x n e c))) k

end
end LeanVM.Guest.Functions.Digest
