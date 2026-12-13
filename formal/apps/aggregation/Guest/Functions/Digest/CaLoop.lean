/-
  Guest.Functions.Digest.CaLoop

  The function level for `child_claim_list_any_loop0` and `_loop1`: a child's claim list's frames, read at hinted
  indices.
-/

module

public import Guest.Functions.Digest.CaLoopRef
public import Guest.Functions.Common.Basic
public import Guest.Data.NameStrings
public import Guest.CoreData
import Guest.Functions.Common.Find
meta import Guest.Ref.Elab
meta import Guest.Functions.Digest.CaLoopRef

/-!
# `child_claim_list_any`'s loops, linked

`child_claim_list_any_loop0` reads the frames of `CLAIM_BIG` claims, and `child_claim_list_any_loop1`
those of `CLAIM_GROUP` claims after them: `caBig`, `caGroup`, `caRef` at those sizes and their whole
blocks. Each is linked (`ca_linked0`, `ca_linked1`: one kernel evaluation of the link check, calls included, against a map
computed at elaboration). Unfolded one level under any call relation (`Map.checkC_semC_iff`,
`caRef_semC`), the loop from `g^k` holds exactly when it ends at `n = g^m` and every frame `g^j`,
`k ≤ j < m`, holds (`loop_iff`).
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for CaName

/-- `ca_map% f big`: the map of the core function `f` and `caRef` at a big frame (`big = 1`) or a
group frame, as a literal. -/
syntax (name := caMapStx) "ca_map% " ident num : term

open Lean Elab Term in
def elabCaMap : TermElab := fun stx _ => do
  let f := stx[1].getId
  let big := stx[2].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn f.toString) "core"
  let r := if big = 1 then caRef claimBig bigBlocks 0 (fun _ _ _ => True)
    else caRef claimGroup groupBlocks 0 (fun _ _ _ => True)
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) r)

end

attribute [local term_elab caMapStx] elabCaMap

open LeanVM.Parameters Common.Parameters LeanVM.Semantics
open Common.Parameters (gen)

@[expose] public section

/-- The big frames' loop body, `CLAIM_BIG` claims in `bigBlocks` blocks. -/
abbrev caBig (self : FnId) (R : Reader → List E → List E → Prop) : Func CaName :=
  caRef claimBig bigBlocks self R

/-- The group frames' loop body, `CLAIM_GROUP` claims in `groupBlocks` blocks. -/
abbrev caGroup (self : FnId) (R : Reader → List E → List E → Prop) : Func CaName :=
  caRef claimGroup groupBlocks self R

/-- `child_claim_list_any_loop0`'s map, computed at elaboration. -/
noncomputable def caMap0 : Map CaName := ca_map% child_claim_list_any_loop0 1

/-- **`child_claim_list_any_loop0`'s core function is linked to `caBig`.** -/
theorem ca_linked0 : caMap0.checkC Fn.«child_claim_list_any_loop0».core
    (caBig fn_idx% «child_claim_list_any_loop0»
      fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_any_loop0») = true := by
  decide +kernel

/-- `child_claim_list_any_loop1`'s map, computed at elaboration. -/
noncomputable def caMap1 : Map CaName := ca_map% child_claim_list_any_loop1 0

/-- **`child_claim_list_any_loop1`'s core function is linked to `caGroup`.** -/
theorem ca_linked1 : caMap1.checkC Fn.«child_claim_list_any_loop1».core
    (caGroup fn_idx% «child_claim_list_any_loop1»
      fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_any_loop1») = true := by
  decide +kernel

/-- **`child_claim_list_any_loop0` from `g^k`**: the loop ends at `n = g^m`, the first `m > k` it
reaches, and every big frame `g^j`, `k ≤ j < m`, holds. -/
theorem child_claim_list_any_loop0_iff (rd : Reader) (k : ℕ) (n e r b l c : E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_any_loop0» [gen ^ k, n, e, r, b, l, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → CaFrameM claimBig bigBlocks rd c e r b l (gen ^ j) :=
  loop_iff (fun d x => (relN_succ_iff (coreProgram_find?_at (j := idx% «child_claim_list_any_loop0») rfl)
    d _ _).trans ((Map.checkC_semC_iff ca_linked0 _ _).trans
      (caRef_semC _ _ (by decide) _ _ x n e r b l c))) k

/-- **`child_claim_list_any_loop1` from `g^k`**: as `child_claim_list_any_loop0_iff`, group frames. -/
theorem child_claim_list_any_loop1_iff (rd : Reader) (k : ℕ) (n e r b l c : E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_any_loop1» [gen ^ k, n, e, r, b, l, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → CaFrameM claimGroup groupBlocks rd c e r b l (gen ^ j) :=
  loop_iff (fun d x => (relN_succ_iff (coreProgram_find?_at (j := idx% «child_claim_list_any_loop1») rfl)
    d _ _).trans ((Map.checkC_semC_iff ca_linked1 _ _).trans
      (caRef_semC _ _ (by decide) _ _ x n e r b l c))) k

end
end LeanVM.Guest.Functions.Digest
