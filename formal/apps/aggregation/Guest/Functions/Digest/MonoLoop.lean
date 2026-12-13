/-
  Guest.Functions.Digest.MonoLoop

  The function level for `child_claim_list_mono_loop0` and `_loop1`: a gap walk's frames.
-/

module

public import Guest.Functions.Digest.MonoLoopRef
public import Guest.Functions.Common.Basic
public import Guest.Data.NameStrings
public import Guest.CoreData
import Guest.Functions.Common.Find
import Guest.Word
import Guest.Value.Bits
meta import Guest.Ref.Elab
meta import Guest.Functions.Digest.MonoLoopRef

/-!
# `child_claim_list_mono`'s loops, linked

`child_claim_list_mono_loop0` walks the frames of `CLAIM_BIG` claims, and
`child_claim_list_mono_loop1` those of `CLAIM_GROUP` claims after them: `mlpBig`, `mlpGroup`,
`mlpRef` at those sizes, their blocks and the walk's step constants (`cBig_eq`, ...: `g^G` and
`g^(CLAIM_CELLS G)`). Each is linked (`mlp_linked0`, `mlp_linked1`: one kernel evaluation of the link check, calls included, against a map computed at elaboration).
Unfolded one level under any call relation (`Map.checkC_semC_iff`, `mlpRef_semC`), the loop from
`g^k` holds exactly when it ends at `n = g^m` and every frame `g^j`, `k ≤ j < m`, holds
(`loop_iff`).
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for MlName

/-- `mlp_map% f big`: the map of the core function `f` and `mlpBig` (`big = 1`) or `mlpGroup`, as a
literal. -/
syntax (name := mlpMapStx) "mlp_map% " ident num : term

open Lean Elab Term in
def elabMlpMap : TermElab := fun stx _ => do
  let f := stx[1].getId
  let big := stx[2].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn f.toString) "core"
  let r := if big = 1 then
      mlpRef claimBig bigBlocks (word 83200 0) (word 91273758758513335 0) 0 (fun _ _ _ => True)
    else mlpRef claimGroup groupBlocks (word 131072 0) (word 56623104 0) 0 (fun _ _ _ => True)
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) r)

end

attribute [local term_elab mlpMapStx] elabMlpMap

open LeanVM.Parameters Common.Parameters LeanVM.Semantics
open Common.Parameters (gen eOfNat)
open LeanVM.Guest.Value (gen_pow_eq_ofK)

@[expose] public section

/-- A big frame's step constants: `g^CLAIM_BIG`, `g^(CLAIM_CELLS CLAIM_BIG)`. -/
abbrev cBig : E := word 83200 0
/-- See `cBig`. -/
abbrev eBig : E := word 91273758758513335 0
/-- A group frame's step constants: `g^CLAIM_GROUP`, `g^(CLAIM_CELLS CLAIM_GROUP)`. -/
abbrev cGroup : E := word 131072 0
/-- See `cGroup`. -/
abbrev eGroup : E := word 56623104 0

/-- The big frames' loop body, `CLAIM_BIG` claims in `bigBlocks` blocks. -/
abbrev mlpBig (self : FnId) (R : Reader → List E → List E → Prop) : Func MlName :=
  mlpRef claimBig bigBlocks cBig eBig self R

/-- The group frames' loop body, `CLAIM_GROUP` claims in `groupBlocks` blocks. -/
abbrev mlpGroup (self : FnId) (R : Reader → List E → List E → Prop) : Func MlName :=
  mlpRef claimGroup groupBlocks cGroup eGroup self R

/-! ## The step constants -/

theorem cGroup_eq : cGroup = gen ^ claimGroup := word_two_pow (a := 17) (by decide)

set_option maxRecDepth 100000 in
theorem eGroup_eq : eGroup = gen ^ (claimCells * claimGroup) := by
  rw [eGroup, word_eOfNat, gen_pow_eq_ofK, eOfNat,
    ← gpowK_eq (by simp only [u128Bound, claimGroup, claimCells]; omega)]
  congr 1

set_option maxRecDepth 100000 in
theorem cBig_eq : cBig = gen ^ claimBig := by
  rw [cBig, word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by simp only [u128Bound, claimBig]; omega)]
  congr 1

set_option maxRecDepth 100000 in
theorem eBig_eq : eBig = gen ^ (claimCells * claimBig) := by
  rw [eBig, word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by simp only [u128Bound, claimBig, claimCells]; omega)]
  congr 1

/-! ## The links -/

/-- `child_claim_list_mono_loop0`'s map, computed at elaboration. -/
noncomputable def mlpMap0 : Map MlName := mlp_map% child_claim_list_mono_loop0 1

/-- **`child_claim_list_mono_loop0`'s core function is linked to `mlpBig`.** -/
theorem mlp_linked0 : mlpMap0.checkC Fn.«child_claim_list_mono_loop0».core
    (mlpBig fn_idx% «child_claim_list_mono_loop0» fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_mono_loop0») =
      true := by
  decide +kernel

/-- `child_claim_list_mono_loop1`'s map, computed at elaboration. -/
noncomputable def mlpMap1 : Map MlName := mlp_map% child_claim_list_mono_loop1 0

/-- **`child_claim_list_mono_loop1`'s core function is linked to `mlpGroup`.** -/
theorem mlp_linked1 : mlpMap1.checkC Fn.«child_claim_list_mono_loop1».core
    (mlpGroup fn_idx% «child_claim_list_mono_loop1» fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_mono_loop1») =
      true := by
  decide +kernel

/-! ## The loops -/

/-- **`child_claim_list_mono_loop0` from `g^k`**: the loop ends at `n = g^m`, the first `m > k` it
reaches, and every big frame `g^j`, `k ≤ j < m`, holds. -/
theorem child_claim_list_mono_loop0_iff (rd : Reader) (k : ℕ) (n c m : E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_loop0» [gen ^ k, n, c, m] [] ↔
      ∃ M, k < M ∧ n = gen ^ M ∧ (∀ j, k < j → j < M → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < M → MonoFrameM claimBig bigBlocks cBig eBig rd c m (gen ^ j) :=
  loop_iff (fun d x => (relN_succ_iff (coreProgram_find?_at (j := idx% «child_claim_list_mono_loop0») rfl)
    d _ _).trans ((Map.checkC_semC_iff mlp_linked0 _ _).trans (mlpRef_semC _ _ _ _ _ _ x n c m))) k

/-- **`child_claim_list_mono_loop1` from `g^k`**: as `child_claim_list_mono_loop0_iff`, group frames. -/
theorem child_claim_list_mono_loop1_iff (rd : Reader) (k : ℕ) (n c m : E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_loop1» [gen ^ k, n, c, m] [] ↔
      ∃ M, k < M ∧ n = gen ^ M ∧ (∀ j, k < j → j < M → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < M → MonoFrameM claimGroup groupBlocks cGroup eGroup rd c m (gen ^ j) :=
  loop_iff (fun d x => (relN_succ_iff (coreProgram_find?_at (j := idx% «child_claim_list_mono_loop1») rfl)
    d _ _).trans ((Map.checkC_semC_iff mlp_linked1 _ _).trans (mlpRef_semC _ _ _ _ _ _ x n c m))) k

end
end LeanVM.Guest.Functions.Digest
