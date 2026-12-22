/-
  LeanVM.Guest.B1.Digest.CaLoop

  B1 for `child_claim_list_any__L{cells}_loop0` and `_loop1`: the frames of a child's list, by hinted indices.
-/

module

public import LeanVM.Guest.B1.Digest.CaLoopRef
public import LeanVM.Guest.B1.Digest.ListFns
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Digest.CaLoopRef

/-!
# `child_claim_list_any`'s loops, linked

At each compiled entry size, `child_claim_list_any__L{cells}_loop0` hashes the frames of `CLAIM_BIG` entries and `_loop1` those
of `CLAIM_GROUP` entries after them: `caBig cells`, `caGroup cells`, `caRef` at those sizes and their
whole blocks. Each is linked (`ca_linked{cells}_0`, `ca_linked{cells}_1`: one kernel evaluation of the link
check, calls included, against a map computed at elaboration). Unfolded one level under any call relation
(`Map.checkC_semC_iff`, `caRef_semC`), a linked loop from `g^k` holds exactly when it ends at `n = g^m` and every
frame `g^j`, `k ≤ j < m`, holds (`anyLoop_iff_of_linked`, by `loop_iff`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for CaName

/-- `ca_map% nc i`: the map of `child_claim_list_any__L{nc}_loop{i}`'s core function and `caBig nc` (`i = 0`) or
`caGroup nc`, as a literal. -/
syntax (name := caMapStx) "ca_map% " num num : term

open Lean Elab Term in
def elabCaMap : TermElab := fun stx _ => do
  let nc := stx[1].isNatLit?.getD 0
  let i := stx[2].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn s!"child_claim_list_any__L{nc}_loop{i}") "core"
  let r := if i = 0 then caRef nc claimBig (bigBlocks nc) 0 (fun _ _ _ => True)
    else caRef nc claimGroup (groupBlocks nc) 0 (fun _ _ _ => True)
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) r)

end

attribute [local term_elab caMapStx] elabCaMap

open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {W : ListFns}

/-- The big frames' loop body, `CLAIM_BIG` entries of `nc` cells in `bigBlocks nc` blocks. -/
abbrev caBig (nc : ℕ) (self : FnId) (R : Reader → List E → List E → Prop) : Func CaName :=
  caRef nc claimBig (bigBlocks nc) self R

/-- The group frames' loop body, `CLAIM_GROUP` entries of `nc` cells in `groupBlocks nc` blocks. -/
abbrev caGroup (nc : ℕ) (self : FnId) (R : Reader → List E → List E → Prop) : Func CaName :=
  caRef nc claimGroup (groupBlocks nc) self R

/-! ## The links -/

/-- `child_claim_list_any__L5_loop0`'s map, computed at elaboration. -/
noncomputable def caMap5_0 : Map CaName := ca_map% 5 0

/-- **`child_claim_list_any__L5_loop0`'s core function is linked to `caBig 5`.** -/
theorem ca_linked5_0 : caMap5_0.checkC Fn.«child_claim_list_any__L5_loop0».core
    (caBig 5 fn_idx% «child_claim_list_any__L5_loop0» fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_any__L5_loop0») = true := by
  decide +kernel

/-- `child_claim_list_any__L5_loop1`'s map, computed at elaboration. -/
noncomputable def caMap5_1 : Map CaName := ca_map% 5 1

/-- **`child_claim_list_any__L5_loop1`'s core function is linked to `caGroup 5`.** -/
theorem ca_linked5_1 : caMap5_1.checkC Fn.«child_claim_list_any__L5_loop1».core
    (caGroup 5 fn_idx% «child_claim_list_any__L5_loop1» fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_any__L5_loop1») = true := by
  decide +kernel

/-- `child_claim_list_any__L3_loop0`'s map, computed at elaboration. -/
noncomputable def caMap3_0 : Map CaName := ca_map% 3 0

/-- **`child_claim_list_any__L3_loop0`'s core function is linked to `caBig 3`.** -/
theorem ca_linked3_0 : caMap3_0.checkC Fn.«child_claim_list_any__L3_loop0».core
    (caBig 3 fn_idx% «child_claim_list_any__L3_loop0» fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_any__L3_loop0») = true := by
  decide +kernel

/-- `child_claim_list_any__L3_loop1`'s map, computed at elaboration. -/
noncomputable def caMap3_1 : Map CaName := ca_map% 3 1

/-- **`child_claim_list_any__L3_loop1`'s core function is linked to `caGroup 3`.** -/
theorem ca_linked3_1 : caMap3_1.checkC Fn.«child_claim_list_any__L3_loop1».core
    (caGroup 3 fn_idx% «child_claim_list_any__L3_loop1» fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_any__L3_loop1») = true := by
  decide +kernel

/-! ## The loops -/

/-- **A loop linked to `caRef`, from `g^k`**: the loop ends at `n = g^m`, the first `m > k` it reaches, and
every frame `g^j`, `k ≤ j < m`, holds. -/
theorem anyLoop_iff_of_linked {nc G nb : ℕ} (hnc : 1 ≤ nc) (hG : 1 ≤ G) {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) {mp : Map CaName}
    (h : mp.checkC fn (caRef nc G nb f fun rd => coreProgram.Rel rd f) = true)
    (rd : Reader) (k : ℕ) (n e r b l c : E) :
    coreProgram.Rel rd f [gen ^ k, n, e, r, b, l, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → CaFrameM nc G nb rd c e r b l (gen ^ j) :=
  loop_iff (fun d x => (relN_succ_iff hf d _ _).trans ((Map.checkC_semC_iff h _ _).trans
    (caRef_semC hnc G nb hG f _ x n e r b l c))) k

/-- **`child_claim_list_any`'s loop over the big frames, from `g^k`**, at a compiled size (`anyLoop_iff_of_linked`). -/
theorem child_claim_list_any_loop0_iff (hW : W ∈ listFnsAll) (rd : Reader) (k : ℕ) (n e r b l c : E) :
    coreProgram.Rel rd W.anyLoop0 [gen ^ k, n, e, r, b, l, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → CaFrameM W.cells claimBig (bigBlocks W.cells) rd c e r b l (gen ^ j) :=
  forall_listFnsAll (p := fun W => ∀ (k : ℕ) (n e r b l c : E), coreProgram.Rel rd W.anyLoop0 [gen ^ k, n, e, r, b, l, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → CaFrameM W.cells claimBig (bigBlocks W.cells) rd c e r b l (gen ^ j))
    (anyLoop_iff_of_linked (by decide) (by decide) find% «child_claim_list_any__L5_loop0» ca_linked5_0 rd)
    (anyLoop_iff_of_linked (by decide) (by decide) find% «child_claim_list_any__L3_loop0» ca_linked3_0 rd) W hW k n e r b l c

/-- **`child_claim_list_any`'s loop over the group frames, from `g^k`**, at a compiled size (`anyLoop_iff_of_linked`). -/
theorem child_claim_list_any_loop1_iff (hW : W ∈ listFnsAll) (rd : Reader) (k : ℕ) (n e r b l c : E) :
    coreProgram.Rel rd W.anyLoop1 [gen ^ k, n, e, r, b, l, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → CaFrameM W.cells claimGroup (groupBlocks W.cells) rd c e r b l (gen ^ j) :=
  forall_listFnsAll (p := fun W => ∀ (k : ℕ) (n e r b l c : E), coreProgram.Rel rd W.anyLoop1 [gen ^ k, n, e, r, b, l, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → CaFrameM W.cells claimGroup (groupBlocks W.cells) rd c e r b l (gen ^ j))
    (anyLoop_iff_of_linked (by decide) (by decide) find% «child_claim_list_any__L5_loop1» ca_linked5_1 rd)
    (anyLoop_iff_of_linked (by decide) (by decide) find% «child_claim_list_any__L3_loop1» ca_linked3_1 rd) W hW k n e r b l c

end
end LeanVM.Guest.B1.Digest
