/-
  LeanVM.Guest.B1.Digest.ChainLoop

  B1 for `claim_list_chain__L{cells}_loop0` and `_loop1`: a declared list's frames.
-/

module

public import LeanVM.Guest.B1.Digest.ChainLoopRef
public import LeanVM.Guest.B1.Digest.ListFns
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Digest.ChainLoopRef

/-!
# `claim_list_chain`'s loops, linked

At each compiled entry size, `claim_list_chain__L{cells}_loop0` hashes the frames of `CLAIM_BIG` entries and `_loop1` those
of `CLAIM_GROUP` entries after them: `lpBig cells`, `lpGroup cells`, `lpRef` at those sizes and their
whole blocks. Each is linked (`lp_linked{cells}_0`, `lp_linked{cells}_1`: one kernel evaluation of the link
check, calls included, against a map computed at elaboration). Unfolded one level under any call relation
(`Map.checkC_semC_iff`, `lpRef_semC`), a linked loop from `g^k` holds exactly when it ends at `n = g^m` and every
frame `g^j`, `k ≤ j < m`, holds (`chainLoop_iff_of_linked`, by `loop_iff`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for LpName

/-- `lp_map% nc i`: the map of `claim_list_chain__L{nc}_loop{i}`'s core function and `lpBig nc` (`i = 0`) or
`lpGroup nc`, as a literal. -/
syntax (name := lpMapStx) "lp_map% " num num : term

open Lean Elab Term in
def elabLpMap : TermElab := fun stx _ => do
  let nc := stx[1].isNatLit?.getD 0
  let i := stx[2].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn s!"claim_list_chain__L{nc}_loop{i}") "core"
  let r := if i = 0 then lpRef nc claimBig (bigBlocks nc) 0 (fun _ _ _ => True)
    else lpRef nc claimGroup (groupBlocks nc) 0 (fun _ _ _ => True)
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) r)

end

attribute [local term_elab lpMapStx] elabLpMap

open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {W : ListFns}

/-- The big frames' loop body, `CLAIM_BIG` entries of `nc` cells in `bigBlocks nc` blocks. -/
abbrev lpBig (nc : ℕ) (self : FnId) (R : Reader → List E → List E → Prop) : Func LpName :=
  lpRef nc claimBig (bigBlocks nc) self R

/-- The group frames' loop body, `CLAIM_GROUP` entries of `nc` cells in `groupBlocks nc` blocks. -/
abbrev lpGroup (nc : ℕ) (self : FnId) (R : Reader → List E → List E → Prop) : Func LpName :=
  lpRef nc claimGroup (groupBlocks nc) self R

/-! ## The links -/

/-- `claim_list_chain__L5_loop0`'s map, computed at elaboration. -/
noncomputable def lpMap5_0 : Map LpName := lp_map% 5 0

/-- **`claim_list_chain__L5_loop0`'s core function is linked to `lpBig 5`.** -/
theorem lp_linked5_0 : lpMap5_0.checkC Fn.«claim_list_chain__L5_loop0».core
    (lpBig 5 fn_idx% «claim_list_chain__L5_loop0» fun rd => coreProgram.Rel rd fn_idx% «claim_list_chain__L5_loop0») = true := by
  decide +kernel

/-- `claim_list_chain__L5_loop1`'s map, computed at elaboration. -/
noncomputable def lpMap5_1 : Map LpName := lp_map% 5 1

/-- **`claim_list_chain__L5_loop1`'s core function is linked to `lpGroup 5`.** -/
theorem lp_linked5_1 : lpMap5_1.checkC Fn.«claim_list_chain__L5_loop1».core
    (lpGroup 5 fn_idx% «claim_list_chain__L5_loop1» fun rd => coreProgram.Rel rd fn_idx% «claim_list_chain__L5_loop1») = true := by
  decide +kernel

/-- `claim_list_chain__L3_loop0`'s map, computed at elaboration. -/
noncomputable def lpMap3_0 : Map LpName := lp_map% 3 0

/-- **`claim_list_chain__L3_loop0`'s core function is linked to `lpBig 3`.** -/
theorem lp_linked3_0 : lpMap3_0.checkC Fn.«claim_list_chain__L3_loop0».core
    (lpBig 3 fn_idx% «claim_list_chain__L3_loop0» fun rd => coreProgram.Rel rd fn_idx% «claim_list_chain__L3_loop0») = true := by
  decide +kernel

/-- `claim_list_chain__L3_loop1`'s map, computed at elaboration. -/
noncomputable def lpMap3_1 : Map LpName := lp_map% 3 1

/-- **`claim_list_chain__L3_loop1`'s core function is linked to `lpGroup 3`.** -/
theorem lp_linked3_1 : lpMap3_1.checkC Fn.«claim_list_chain__L3_loop1».core
    (lpGroup 3 fn_idx% «claim_list_chain__L3_loop1» fun rd => coreProgram.Rel rd fn_idx% «claim_list_chain__L3_loop1») = true := by
  decide +kernel

/-! ## The loops -/

/-- **A loop linked to `lpRef`, from `g^k`**: the loop ends at `n = g^m`, the first `m > k` it reaches, and
every frame `g^j`, `k ≤ j < m`, holds. -/
theorem chainLoop_iff_of_linked {nc G nb : ℕ} (hnc : 1 ≤ nc) (hG : 1 ≤ G) {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) {mp : Map LpName}
    (h : mp.checkC fn (lpRef nc G nb f fun rd => coreProgram.Rel rd f) = true)
    (rd : Reader) (k : ℕ) (n e c : E) :
    coreProgram.Rel rd f [gen ^ k, n, e, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → LoopFrameM nc G nb rd c e (gen ^ j) :=
  loop_iff (fun d x => (relN_succ_iff hf d _ _).trans ((Map.checkC_semC_iff h _ _).trans
    (lpRef_semC hnc G nb hG f _ x n e c))) k

/-- **`claim_list_chain`'s loop over the big frames, from `g^k`**, at a compiled size (`chainLoop_iff_of_linked`). -/
theorem claim_list_chain_loop0_iff (hW : W ∈ listFnsAll) (rd : Reader) (k : ℕ) (n e c : E) :
    coreProgram.Rel rd W.chainLoop0 [gen ^ k, n, e, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → LoopFrameM W.cells claimBig (bigBlocks W.cells) rd c e (gen ^ j) :=
  forall_listFnsAll (p := fun W => ∀ (k : ℕ) (n e c : E), coreProgram.Rel rd W.chainLoop0 [gen ^ k, n, e, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → LoopFrameM W.cells claimBig (bigBlocks W.cells) rd c e (gen ^ j))
    (chainLoop_iff_of_linked (by decide) (by decide) find% «claim_list_chain__L5_loop0» lp_linked5_0 rd)
    (chainLoop_iff_of_linked (by decide) (by decide) find% «claim_list_chain__L3_loop0» lp_linked3_0 rd) W hW k n e c

/-- **`claim_list_chain`'s loop over the group frames, from `g^k`**, at a compiled size (`chainLoop_iff_of_linked`). -/
theorem claim_list_chain_loop1_iff (hW : W ∈ listFnsAll) (rd : Reader) (k : ℕ) (n e c : E) :
    coreProgram.Rel rd W.chainLoop1 [gen ^ k, n, e, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → LoopFrameM W.cells claimGroup (groupBlocks W.cells) rd c e (gen ^ j) :=
  forall_listFnsAll (p := fun W => ∀ (k : ℕ) (n e c : E), coreProgram.Rel rd W.chainLoop1 [gen ^ k, n, e, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → LoopFrameM W.cells claimGroup (groupBlocks W.cells) rd c e (gen ^ j))
    (chainLoop_iff_of_linked (by decide) (by decide) find% «claim_list_chain__L5_loop1» lp_linked5_1 rd)
    (chainLoop_iff_of_linked (by decide) (by decide) find% «claim_list_chain__L3_loop1» lp_linked3_1 rd) W hW k n e c

end
end LeanVM.Guest.B1.Digest
