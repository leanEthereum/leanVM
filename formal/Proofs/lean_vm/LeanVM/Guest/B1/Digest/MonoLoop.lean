/-
  LeanVM.Guest.B1.Digest.MonoLoop

  B1 for `child_claim_list_mono__L{cells}_loop0` and `_loop1`: the frames of a child's list, by hinted gaps.
-/

module

public import LeanVM.Guest.B1.Digest.MonoLoopRef
public import LeanVM.Guest.B1.Digest.ListFns
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
import LeanVM.Guest.Word
import LeanVM.Guest.Value.Bits
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Digest.MonoLoopRef

/-!
# `child_claim_list_mono`'s loops, linked

At each compiled entry size, `child_claim_list_mono__L{cells}_loop0` hashes the frames of `CLAIM_BIG` entries and `_loop1` those
of `CLAIM_GROUP` entries after them: `mlpBig cells`, `mlpGroup cells`, `mlpRef` at those sizes and their
whole blocks. Each is linked (`mlp_linked{cells}_0`, `mlp_linked{cells}_1`: one kernel evaluation of the link
check, calls included, against a map computed at elaboration). Unfolded one level under any call relation
(`Map.checkC_semC_iff`, `mlpRef_semC`), a linked loop from `g^k` holds exactly when it ends at `n = g^m` and every
frame `g^j`, `k ≤ j < m`, holds (`monoLoop_iff_of_linked`, by `loop_iff`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for MlName

/-- `mlp_map% nc i`: the map of `child_claim_list_mono__L{nc}_loop{i}`'s core function and `mlpBig nc` (`i = 0`) or
`mlpGroup nc`, as a literal. -/
syntax (name := mlpMapStx) "mlp_map% " num num : term

open Lean Elab Term in
def elabMlpMap : TermElab := fun stx _ => do
  let nc := stx[1].isNatLit?.getD 0
  let i := stx[2].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn s!"child_claim_list_mono__L{nc}_loop{i}") "core"
  let r := if i = 0 then mlpRef nc claimBig (bigBlocks nc) (word 83200 0) (eBig nc) 0 (fun _ _ _ => True)
    else mlpRef nc claimGroup (groupBlocks nc) (word 131072 0) (eGroup nc) 0 (fun _ _ _ => True)
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) r)

end

attribute [local term_elab mlpMapStx] elabMlpMap

open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier (gen eOfNat)
open LeanVM.Guest.Value (gen_pow_eq_ofK)

@[expose] public section

variable {W : ListFns}

/-- A frame's slot step: `g^CLAIM_BIG` for a big frame. -/
abbrev cBig : E := word 83200 0
/-- A frame's slot step: `g^CLAIM_GROUP` for a group frame. -/
abbrev cGroup : E := word 131072 0

/-- The big frames' loop body, `CLAIM_BIG` entries of `nc` cells in `bigBlocks nc` blocks. -/
abbrev mlpBig (nc : ℕ) (self : FnId) (R : Reader → List E → List E → Prop) : Func MlName :=
  mlpRef nc claimBig (bigBlocks nc) cBig (eBig nc) self R

/-- The group frames' loop body, `CLAIM_GROUP` entries of `nc` cells in `groupBlocks nc` blocks. -/
abbrev mlpGroup (nc : ℕ) (self : FnId) (R : Reader → List E → List E → Prop) : Func MlName :=
  mlpRef nc claimGroup (groupBlocks nc) cGroup (eGroup nc) self R

/-! ## The step constants -/

theorem cGroup_eq : cGroup = gen ^ claimGroup := word_two_pow (a := 17) (by decide)

set_option maxRecDepth 100000 in
theorem cBig_eq : cBig = gen ^ claimBig := by
  rw [cBig, word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by simp only [u128Bound, claimBig]; omega)]
  congr 1

set_option maxRecDepth 100000 in
private theorem eGroup5_eq : word 56623104 0 = gen ^ (5 * claimGroup) := by
  rw [word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by simp only [u128Bound, claimGroup]; omega)]
  congr 1

private theorem eGroup3_eq : word 2251799813685248 0 = gen ^ (3 * claimGroup) := word_two_pow (a := 51) (by decide)

set_option maxRecDepth 100000 in
private theorem eBig5_eq : word 91273758758513335 0 = gen ^ (5 * claimBig) := by
  rw [word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by simp only [u128Bound, claimBig]; omega)]
  congr 1

set_option maxRecDepth 100000 in
private theorem eBig3_eq : word 370832123625472 0 = gen ^ (3 * claimBig) := by
  rw [word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by simp only [u128Bound, claimBig]; omega)]
  congr 1

/-- A group frame's entry step is `g^(cells · CLAIM_GROUP)`, at a compiled size. -/
theorem eGroup_eq (hW : W ∈ listFnsAll) : eGroup W.cells = gen ^ (W.cells * claimGroup) :=
  forall_listFnsAll (p := fun W => eGroup W.cells = gen ^ (W.cells * claimGroup)) eGroup5_eq eGroup3_eq W hW

/-- A big frame's entry step is `g^(cells · CLAIM_BIG)`, at a compiled size. -/
theorem eBig_eq (hW : W ∈ listFnsAll) : eBig W.cells = gen ^ (W.cells * claimBig) :=
  forall_listFnsAll (p := fun W => eBig W.cells = gen ^ (W.cells * claimBig)) eBig5_eq eBig3_eq W hW

/-! ## The links -/

/-- `child_claim_list_mono__L5_loop0`'s map, computed at elaboration. -/
noncomputable def mlpMap5_0 : Map MlName := mlp_map% 5 0

/-- **`child_claim_list_mono__L5_loop0`'s core function is linked to `mlpBig 5`.** -/
theorem mlp_linked5_0 : mlpMap5_0.checkC Fn.«child_claim_list_mono__L5_loop0».core
    (mlpBig 5 fn_idx% «child_claim_list_mono__L5_loop0» fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_mono__L5_loop0») = true := by
  decide +kernel

/-- `child_claim_list_mono__L5_loop1`'s map, computed at elaboration. -/
noncomputable def mlpMap5_1 : Map MlName := mlp_map% 5 1

/-- **`child_claim_list_mono__L5_loop1`'s core function is linked to `mlpGroup 5`.** -/
theorem mlp_linked5_1 : mlpMap5_1.checkC Fn.«child_claim_list_mono__L5_loop1».core
    (mlpGroup 5 fn_idx% «child_claim_list_mono__L5_loop1» fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_mono__L5_loop1») = true := by
  decide +kernel

/-- `child_claim_list_mono__L3_loop0`'s map, computed at elaboration. -/
noncomputable def mlpMap3_0 : Map MlName := mlp_map% 3 0

/-- **`child_claim_list_mono__L3_loop0`'s core function is linked to `mlpBig 3`.** -/
theorem mlp_linked3_0 : mlpMap3_0.checkC Fn.«child_claim_list_mono__L3_loop0».core
    (mlpBig 3 fn_idx% «child_claim_list_mono__L3_loop0» fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_mono__L3_loop0») = true := by
  decide +kernel

/-- `child_claim_list_mono__L3_loop1`'s map, computed at elaboration. -/
noncomputable def mlpMap3_1 : Map MlName := mlp_map% 3 1

/-- **`child_claim_list_mono__L3_loop1`'s core function is linked to `mlpGroup 3`.** -/
theorem mlp_linked3_1 : mlpMap3_1.checkC Fn.«child_claim_list_mono__L3_loop1».core
    (mlpGroup 3 fn_idx% «child_claim_list_mono__L3_loop1» fun rd => coreProgram.Rel rd fn_idx% «child_claim_list_mono__L3_loop1») = true := by
  decide +kernel

/-! ## The loops -/

/-- **A loop linked to `mlpRef`, from `g^k`**: the loop ends at `n = g^M`, the first `M > k` it reaches, and
every frame `g^j`, `k ≤ j < M`, holds. -/
theorem monoLoop_iff_of_linked {nc G nb : ℕ} {cG cE : E} (hnc : 1 ≤ nc) {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) {mp : Map MlName}
    (h : mp.checkC fn (mlpRef nc G nb cG cE f fun rd => coreProgram.Rel rd f) = true)
    (rd : Reader) (k : ℕ) (n c m : E) :
    coreProgram.Rel rd f [gen ^ k, n, c, m] [] ↔
      ∃ M, k < M ∧ n = gen ^ M ∧ (∀ j, k < j → j < M → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < M → MonoFrameM nc G nb cG cE rd c m (gen ^ j) :=
  loop_iff (fun d x => (relN_succ_iff hf d _ _).trans ((Map.checkC_semC_iff h _ _).trans
    (mlpRef_semC hnc G nb cG cE f _ x n c m))) k

/-- **`child_claim_list_mono`'s loop over the big frames, from `g^k`**, at a compiled size (`monoLoop_iff_of_linked`). -/
theorem child_claim_list_mono_loop0_iff (hW : W ∈ listFnsAll) (rd : Reader) (k : ℕ) (n c m : E) :
    coreProgram.Rel rd W.monoLoop0 [gen ^ k, n, c, m] [] ↔
      ∃ M, k < M ∧ n = gen ^ M ∧ (∀ j, k < j → j < M → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < M → MonoFrameM W.cells claimBig (bigBlocks W.cells) cBig (eBig W.cells) rd c m (gen ^ j) :=
  forall_listFnsAll (p := fun W => ∀ (k : ℕ) (n c m : E), coreProgram.Rel rd W.monoLoop0 [gen ^ k, n, c, m] [] ↔
      ∃ M, k < M ∧ n = gen ^ M ∧ (∀ j, k < j → j < M → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < M → MonoFrameM W.cells claimBig (bigBlocks W.cells) cBig (eBig W.cells) rd c m (gen ^ j))
    (monoLoop_iff_of_linked (by decide) find% «child_claim_list_mono__L5_loop0» mlp_linked5_0 rd)
    (monoLoop_iff_of_linked (by decide) find% «child_claim_list_mono__L3_loop0» mlp_linked3_0 rd) W hW k n c m

/-- **`child_claim_list_mono`'s loop over the group frames, from `g^k`**, at a compiled size (`monoLoop_iff_of_linked`). -/
theorem child_claim_list_mono_loop1_iff (hW : W ∈ listFnsAll) (rd : Reader) (k : ℕ) (n c m : E) :
    coreProgram.Rel rd W.monoLoop1 [gen ^ k, n, c, m] [] ↔
      ∃ M, k < M ∧ n = gen ^ M ∧ (∀ j, k < j → j < M → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < M → MonoFrameM W.cells claimGroup (groupBlocks W.cells) cGroup (eGroup W.cells) rd c m (gen ^ j) :=
  forall_listFnsAll (p := fun W => ∀ (k : ℕ) (n c m : E), coreProgram.Rel rd W.monoLoop1 [gen ^ k, n, c, m] [] ↔
      ∃ M, k < M ∧ n = gen ^ M ∧ (∀ j, k < j → j < M → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < M → MonoFrameM W.cells claimGroup (groupBlocks W.cells) cGroup (eGroup W.cells) rd c m (gen ^ j))
    (monoLoop_iff_of_linked (by decide) find% «child_claim_list_mono__L5_loop1» mlp_linked5_1 rd)
    (monoLoop_iff_of_linked (by decide) find% «child_claim_list_mono__L3_loop1» mlp_linked3_1 rd) W hW k n c m

end
end LeanVM.Guest.B1.Digest
