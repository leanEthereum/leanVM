/-
  LeanVM.Guest.B1.Digest.ChildLast

  B1 for `child_claim_list_last__L{k}_L{cells}`: the last entries of a child's list, by hinted indices.
-/

module

public import LeanVM.Guest.B1.Digest.ChildLastRef
public import LeanVM.Guest.B1.Digest.ListFns
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Digest.ChildLastRef

/-!
# `child_claim_list_last__L{k}_L{cells}`, linked

Each specialization, `k ≤ 16` entries of `cells` cells, is its reference function `cclRef cells k`
(`ccl_linked{cells}_{k}`, one kernel evaluation of the link check against the map `ccl_map%` computes at
elaboration), so its core relation is `ChildLastM cells k` (`childLast_iff_of_linked`; `ccl_iff` at each compiled size, by its
index in the size's names).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for CcName

/-- `ccl_map% nc k`: the map of `child_claim_list_last__L{k}_L{nc}`'s core function and `cclRef nc k`, as a literal. -/
syntax (name := cclMapStx) "ccl_map% " num num : term

open Lean Elab Term in
def elabCclMap : TermElab := fun stx _ => do
  let nc := stx[1].isNatLit?.getD 0
  let k := stx[2].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn s!"child_claim_list_last__L{k}_L{nc}") "core"
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) (cclRef nc k))

end

attribute [local term_elab cclMapStx] elabCclMap

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- **A core function linked to `cclRef nc k` has `ChildLastM nc k` as its relation.** -/
theorem childLast_iff_of_linked {nc k : ℕ} (hnc : 1 ≤ nc) {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {m : Map CcName} (h : m.check fn (cclRef nc k) = true) (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd f args rets ↔ ChildLastM nc k rd args rets :=
  (rel_iff_sem hf _ _).trans <| (Map.check_sem_iff h _ _).trans (cclRef_sem hnc k rd _ _)

/-! ## Signature claims -/

/-- `child_claim_list_last__L0_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_0 : Map CcName := ccl_map% 5 0

/-- **`child_claim_list_last__L0_L5`'s core function is linked to `cclRef 5 0`.** -/
theorem ccl_linked5_0 : cclMap5_0.check Fn.«child_claim_list_last__L0_L5».core (cclRef 5 0) = true := by
  decide +kernel

/-- `child_claim_list_last__L1_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_1 : Map CcName := ccl_map% 5 1

/-- **`child_claim_list_last__L1_L5`'s core function is linked to `cclRef 5 1`.** -/
theorem ccl_linked5_1 : cclMap5_1.check Fn.«child_claim_list_last__L1_L5».core (cclRef 5 1) = true := by
  decide +kernel

/-- `child_claim_list_last__L2_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_2 : Map CcName := ccl_map% 5 2

/-- **`child_claim_list_last__L2_L5`'s core function is linked to `cclRef 5 2`.** -/
theorem ccl_linked5_2 : cclMap5_2.check Fn.«child_claim_list_last__L2_L5».core (cclRef 5 2) = true := by
  decide +kernel

/-- `child_claim_list_last__L3_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_3 : Map CcName := ccl_map% 5 3

/-- **`child_claim_list_last__L3_L5`'s core function is linked to `cclRef 5 3`.** -/
theorem ccl_linked5_3 : cclMap5_3.check Fn.«child_claim_list_last__L3_L5».core (cclRef 5 3) = true := by
  decide +kernel

/-- `child_claim_list_last__L4_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_4 : Map CcName := ccl_map% 5 4

/-- **`child_claim_list_last__L4_L5`'s core function is linked to `cclRef 5 4`.** -/
theorem ccl_linked5_4 : cclMap5_4.check Fn.«child_claim_list_last__L4_L5».core (cclRef 5 4) = true := by
  decide +kernel

/-- `child_claim_list_last__L5_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_5 : Map CcName := ccl_map% 5 5

/-- **`child_claim_list_last__L5_L5`'s core function is linked to `cclRef 5 5`.** -/
theorem ccl_linked5_5 : cclMap5_5.check Fn.«child_claim_list_last__L5_L5».core (cclRef 5 5) = true := by
  decide +kernel

/-- `child_claim_list_last__L6_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_6 : Map CcName := ccl_map% 5 6

/-- **`child_claim_list_last__L6_L5`'s core function is linked to `cclRef 5 6`.** -/
theorem ccl_linked5_6 : cclMap5_6.check Fn.«child_claim_list_last__L6_L5».core (cclRef 5 6) = true := by
  decide +kernel

/-- `child_claim_list_last__L7_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_7 : Map CcName := ccl_map% 5 7

/-- **`child_claim_list_last__L7_L5`'s core function is linked to `cclRef 5 7`.** -/
theorem ccl_linked5_7 : cclMap5_7.check Fn.«child_claim_list_last__L7_L5».core (cclRef 5 7) = true := by
  decide +kernel

/-- `child_claim_list_last__L8_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_8 : Map CcName := ccl_map% 5 8

/-- **`child_claim_list_last__L8_L5`'s core function is linked to `cclRef 5 8`.** -/
theorem ccl_linked5_8 : cclMap5_8.check Fn.«child_claim_list_last__L8_L5».core (cclRef 5 8) = true := by
  decide +kernel

/-- `child_claim_list_last__L9_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_9 : Map CcName := ccl_map% 5 9

/-- **`child_claim_list_last__L9_L5`'s core function is linked to `cclRef 5 9`.** -/
theorem ccl_linked5_9 : cclMap5_9.check Fn.«child_claim_list_last__L9_L5».core (cclRef 5 9) = true := by
  decide +kernel

/-- `child_claim_list_last__L10_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_10 : Map CcName := ccl_map% 5 10

/-- **`child_claim_list_last__L10_L5`'s core function is linked to `cclRef 5 10`.** -/
theorem ccl_linked5_10 : cclMap5_10.check Fn.«child_claim_list_last__L10_L5».core (cclRef 5 10) = true := by
  decide +kernel

/-- `child_claim_list_last__L11_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_11 : Map CcName := ccl_map% 5 11

/-- **`child_claim_list_last__L11_L5`'s core function is linked to `cclRef 5 11`.** -/
theorem ccl_linked5_11 : cclMap5_11.check Fn.«child_claim_list_last__L11_L5».core (cclRef 5 11) = true := by
  decide +kernel

/-- `child_claim_list_last__L12_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_12 : Map CcName := ccl_map% 5 12

/-- **`child_claim_list_last__L12_L5`'s core function is linked to `cclRef 5 12`.** -/
theorem ccl_linked5_12 : cclMap5_12.check Fn.«child_claim_list_last__L12_L5».core (cclRef 5 12) = true := by
  decide +kernel

/-- `child_claim_list_last__L13_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_13 : Map CcName := ccl_map% 5 13

/-- **`child_claim_list_last__L13_L5`'s core function is linked to `cclRef 5 13`.** -/
theorem ccl_linked5_13 : cclMap5_13.check Fn.«child_claim_list_last__L13_L5».core (cclRef 5 13) = true := by
  decide +kernel

/-- `child_claim_list_last__L14_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_14 : Map CcName := ccl_map% 5 14

/-- **`child_claim_list_last__L14_L5`'s core function is linked to `cclRef 5 14`.** -/
theorem ccl_linked5_14 : cclMap5_14.check Fn.«child_claim_list_last__L14_L5».core (cclRef 5 14) = true := by
  decide +kernel

/-- `child_claim_list_last__L15_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_15 : Map CcName := ccl_map% 5 15

/-- **`child_claim_list_last__L15_L5`'s core function is linked to `cclRef 5 15`.** -/
theorem ccl_linked5_15 : cclMap5_15.check Fn.«child_claim_list_last__L15_L5».core (cclRef 5 15) = true := by
  decide +kernel

/-- `child_claim_list_last__L16_L5`'s map, computed at elaboration. -/
noncomputable def cclMap5_16 : Map CcName := ccl_map% 5 16

/-- **`child_claim_list_last__L16_L5`'s core function is linked to `cclRef 5 16`.** -/
theorem ccl_linked5_16 : cclMap5_16.check Fn.«child_claim_list_last__L16_L5».core (cclRef 5 16) = true := by
  decide +kernel

/-! ## leanPCS statements -/

/-- `child_claim_list_last__L0_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_0 : Map CcName := ccl_map% 3 0

/-- **`child_claim_list_last__L0_L3`'s core function is linked to `cclRef 3 0`.** -/
theorem ccl_linked3_0 : cclMap3_0.check Fn.«child_claim_list_last__L0_L3».core (cclRef 3 0) = true := by
  decide +kernel

/-- `child_claim_list_last__L1_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_1 : Map CcName := ccl_map% 3 1

/-- **`child_claim_list_last__L1_L3`'s core function is linked to `cclRef 3 1`.** -/
theorem ccl_linked3_1 : cclMap3_1.check Fn.«child_claim_list_last__L1_L3».core (cclRef 3 1) = true := by
  decide +kernel

/-- `child_claim_list_last__L2_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_2 : Map CcName := ccl_map% 3 2

/-- **`child_claim_list_last__L2_L3`'s core function is linked to `cclRef 3 2`.** -/
theorem ccl_linked3_2 : cclMap3_2.check Fn.«child_claim_list_last__L2_L3».core (cclRef 3 2) = true := by
  decide +kernel

/-- `child_claim_list_last__L3_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_3 : Map CcName := ccl_map% 3 3

/-- **`child_claim_list_last__L3_L3`'s core function is linked to `cclRef 3 3`.** -/
theorem ccl_linked3_3 : cclMap3_3.check Fn.«child_claim_list_last__L3_L3».core (cclRef 3 3) = true := by
  decide +kernel

/-- `child_claim_list_last__L4_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_4 : Map CcName := ccl_map% 3 4

/-- **`child_claim_list_last__L4_L3`'s core function is linked to `cclRef 3 4`.** -/
theorem ccl_linked3_4 : cclMap3_4.check Fn.«child_claim_list_last__L4_L3».core (cclRef 3 4) = true := by
  decide +kernel

/-- `child_claim_list_last__L5_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_5 : Map CcName := ccl_map% 3 5

/-- **`child_claim_list_last__L5_L3`'s core function is linked to `cclRef 3 5`.** -/
theorem ccl_linked3_5 : cclMap3_5.check Fn.«child_claim_list_last__L5_L3».core (cclRef 3 5) = true := by
  decide +kernel

/-- `child_claim_list_last__L6_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_6 : Map CcName := ccl_map% 3 6

/-- **`child_claim_list_last__L6_L3`'s core function is linked to `cclRef 3 6`.** -/
theorem ccl_linked3_6 : cclMap3_6.check Fn.«child_claim_list_last__L6_L3».core (cclRef 3 6) = true := by
  decide +kernel

/-- `child_claim_list_last__L7_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_7 : Map CcName := ccl_map% 3 7

/-- **`child_claim_list_last__L7_L3`'s core function is linked to `cclRef 3 7`.** -/
theorem ccl_linked3_7 : cclMap3_7.check Fn.«child_claim_list_last__L7_L3».core (cclRef 3 7) = true := by
  decide +kernel

/-- `child_claim_list_last__L8_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_8 : Map CcName := ccl_map% 3 8

/-- **`child_claim_list_last__L8_L3`'s core function is linked to `cclRef 3 8`.** -/
theorem ccl_linked3_8 : cclMap3_8.check Fn.«child_claim_list_last__L8_L3».core (cclRef 3 8) = true := by
  decide +kernel

/-- `child_claim_list_last__L9_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_9 : Map CcName := ccl_map% 3 9

/-- **`child_claim_list_last__L9_L3`'s core function is linked to `cclRef 3 9`.** -/
theorem ccl_linked3_9 : cclMap3_9.check Fn.«child_claim_list_last__L9_L3».core (cclRef 3 9) = true := by
  decide +kernel

/-- `child_claim_list_last__L10_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_10 : Map CcName := ccl_map% 3 10

/-- **`child_claim_list_last__L10_L3`'s core function is linked to `cclRef 3 10`.** -/
theorem ccl_linked3_10 : cclMap3_10.check Fn.«child_claim_list_last__L10_L3».core (cclRef 3 10) = true := by
  decide +kernel

/-- `child_claim_list_last__L11_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_11 : Map CcName := ccl_map% 3 11

/-- **`child_claim_list_last__L11_L3`'s core function is linked to `cclRef 3 11`.** -/
theorem ccl_linked3_11 : cclMap3_11.check Fn.«child_claim_list_last__L11_L3».core (cclRef 3 11) = true := by
  decide +kernel

/-- `child_claim_list_last__L12_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_12 : Map CcName := ccl_map% 3 12

/-- **`child_claim_list_last__L12_L3`'s core function is linked to `cclRef 3 12`.** -/
theorem ccl_linked3_12 : cclMap3_12.check Fn.«child_claim_list_last__L12_L3».core (cclRef 3 12) = true := by
  decide +kernel

/-- `child_claim_list_last__L13_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_13 : Map CcName := ccl_map% 3 13

/-- **`child_claim_list_last__L13_L3`'s core function is linked to `cclRef 3 13`.** -/
theorem ccl_linked3_13 : cclMap3_13.check Fn.«child_claim_list_last__L13_L3».core (cclRef 3 13) = true := by
  decide +kernel

/-- `child_claim_list_last__L14_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_14 : Map CcName := ccl_map% 3 14

/-- **`child_claim_list_last__L14_L3`'s core function is linked to `cclRef 3 14`.** -/
theorem ccl_linked3_14 : cclMap3_14.check Fn.«child_claim_list_last__L14_L3».core (cclRef 3 14) = true := by
  decide +kernel

/-- `child_claim_list_last__L15_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_15 : Map CcName := ccl_map% 3 15

/-- **`child_claim_list_last__L15_L3`'s core function is linked to `cclRef 3 15`.** -/
theorem ccl_linked3_15 : cclMap3_15.check Fn.«child_claim_list_last__L15_L3».core (cclRef 3 15) = true := by
  decide +kernel

/-- `child_claim_list_last__L16_L3`'s map, computed at elaboration. -/
noncomputable def cclMap3_16 : Map CcName := ccl_map% 3 16

/-- **`child_claim_list_last__L16_L3`'s core function is linked to `cclRef 3 16`.** -/
theorem ccl_linked3_16 : cclMap3_16.check Fn.«child_claim_list_last__L16_L3».core (cclRef 3 16) = true := by
  decide +kernel

/-! ## By index -/

private theorem ccl_iff5 (rd : Reader) : ∀ k, k < 17 → ∀ args rets : List E,
    coreProgram.Rel rd (listFns5.childLast.getD k 0) args rets ↔ ChildLastM listFns5.cells k rd args rets
  | 0, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L0_L5» ccl_linked5_0 rd
  | 1, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L1_L5» ccl_linked5_1 rd
  | 2, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L2_L5» ccl_linked5_2 rd
  | 3, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L3_L5» ccl_linked5_3 rd
  | 4, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L4_L5» ccl_linked5_4 rd
  | 5, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L5_L5» ccl_linked5_5 rd
  | 6, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L6_L5» ccl_linked5_6 rd
  | 7, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L7_L5» ccl_linked5_7 rd
  | 8, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L8_L5» ccl_linked5_8 rd
  | 9, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L9_L5» ccl_linked5_9 rd
  | 10, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L10_L5» ccl_linked5_10 rd
  | 11, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L11_L5» ccl_linked5_11 rd
  | 12, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L12_L5» ccl_linked5_12 rd
  | 13, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L13_L5» ccl_linked5_13 rd
  | 14, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L14_L5» ccl_linked5_14 rd
  | 15, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L15_L5» ccl_linked5_15 rd
  | 16, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L16_L5» ccl_linked5_16 rd
  | k + 17, hk => absurd hk (by omega)

private theorem ccl_iff3 (rd : Reader) : ∀ k, k < 17 → ∀ args rets : List E,
    coreProgram.Rel rd (listFns3.childLast.getD k 0) args rets ↔ ChildLastM listFns3.cells k rd args rets
  | 0, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L0_L3» ccl_linked3_0 rd
  | 1, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L1_L3» ccl_linked3_1 rd
  | 2, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L2_L3» ccl_linked3_2 rd
  | 3, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L3_L3» ccl_linked3_3 rd
  | 4, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L4_L3» ccl_linked3_4 rd
  | 5, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L5_L3» ccl_linked3_5 rd
  | 6, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L6_L3» ccl_linked3_6 rd
  | 7, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L7_L3» ccl_linked3_7 rd
  | 8, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L8_L3» ccl_linked3_8 rd
  | 9, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L9_L3» ccl_linked3_9 rd
  | 10, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L10_L3» ccl_linked3_10 rd
  | 11, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L11_L3» ccl_linked3_11 rd
  | 12, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L12_L3» ccl_linked3_12 rd
  | 13, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L13_L3» ccl_linked3_13 rd
  | 14, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L14_L3» ccl_linked3_14 rd
  | 15, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L15_L3» ccl_linked3_15 rd
  | 16, _ => childLast_iff_of_linked (by decide) find% «child_claim_list_last__L16_L3» ccl_linked3_16 rd
  | k + 17, hk => absurd hk (by omega)

/-- **`child_claim_list_last`'s specializations at a compiled size, by index.** -/
theorem ccl_iff {W : ListFns} (hW : W ∈ listFnsAll) (rd : Reader) : ∀ k, k < 17 → ∀ args rets : List E,
    coreProgram.Rel rd (W.childLast.getD k 0) args rets ↔ ChildLastM W.cells k rd args rets :=
  forall_listFnsAll (p := fun W => ∀ k, k < 17 → ∀ args rets : List E,
    coreProgram.Rel rd (W.childLast.getD k 0) args rets ↔ ChildLastM W.cells k rd args rets)
    (ccl_iff5 rd) (ccl_iff3 rd) W hW

end
end LeanVM.Guest.B1.Digest
