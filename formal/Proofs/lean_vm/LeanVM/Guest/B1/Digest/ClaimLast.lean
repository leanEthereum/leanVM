/-
  LeanVM.Guest.B1.Digest.ClaimLast

  B1 for `claim_list_last__L{k}_L{cells}`: the last blocks of a declared list's hash.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimLastRef
public import LeanVM.Guest.B1.Digest.ListFns
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Digest.ClaimLastRef

/-!
# `claim_list_last__L{k}_L{cells}`, linked

Each specialization, `k ≤ 16` entries of `cells` cells, is its reference function `clRef cells k`
(`cl_linked{cells}_{k}`, one kernel evaluation of the link check against the map `cl_map%` computes at
elaboration), so its core relation is `ClaimLastM cells k` (`claimLast_iff_of_linked`; `cl_iff` at each compiled size, by its
index in the size's names).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for ClName

/-- `cl_map% nc k`: the map of `claim_list_last__L{k}_L{nc}`'s core function and `clRef nc k`, as a literal. -/
syntax (name := clMapStx) "cl_map% " num num : term

open Lean Elab Term in
def elabClMap : TermElab := fun stx _ => do
  let nc := stx[1].isNatLit?.getD 0
  let k := stx[2].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn s!"claim_list_last__L{k}_L{nc}") "core"
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) (clRef nc k))

end

attribute [local term_elab clMapStx] elabClMap

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- **A core function linked to `clRef nc k` has `ClaimLastM nc k` as its relation.** -/
theorem claimLast_iff_of_linked {nc k : ℕ} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {m : Map ClName} (h : m.check fn (clRef nc k) = true) (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd f args rets ↔ ClaimLastM nc k rd args rets :=
  (rel_iff_sem hf _ _).trans <| (Map.check_sem_iff h _ _).trans (clRef_sem k rd _ _)

/-! ## Signature claims -/

/-- `claim_list_last__L0_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_0 : Map ClName := cl_map% 5 0

/-- **`claim_list_last__L0_L5`'s core function is linked to `clRef 5 0`.** -/
theorem cl_linked5_0 : clMap5_0.check Fn.«claim_list_last__L0_L5».core (clRef 5 0) = true := by
  decide +kernel

/-- `claim_list_last__L1_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_1 : Map ClName := cl_map% 5 1

/-- **`claim_list_last__L1_L5`'s core function is linked to `clRef 5 1`.** -/
theorem cl_linked5_1 : clMap5_1.check Fn.«claim_list_last__L1_L5».core (clRef 5 1) = true := by
  decide +kernel

/-- `claim_list_last__L2_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_2 : Map ClName := cl_map% 5 2

/-- **`claim_list_last__L2_L5`'s core function is linked to `clRef 5 2`.** -/
theorem cl_linked5_2 : clMap5_2.check Fn.«claim_list_last__L2_L5».core (clRef 5 2) = true := by
  decide +kernel

/-- `claim_list_last__L3_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_3 : Map ClName := cl_map% 5 3

/-- **`claim_list_last__L3_L5`'s core function is linked to `clRef 5 3`.** -/
theorem cl_linked5_3 : clMap5_3.check Fn.«claim_list_last__L3_L5».core (clRef 5 3) = true := by
  decide +kernel

/-- `claim_list_last__L4_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_4 : Map ClName := cl_map% 5 4

/-- **`claim_list_last__L4_L5`'s core function is linked to `clRef 5 4`.** -/
theorem cl_linked5_4 : clMap5_4.check Fn.«claim_list_last__L4_L5».core (clRef 5 4) = true := by
  decide +kernel

/-- `claim_list_last__L5_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_5 : Map ClName := cl_map% 5 5

/-- **`claim_list_last__L5_L5`'s core function is linked to `clRef 5 5`.** -/
theorem cl_linked5_5 : clMap5_5.check Fn.«claim_list_last__L5_L5».core (clRef 5 5) = true := by
  decide +kernel

/-- `claim_list_last__L6_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_6 : Map ClName := cl_map% 5 6

/-- **`claim_list_last__L6_L5`'s core function is linked to `clRef 5 6`.** -/
theorem cl_linked5_6 : clMap5_6.check Fn.«claim_list_last__L6_L5».core (clRef 5 6) = true := by
  decide +kernel

/-- `claim_list_last__L7_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_7 : Map ClName := cl_map% 5 7

/-- **`claim_list_last__L7_L5`'s core function is linked to `clRef 5 7`.** -/
theorem cl_linked5_7 : clMap5_7.check Fn.«claim_list_last__L7_L5».core (clRef 5 7) = true := by
  decide +kernel

/-- `claim_list_last__L8_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_8 : Map ClName := cl_map% 5 8

/-- **`claim_list_last__L8_L5`'s core function is linked to `clRef 5 8`.** -/
theorem cl_linked5_8 : clMap5_8.check Fn.«claim_list_last__L8_L5».core (clRef 5 8) = true := by
  decide +kernel

/-- `claim_list_last__L9_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_9 : Map ClName := cl_map% 5 9

/-- **`claim_list_last__L9_L5`'s core function is linked to `clRef 5 9`.** -/
theorem cl_linked5_9 : clMap5_9.check Fn.«claim_list_last__L9_L5».core (clRef 5 9) = true := by
  decide +kernel

/-- `claim_list_last__L10_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_10 : Map ClName := cl_map% 5 10

/-- **`claim_list_last__L10_L5`'s core function is linked to `clRef 5 10`.** -/
theorem cl_linked5_10 : clMap5_10.check Fn.«claim_list_last__L10_L5».core (clRef 5 10) = true := by
  decide +kernel

/-- `claim_list_last__L11_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_11 : Map ClName := cl_map% 5 11

/-- **`claim_list_last__L11_L5`'s core function is linked to `clRef 5 11`.** -/
theorem cl_linked5_11 : clMap5_11.check Fn.«claim_list_last__L11_L5».core (clRef 5 11) = true := by
  decide +kernel

/-- `claim_list_last__L12_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_12 : Map ClName := cl_map% 5 12

/-- **`claim_list_last__L12_L5`'s core function is linked to `clRef 5 12`.** -/
theorem cl_linked5_12 : clMap5_12.check Fn.«claim_list_last__L12_L5».core (clRef 5 12) = true := by
  decide +kernel

/-- `claim_list_last__L13_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_13 : Map ClName := cl_map% 5 13

/-- **`claim_list_last__L13_L5`'s core function is linked to `clRef 5 13`.** -/
theorem cl_linked5_13 : clMap5_13.check Fn.«claim_list_last__L13_L5».core (clRef 5 13) = true := by
  decide +kernel

/-- `claim_list_last__L14_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_14 : Map ClName := cl_map% 5 14

/-- **`claim_list_last__L14_L5`'s core function is linked to `clRef 5 14`.** -/
theorem cl_linked5_14 : clMap5_14.check Fn.«claim_list_last__L14_L5».core (clRef 5 14) = true := by
  decide +kernel

/-- `claim_list_last__L15_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_15 : Map ClName := cl_map% 5 15

/-- **`claim_list_last__L15_L5`'s core function is linked to `clRef 5 15`.** -/
theorem cl_linked5_15 : clMap5_15.check Fn.«claim_list_last__L15_L5».core (clRef 5 15) = true := by
  decide +kernel

/-- `claim_list_last__L16_L5`'s map, computed at elaboration. -/
noncomputable def clMap5_16 : Map ClName := cl_map% 5 16

/-- **`claim_list_last__L16_L5`'s core function is linked to `clRef 5 16`.** -/
theorem cl_linked5_16 : clMap5_16.check Fn.«claim_list_last__L16_L5».core (clRef 5 16) = true := by
  decide +kernel

/-! ## leanPCS statements -/

/-- `claim_list_last__L0_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_0 : Map ClName := cl_map% 3 0

/-- **`claim_list_last__L0_L3`'s core function is linked to `clRef 3 0`.** -/
theorem cl_linked3_0 : clMap3_0.check Fn.«claim_list_last__L0_L3».core (clRef 3 0) = true := by
  decide +kernel

/-- `claim_list_last__L1_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_1 : Map ClName := cl_map% 3 1

/-- **`claim_list_last__L1_L3`'s core function is linked to `clRef 3 1`.** -/
theorem cl_linked3_1 : clMap3_1.check Fn.«claim_list_last__L1_L3».core (clRef 3 1) = true := by
  decide +kernel

/-- `claim_list_last__L2_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_2 : Map ClName := cl_map% 3 2

/-- **`claim_list_last__L2_L3`'s core function is linked to `clRef 3 2`.** -/
theorem cl_linked3_2 : clMap3_2.check Fn.«claim_list_last__L2_L3».core (clRef 3 2) = true := by
  decide +kernel

/-- `claim_list_last__L3_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_3 : Map ClName := cl_map% 3 3

/-- **`claim_list_last__L3_L3`'s core function is linked to `clRef 3 3`.** -/
theorem cl_linked3_3 : clMap3_3.check Fn.«claim_list_last__L3_L3».core (clRef 3 3) = true := by
  decide +kernel

/-- `claim_list_last__L4_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_4 : Map ClName := cl_map% 3 4

/-- **`claim_list_last__L4_L3`'s core function is linked to `clRef 3 4`.** -/
theorem cl_linked3_4 : clMap3_4.check Fn.«claim_list_last__L4_L3».core (clRef 3 4) = true := by
  decide +kernel

/-- `claim_list_last__L5_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_5 : Map ClName := cl_map% 3 5

/-- **`claim_list_last__L5_L3`'s core function is linked to `clRef 3 5`.** -/
theorem cl_linked3_5 : clMap3_5.check Fn.«claim_list_last__L5_L3».core (clRef 3 5) = true := by
  decide +kernel

/-- `claim_list_last__L6_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_6 : Map ClName := cl_map% 3 6

/-- **`claim_list_last__L6_L3`'s core function is linked to `clRef 3 6`.** -/
theorem cl_linked3_6 : clMap3_6.check Fn.«claim_list_last__L6_L3».core (clRef 3 6) = true := by
  decide +kernel

/-- `claim_list_last__L7_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_7 : Map ClName := cl_map% 3 7

/-- **`claim_list_last__L7_L3`'s core function is linked to `clRef 3 7`.** -/
theorem cl_linked3_7 : clMap3_7.check Fn.«claim_list_last__L7_L3».core (clRef 3 7) = true := by
  decide +kernel

/-- `claim_list_last__L8_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_8 : Map ClName := cl_map% 3 8

/-- **`claim_list_last__L8_L3`'s core function is linked to `clRef 3 8`.** -/
theorem cl_linked3_8 : clMap3_8.check Fn.«claim_list_last__L8_L3».core (clRef 3 8) = true := by
  decide +kernel

/-- `claim_list_last__L9_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_9 : Map ClName := cl_map% 3 9

/-- **`claim_list_last__L9_L3`'s core function is linked to `clRef 3 9`.** -/
theorem cl_linked3_9 : clMap3_9.check Fn.«claim_list_last__L9_L3».core (clRef 3 9) = true := by
  decide +kernel

/-- `claim_list_last__L10_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_10 : Map ClName := cl_map% 3 10

/-- **`claim_list_last__L10_L3`'s core function is linked to `clRef 3 10`.** -/
theorem cl_linked3_10 : clMap3_10.check Fn.«claim_list_last__L10_L3».core (clRef 3 10) = true := by
  decide +kernel

/-- `claim_list_last__L11_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_11 : Map ClName := cl_map% 3 11

/-- **`claim_list_last__L11_L3`'s core function is linked to `clRef 3 11`.** -/
theorem cl_linked3_11 : clMap3_11.check Fn.«claim_list_last__L11_L3».core (clRef 3 11) = true := by
  decide +kernel

/-- `claim_list_last__L12_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_12 : Map ClName := cl_map% 3 12

/-- **`claim_list_last__L12_L3`'s core function is linked to `clRef 3 12`.** -/
theorem cl_linked3_12 : clMap3_12.check Fn.«claim_list_last__L12_L3».core (clRef 3 12) = true := by
  decide +kernel

/-- `claim_list_last__L13_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_13 : Map ClName := cl_map% 3 13

/-- **`claim_list_last__L13_L3`'s core function is linked to `clRef 3 13`.** -/
theorem cl_linked3_13 : clMap3_13.check Fn.«claim_list_last__L13_L3».core (clRef 3 13) = true := by
  decide +kernel

/-- `claim_list_last__L14_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_14 : Map ClName := cl_map% 3 14

/-- **`claim_list_last__L14_L3`'s core function is linked to `clRef 3 14`.** -/
theorem cl_linked3_14 : clMap3_14.check Fn.«claim_list_last__L14_L3».core (clRef 3 14) = true := by
  decide +kernel

/-- `claim_list_last__L15_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_15 : Map ClName := cl_map% 3 15

/-- **`claim_list_last__L15_L3`'s core function is linked to `clRef 3 15`.** -/
theorem cl_linked3_15 : clMap3_15.check Fn.«claim_list_last__L15_L3».core (clRef 3 15) = true := by
  decide +kernel

/-- `claim_list_last__L16_L3`'s map, computed at elaboration. -/
noncomputable def clMap3_16 : Map ClName := cl_map% 3 16

/-- **`claim_list_last__L16_L3`'s core function is linked to `clRef 3 16`.** -/
theorem cl_linked3_16 : clMap3_16.check Fn.«claim_list_last__L16_L3».core (clRef 3 16) = true := by
  decide +kernel

/-! ## By index -/

private theorem cl_iff5 (rd : Reader) : ∀ k, k < 17 → ∀ args rets : List E,
    coreProgram.Rel rd (listFns5.last.getD k 0) args rets ↔ ClaimLastM listFns5.cells k rd args rets
  | 0, _ => claimLast_iff_of_linked find% «claim_list_last__L0_L5» cl_linked5_0 rd
  | 1, _ => claimLast_iff_of_linked find% «claim_list_last__L1_L5» cl_linked5_1 rd
  | 2, _ => claimLast_iff_of_linked find% «claim_list_last__L2_L5» cl_linked5_2 rd
  | 3, _ => claimLast_iff_of_linked find% «claim_list_last__L3_L5» cl_linked5_3 rd
  | 4, _ => claimLast_iff_of_linked find% «claim_list_last__L4_L5» cl_linked5_4 rd
  | 5, _ => claimLast_iff_of_linked find% «claim_list_last__L5_L5» cl_linked5_5 rd
  | 6, _ => claimLast_iff_of_linked find% «claim_list_last__L6_L5» cl_linked5_6 rd
  | 7, _ => claimLast_iff_of_linked find% «claim_list_last__L7_L5» cl_linked5_7 rd
  | 8, _ => claimLast_iff_of_linked find% «claim_list_last__L8_L5» cl_linked5_8 rd
  | 9, _ => claimLast_iff_of_linked find% «claim_list_last__L9_L5» cl_linked5_9 rd
  | 10, _ => claimLast_iff_of_linked find% «claim_list_last__L10_L5» cl_linked5_10 rd
  | 11, _ => claimLast_iff_of_linked find% «claim_list_last__L11_L5» cl_linked5_11 rd
  | 12, _ => claimLast_iff_of_linked find% «claim_list_last__L12_L5» cl_linked5_12 rd
  | 13, _ => claimLast_iff_of_linked find% «claim_list_last__L13_L5» cl_linked5_13 rd
  | 14, _ => claimLast_iff_of_linked find% «claim_list_last__L14_L5» cl_linked5_14 rd
  | 15, _ => claimLast_iff_of_linked find% «claim_list_last__L15_L5» cl_linked5_15 rd
  | 16, _ => claimLast_iff_of_linked find% «claim_list_last__L16_L5» cl_linked5_16 rd
  | k + 17, hk => absurd hk (by omega)

private theorem cl_iff3 (rd : Reader) : ∀ k, k < 17 → ∀ args rets : List E,
    coreProgram.Rel rd (listFns3.last.getD k 0) args rets ↔ ClaimLastM listFns3.cells k rd args rets
  | 0, _ => claimLast_iff_of_linked find% «claim_list_last__L0_L3» cl_linked3_0 rd
  | 1, _ => claimLast_iff_of_linked find% «claim_list_last__L1_L3» cl_linked3_1 rd
  | 2, _ => claimLast_iff_of_linked find% «claim_list_last__L2_L3» cl_linked3_2 rd
  | 3, _ => claimLast_iff_of_linked find% «claim_list_last__L3_L3» cl_linked3_3 rd
  | 4, _ => claimLast_iff_of_linked find% «claim_list_last__L4_L3» cl_linked3_4 rd
  | 5, _ => claimLast_iff_of_linked find% «claim_list_last__L5_L3» cl_linked3_5 rd
  | 6, _ => claimLast_iff_of_linked find% «claim_list_last__L6_L3» cl_linked3_6 rd
  | 7, _ => claimLast_iff_of_linked find% «claim_list_last__L7_L3» cl_linked3_7 rd
  | 8, _ => claimLast_iff_of_linked find% «claim_list_last__L8_L3» cl_linked3_8 rd
  | 9, _ => claimLast_iff_of_linked find% «claim_list_last__L9_L3» cl_linked3_9 rd
  | 10, _ => claimLast_iff_of_linked find% «claim_list_last__L10_L3» cl_linked3_10 rd
  | 11, _ => claimLast_iff_of_linked find% «claim_list_last__L11_L3» cl_linked3_11 rd
  | 12, _ => claimLast_iff_of_linked find% «claim_list_last__L12_L3» cl_linked3_12 rd
  | 13, _ => claimLast_iff_of_linked find% «claim_list_last__L13_L3» cl_linked3_13 rd
  | 14, _ => claimLast_iff_of_linked find% «claim_list_last__L14_L3» cl_linked3_14 rd
  | 15, _ => claimLast_iff_of_linked find% «claim_list_last__L15_L3» cl_linked3_15 rd
  | 16, _ => claimLast_iff_of_linked find% «claim_list_last__L16_L3» cl_linked3_16 rd
  | k + 17, hk => absurd hk (by omega)

/-- **`claim_list_last`'s specializations at a compiled size, by index.** -/
theorem cl_iff {W : ListFns} (hW : W ∈ listFnsAll) (rd : Reader) : ∀ k, k < 17 → ∀ args rets : List E,
    coreProgram.Rel rd (W.last.getD k 0) args rets ↔ ClaimLastM W.cells k rd args rets :=
  forall_listFnsAll (p := fun W => ∀ k, k < 17 → ∀ args rets : List E,
    coreProgram.Rel rd (W.last.getD k 0) args rets ↔ ClaimLastM W.cells k rd args rets)
    (cl_iff5 rd) (cl_iff3 rd) W hW

end
end LeanVM.Guest.B1.Digest
