module

public import NativeVm.Equiv.LayoutBuild
public import NativeVm.Equiv.BusPure
public import NativeVm.Model.Tables
public import Spec.Verifier.Lib

/-!
# The table sumcheck's pure steps: the model's are the statement's

Through `EW.toE`: the tables' weights at the point (`tableWeights_toSpec`) and the column claims of
the tables' evaluations (`tableColumnClaims_filterMap_toSpec`), after dropping virtual claims with
no placement.
-/

@[expose] public section

namespace NativeVm.Model

open NativeVm.Equiv LeanVM.Parameters LeanVM.Protocol

/-- An option read through `EW.toE`, a missing one `0`. -/
theorem toE_optionGetD (o : Option EW) : (o.getD 0).toE = (o.map EW.toE).getD 0 := by
  cases o <;> simp

/-- `tableWeights`. -/
theorem tableWeights_toSpec (heights : Array ℕ) (eq point : Array EW) :
    (tableWeights heights eq point).toList.map EW.toE =
      Verifier.tableWeights heights.toList (eq.toList.map EW.toE) (point.toList.map EW.toE) := by
  unfold tableWeights Verifier.tableWeights
  rw [← Array.foldl_toList, foldl_hom (fun a : Array EW ↦ a.toList.map EW.toE)
    (Prod.map EW.toE id) (g := fun weights (p : E × ℕ) ↦ List.zipWith (fun weight height ↦
      weight * if p.2 < height then 1 + (eq.toList.map EW.toE).getD p.2 0 + p.1 else p.1)
        weights heights.toList)]
  · simp [Array.toList_zipIdx, List.zipIdx_map]
  · intro w p
    simp only [Array.toList_zipWith, List.map_zipWith, List.zipWith_map_left]
    congr 1; funext x y
    by_cases hy : p.2 < y <;> simp [hy, toE_optionGetD]

/-- A table's point and evaluations as the statement's. -/
def convEval (e : Array EW × Array EW) : List E × List E :=
  (e.1.toList.map EW.toE, e.2.toList.map EW.toE)

/-- The model's unfiltered table claims are the statement's. -/
theorem rawTableColumnClaims_toSpec (evaluations : Array (Array EW × Array EW)) :
    (rawTableColumnClaims evaluations).toList.map ColumnClaimW.toSpec =
      Verifier.tableColumnClaims (evaluations.toList.map convEval) := by
  simp [rawTableColumnClaims, Verifier.tableColumnClaims, globalColumnBasesW, ColumnClaimW.toSpec,
    Array.toList_flatMap, List.map_flatMap, List.zip_map_right, List.flatMap_map,
    Array.toList_zipIdx, List.zipIdx_map, Function.comp_def, convEval]

/-- Skipping a virtual table's claim before stacking does not change the stack claims. -/
theorem tableColumnClaims_filterMap_toSpec (evaluations : Array (Array EW × Array EW))
    (layout : LayoutW) (bytecode : List K)
    (hvirtual : ∀ c, isVirtualColumn c = true → (layout.placements[c]?).getD none = none) :
    ((tableColumnClaims evaluations).toList.map ColumnClaimW.toSpec).filterMap
        (·.onStack (layout.toSpec bytecode)) =
      (Verifier.tableColumnClaims (evaluations.toList.map convEval)).filterMap
        (·.onStack (layout.toSpec bytecode)) := by
  rw [← rawTableColumnClaims_toSpec, tableColumnClaims, Array.toList_filter]
  generalize (rawTableColumnClaims evaluations).toList = claims
  induction claims with
  | nil => rfl
  | cons c cs ih =>
    cases hv : isVirtualColumn c.column
    · simp [hv, List.filterMap_cons, ih]
    · have hnone : c.toSpec.onStack (layout.toSpec bytecode) = none := by
        simp [Verifier.ColumnClaim.onStack, LayoutW.toSpec, ColumnClaimW.toSpec,
          List.getD_eq_getElem?_getD, hvirtual c.column hv]
      simp [hv, hnone, ih]

/-- `extract` as `drop` then `take`. -/
theorem toList_extract' {α : Type} (a : Array α) (i j : ℕ) :
    (a.extract i j).toList = (a.toList.drop i).take (j - i) := by
  simp [Array.toList_extract, List.extract_eq_take_drop]

end NativeVm.Model
