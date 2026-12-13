/-
  Guest.Functions.Digest.ChildLast

  The function level for `child_claim_list_last__L{k}`: the last claims of a child's claim list, read at hinted
  indices and hashed.
-/

module

public import Guest.Functions.Digest.ChildLastRef
public import Guest.Functions.Digest.ChildListDefs
public import Guest.Functions.Common.Basic
public import Guest.Data.NameStrings
public import Guest.CoreData
import Guest.Functions.Common.Find
import Common.KernelRfl
meta import Guest.Ref.Elab
meta import Guest.Functions.Digest.ChildLastRef

/-!
# `child_claim_list_last__L{k}`, linked

Each specialization, `k ≤ 16` claims, is its reference function `cclRef k` (`ccl_linked{k}`, one
kernel evaluation of the link check against the map `ccl_map%` computes at elaboration), so its core
relation is `ChildLastM k` (`child_claim_list_last{k}_iff`; `ccl_iff` by its index in `cclNames`).
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open Common.Parameters

meta section

deriving instance Lean.ToExpr for CcName

/-- `ccl_map% k`: the map of `child_claim_list_last__L{k}`'s core function and `cclRef k`, as a
literal. -/
syntax (name := cclMapStx) "ccl_map% " num : term

open Lean Elab Term in
def elabCclMap : TermElab := fun stx _ => do
  let k := stx[1].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn s!"child_claim_list_last__L{k}") "core"
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) (cclRef k))

end

attribute [local term_elab cclMapStx] elabCclMap

open LeanVM.Parameters LeanVM.Semantics
open Common.Parameters

@[expose] public section

/-- `child_claim_list_last__L0`'s map, computed at elaboration. -/
noncomputable def cclMap0 : Map CcName := ccl_map% 0

/-- **`child_claim_list_last__L0`'s core function is linked to `cclRef 0`.** -/
theorem ccl_linked0 : cclMap0.check Fn.«child_claim_list_last__L0».core (cclRef 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L0`'s core IR is its meaning.** -/
theorem child_claim_list_last0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L0» args rets ↔ ChildLastM 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L0»)
    (f := fn% «child_claim_list_last__L0») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked0 _ _).trans (cclRef_sem 0 rd _ _)

/-- `child_claim_list_last__L1`'s map, computed at elaboration. -/
noncomputable def cclMap1 : Map CcName := ccl_map% 1

/-- **`child_claim_list_last__L1`'s core function is linked to `cclRef 1`.** -/
theorem ccl_linked1 : cclMap1.check Fn.«child_claim_list_last__L1».core (cclRef 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L1`'s core IR is its meaning.** -/
theorem child_claim_list_last1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L1» args rets ↔ ChildLastM 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L1»)
    (f := fn% «child_claim_list_last__L1») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked1 _ _).trans (cclRef_sem 1 rd _ _)

/-- `child_claim_list_last__L2`'s map, computed at elaboration. -/
noncomputable def cclMap2 : Map CcName := ccl_map% 2

/-- **`child_claim_list_last__L2`'s core function is linked to `cclRef 2`.** -/
theorem ccl_linked2 : cclMap2.check Fn.«child_claim_list_last__L2».core (cclRef 2) = true := by
  decide +kernel

/-- **`child_claim_list_last__L2`'s core IR is its meaning.** -/
theorem child_claim_list_last2_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L2» args rets ↔ ChildLastM 2 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L2»)
    (f := fn% «child_claim_list_last__L2») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked2 _ _).trans (cclRef_sem 2 rd _ _)

/-- `child_claim_list_last__L3`'s map, computed at elaboration. -/
noncomputable def cclMap3 : Map CcName := ccl_map% 3

/-- **`child_claim_list_last__L3`'s core function is linked to `cclRef 3`.** -/
theorem ccl_linked3 : cclMap3.check Fn.«child_claim_list_last__L3».core (cclRef 3) = true := by
  decide +kernel

/-- **`child_claim_list_last__L3`'s core IR is its meaning.** -/
theorem child_claim_list_last3_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L3» args rets ↔ ChildLastM 3 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L3»)
    (f := fn% «child_claim_list_last__L3») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked3 _ _).trans (cclRef_sem 3 rd _ _)

/-- `child_claim_list_last__L4`'s map, computed at elaboration. -/
noncomputable def cclMap4 : Map CcName := ccl_map% 4

/-- **`child_claim_list_last__L4`'s core function is linked to `cclRef 4`.** -/
theorem ccl_linked4 : cclMap4.check Fn.«child_claim_list_last__L4».core (cclRef 4) = true := by
  decide +kernel

/-- **`child_claim_list_last__L4`'s core IR is its meaning.** -/
theorem child_claim_list_last4_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L4» args rets ↔ ChildLastM 4 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L4»)
    (f := fn% «child_claim_list_last__L4») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked4 _ _).trans (cclRef_sem 4 rd _ _)

/-- `child_claim_list_last__L5`'s map, computed at elaboration. -/
noncomputable def cclMap5 : Map CcName := ccl_map% 5

/-- **`child_claim_list_last__L5`'s core function is linked to `cclRef 5`.** -/
theorem ccl_linked5 : cclMap5.check Fn.«child_claim_list_last__L5».core (cclRef 5) = true := by
  decide +kernel

/-- **`child_claim_list_last__L5`'s core IR is its meaning.** -/
theorem child_claim_list_last5_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L5» args rets ↔ ChildLastM 5 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L5»)
    (f := fn% «child_claim_list_last__L5») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked5 _ _).trans (cclRef_sem 5 rd _ _)

/-- `child_claim_list_last__L6`'s map, computed at elaboration. -/
noncomputable def cclMap6 : Map CcName := ccl_map% 6

/-- **`child_claim_list_last__L6`'s core function is linked to `cclRef 6`.** -/
theorem ccl_linked6 : cclMap6.check Fn.«child_claim_list_last__L6».core (cclRef 6) = true := by
  decide +kernel

/-- **`child_claim_list_last__L6`'s core IR is its meaning.** -/
theorem child_claim_list_last6_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L6» args rets ↔ ChildLastM 6 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L6»)
    (f := fn% «child_claim_list_last__L6») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked6 _ _).trans (cclRef_sem 6 rd _ _)

/-- `child_claim_list_last__L7`'s map, computed at elaboration. -/
noncomputable def cclMap7 : Map CcName := ccl_map% 7

/-- **`child_claim_list_last__L7`'s core function is linked to `cclRef 7`.** -/
theorem ccl_linked7 : cclMap7.check Fn.«child_claim_list_last__L7».core (cclRef 7) = true := by
  decide +kernel

/-- **`child_claim_list_last__L7`'s core IR is its meaning.** -/
theorem child_claim_list_last7_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L7» args rets ↔ ChildLastM 7 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L7»)
    (f := fn% «child_claim_list_last__L7») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked7 _ _).trans (cclRef_sem 7 rd _ _)

/-- `child_claim_list_last__L8`'s map, computed at elaboration. -/
noncomputable def cclMap8 : Map CcName := ccl_map% 8

/-- **`child_claim_list_last__L8`'s core function is linked to `cclRef 8`.** -/
theorem ccl_linked8 : cclMap8.check Fn.«child_claim_list_last__L8».core (cclRef 8) = true := by
  decide +kernel

/-- **`child_claim_list_last__L8`'s core IR is its meaning.** -/
theorem child_claim_list_last8_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L8» args rets ↔ ChildLastM 8 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L8»)
    (f := fn% «child_claim_list_last__L8») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked8 _ _).trans (cclRef_sem 8 rd _ _)

/-- `child_claim_list_last__L9`'s map, computed at elaboration. -/
noncomputable def cclMap9 : Map CcName := ccl_map% 9

/-- **`child_claim_list_last__L9`'s core function is linked to `cclRef 9`.** -/
theorem ccl_linked9 : cclMap9.check Fn.«child_claim_list_last__L9».core (cclRef 9) = true := by
  decide +kernel

/-- **`child_claim_list_last__L9`'s core IR is its meaning.** -/
theorem child_claim_list_last9_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L9» args rets ↔ ChildLastM 9 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L9»)
    (f := fn% «child_claim_list_last__L9») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked9 _ _).trans (cclRef_sem 9 rd _ _)

/-- `child_claim_list_last__L10`'s map, computed at elaboration. -/
noncomputable def cclMap10 : Map CcName := ccl_map% 10

/-- **`child_claim_list_last__L10`'s core function is linked to `cclRef 10`.** -/
theorem ccl_linked10 : cclMap10.check Fn.«child_claim_list_last__L10».core (cclRef 10) = true := by
  decide +kernel

/-- **`child_claim_list_last__L10`'s core IR is its meaning.** -/
theorem child_claim_list_last10_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L10» args rets ↔ ChildLastM 10 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L10»)
    (f := fn% «child_claim_list_last__L10») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked10 _ _).trans (cclRef_sem 10 rd _ _)

/-- `child_claim_list_last__L11`'s map, computed at elaboration. -/
noncomputable def cclMap11 : Map CcName := ccl_map% 11

/-- **`child_claim_list_last__L11`'s core function is linked to `cclRef 11`.** -/
theorem ccl_linked11 : cclMap11.check Fn.«child_claim_list_last__L11».core (cclRef 11) = true := by
  decide +kernel

/-- **`child_claim_list_last__L11`'s core IR is its meaning.** -/
theorem child_claim_list_last11_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L11» args rets ↔ ChildLastM 11 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L11»)
    (f := fn% «child_claim_list_last__L11») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked11 _ _).trans (cclRef_sem 11 rd _ _)

/-- `child_claim_list_last__L12`'s map, computed at elaboration. -/
noncomputable def cclMap12 : Map CcName := ccl_map% 12

/-- **`child_claim_list_last__L12`'s core function is linked to `cclRef 12`.** -/
theorem ccl_linked12 : cclMap12.check Fn.«child_claim_list_last__L12».core (cclRef 12) = true := by
  decide +kernel

/-- **`child_claim_list_last__L12`'s core IR is its meaning.** -/
theorem child_claim_list_last12_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L12» args rets ↔ ChildLastM 12 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L12»)
    (f := fn% «child_claim_list_last__L12») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked12 _ _).trans (cclRef_sem 12 rd _ _)

/-- `child_claim_list_last__L13`'s map, computed at elaboration. -/
noncomputable def cclMap13 : Map CcName := ccl_map% 13

/-- **`child_claim_list_last__L13`'s core function is linked to `cclRef 13`.** -/
theorem ccl_linked13 : cclMap13.check Fn.«child_claim_list_last__L13».core (cclRef 13) = true := by
  decide +kernel

/-- **`child_claim_list_last__L13`'s core IR is its meaning.** -/
theorem child_claim_list_last13_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L13» args rets ↔ ChildLastM 13 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L13»)
    (f := fn% «child_claim_list_last__L13») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked13 _ _).trans (cclRef_sem 13 rd _ _)

/-- `child_claim_list_last__L14`'s map, computed at elaboration. -/
noncomputable def cclMap14 : Map CcName := ccl_map% 14

/-- **`child_claim_list_last__L14`'s core function is linked to `cclRef 14`.** -/
theorem ccl_linked14 : cclMap14.check Fn.«child_claim_list_last__L14».core (cclRef 14) = true := by
  decide +kernel

/-- **`child_claim_list_last__L14`'s core IR is its meaning.** -/
theorem child_claim_list_last14_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L14» args rets ↔ ChildLastM 14 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L14»)
    (f := fn% «child_claim_list_last__L14») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked14 _ _).trans (cclRef_sem 14 rd _ _)

/-- `child_claim_list_last__L15`'s map, computed at elaboration. -/
noncomputable def cclMap15 : Map CcName := ccl_map% 15

/-- **`child_claim_list_last__L15`'s core function is linked to `cclRef 15`.** -/
theorem ccl_linked15 : cclMap15.check Fn.«child_claim_list_last__L15».core (cclRef 15) = true := by
  decide +kernel

/-- **`child_claim_list_last__L15`'s core IR is its meaning.** -/
theorem child_claim_list_last15_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L15» args rets ↔ ChildLastM 15 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L15»)
    (f := fn% «child_claim_list_last__L15») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked15 _ _).trans (cclRef_sem 15 rd _ _)

/-- `child_claim_list_last__L16`'s map, computed at elaboration. -/
noncomputable def cclMap16 : Map CcName := ccl_map% 16

/-- **`child_claim_list_last__L16`'s core function is linked to `cclRef 16`.** -/
theorem ccl_linked16 : cclMap16.check Fn.«child_claim_list_last__L16».core (cclRef 16) = true := by
  decide +kernel

/-- **`child_claim_list_last__L16`'s core IR is its meaning.** -/
theorem child_claim_list_last16_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L16» args rets ↔ ChildLastM 16 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L16»)
    (f := fn% «child_claim_list_last__L16») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked16 _ _).trans (cclRef_sem 16 rd _ _)

/-- **`child_claim_list_last`'s specializations, by index.** -/
theorem ccl_iff (rd : Reader) : ∀ k, k < 17 → ∀ args rets : List E,
    coreProgram.Rel rd (cclNames.getD k 0) args rets ↔ ChildLastM k rd args rets
  | 0, _ => child_claim_list_last0_iff rd
  | 1, _ => child_claim_list_last1_iff rd
  | 2, _ => child_claim_list_last2_iff rd
  | 3, _ => child_claim_list_last3_iff rd
  | 4, _ => child_claim_list_last4_iff rd
  | 5, _ => child_claim_list_last5_iff rd
  | 6, _ => child_claim_list_last6_iff rd
  | 7, _ => child_claim_list_last7_iff rd
  | 8, _ => child_claim_list_last8_iff rd
  | 9, _ => child_claim_list_last9_iff rd
  | 10, _ => child_claim_list_last10_iff rd
  | 11, _ => child_claim_list_last11_iff rd
  | 12, _ => child_claim_list_last12_iff rd
  | 13, _ => child_claim_list_last13_iff rd
  | 14, _ => child_claim_list_last14_iff rd
  | 15, _ => child_claim_list_last15_iff rd
  | 16, _ => child_claim_list_last16_iff rd
  | k + 17, hk => absurd hk (by omega)

end
end LeanVM.Guest.Functions.Digest
