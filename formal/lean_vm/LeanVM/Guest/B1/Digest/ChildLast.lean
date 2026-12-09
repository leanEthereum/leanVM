/-
  LeanVM.Guest.B1.Digest.ChildLast

  B1 for `child_claim_list_last__L{k}_L{f}`: the last claims of a child's claim list, read at hinted
  indices and hashed.
-/

module

public import LeanVM.Guest.B1.Digest.ChildLastRef
public import LeanVM.Guest.B1.Digest.ChildListDefs
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Digest.ChildLastRef

/-!
# `child_claim_list_last__L{k}_L{f}`, linked

Each specialization, `k ≤ 16` claims and `fresh = f`, is its reference function `cclRef k f`
(`ccl_linked{k}_{f}`, one kernel evaluation of the link check against the map `ccl_map%` computes at
elaboration), so its core relation is `ChildLastM k f` (`child_claim_list_last{k}_{f}_iff`;
`ccl_iff` by its index in `cclNames`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for CcName

/-- `ccl_map% k f`: the map of `child_claim_list_last__L{k}_L{f}`'s core function and `cclRef k f`,
as a literal. -/
syntax (name := cclMapStx) "ccl_map% " num num : term

open Lean Elab Term in
def elabCclMap : TermElab := fun stx _ => do
  let k := stx[1].isNatLit?.getD 0
  let f := stx[2].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn s!"child_claim_list_last__L{k}_L{f}") "core"
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) (cclRef k f))

end

attribute [local term_elab cclMapStx] elabCclMap

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- `child_claim_list_last__L0_L0`'s map, computed at elaboration. -/
noncomputable def cclMap0_0 : Map CcName := ccl_map% 0 0

/-- **`child_claim_list_last__L0_L0`'s core function is linked to `cclRef 0 0`.** -/
theorem ccl_linked0_0 :
    cclMap0_0.check Fn.«child_claim_list_last__L0_L0».core
      (cclRef 0 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L0_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last0_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L0_L0» args rets ↔ ChildLastM 0 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L0_L0») (f := fn% «child_claim_list_last__L0_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked0_0 _ _).trans (cclRef_sem 0 0 rd _ _)

/-- `child_claim_list_last__L1_L0`'s map, computed at elaboration. -/
noncomputable def cclMap1_0 : Map CcName := ccl_map% 1 0

/-- **`child_claim_list_last__L1_L0`'s core function is linked to `cclRef 1 0`.** -/
theorem ccl_linked1_0 :
    cclMap1_0.check Fn.«child_claim_list_last__L1_L0».core
      (cclRef 1 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L1_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last1_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L1_L0» args rets ↔ ChildLastM 1 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L1_L0») (f := fn% «child_claim_list_last__L1_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked1_0 _ _).trans (cclRef_sem 1 0 rd _ _)

/-- `child_claim_list_last__L2_L0`'s map, computed at elaboration. -/
noncomputable def cclMap2_0 : Map CcName := ccl_map% 2 0

/-- **`child_claim_list_last__L2_L0`'s core function is linked to `cclRef 2 0`.** -/
theorem ccl_linked2_0 :
    cclMap2_0.check Fn.«child_claim_list_last__L2_L0».core
      (cclRef 2 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L2_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last2_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L2_L0» args rets ↔ ChildLastM 2 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L2_L0») (f := fn% «child_claim_list_last__L2_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked2_0 _ _).trans (cclRef_sem 2 0 rd _ _)

/-- `child_claim_list_last__L3_L0`'s map, computed at elaboration. -/
noncomputable def cclMap3_0 : Map CcName := ccl_map% 3 0

/-- **`child_claim_list_last__L3_L0`'s core function is linked to `cclRef 3 0`.** -/
theorem ccl_linked3_0 :
    cclMap3_0.check Fn.«child_claim_list_last__L3_L0».core
      (cclRef 3 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L3_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last3_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L3_L0» args rets ↔ ChildLastM 3 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L3_L0») (f := fn% «child_claim_list_last__L3_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked3_0 _ _).trans (cclRef_sem 3 0 rd _ _)

/-- `child_claim_list_last__L4_L0`'s map, computed at elaboration. -/
noncomputable def cclMap4_0 : Map CcName := ccl_map% 4 0

/-- **`child_claim_list_last__L4_L0`'s core function is linked to `cclRef 4 0`.** -/
theorem ccl_linked4_0 :
    cclMap4_0.check Fn.«child_claim_list_last__L4_L0».core
      (cclRef 4 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L4_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last4_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L4_L0» args rets ↔ ChildLastM 4 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L4_L0») (f := fn% «child_claim_list_last__L4_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked4_0 _ _).trans (cclRef_sem 4 0 rd _ _)

/-- `child_claim_list_last__L5_L0`'s map, computed at elaboration. -/
noncomputable def cclMap5_0 : Map CcName := ccl_map% 5 0

/-- **`child_claim_list_last__L5_L0`'s core function is linked to `cclRef 5 0`.** -/
theorem ccl_linked5_0 :
    cclMap5_0.check Fn.«child_claim_list_last__L5_L0».core
      (cclRef 5 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L5_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last5_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L5_L0» args rets ↔ ChildLastM 5 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L5_L0») (f := fn% «child_claim_list_last__L5_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked5_0 _ _).trans (cclRef_sem 5 0 rd _ _)

/-- `child_claim_list_last__L6_L0`'s map, computed at elaboration. -/
noncomputable def cclMap6_0 : Map CcName := ccl_map% 6 0

/-- **`child_claim_list_last__L6_L0`'s core function is linked to `cclRef 6 0`.** -/
theorem ccl_linked6_0 :
    cclMap6_0.check Fn.«child_claim_list_last__L6_L0».core
      (cclRef 6 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L6_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last6_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L6_L0» args rets ↔ ChildLastM 6 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L6_L0») (f := fn% «child_claim_list_last__L6_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked6_0 _ _).trans (cclRef_sem 6 0 rd _ _)

/-- `child_claim_list_last__L7_L0`'s map, computed at elaboration. -/
noncomputable def cclMap7_0 : Map CcName := ccl_map% 7 0

/-- **`child_claim_list_last__L7_L0`'s core function is linked to `cclRef 7 0`.** -/
theorem ccl_linked7_0 :
    cclMap7_0.check Fn.«child_claim_list_last__L7_L0».core
      (cclRef 7 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L7_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last7_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L7_L0» args rets ↔ ChildLastM 7 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L7_L0») (f := fn% «child_claim_list_last__L7_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked7_0 _ _).trans (cclRef_sem 7 0 rd _ _)

/-- `child_claim_list_last__L8_L0`'s map, computed at elaboration. -/
noncomputable def cclMap8_0 : Map CcName := ccl_map% 8 0

/-- **`child_claim_list_last__L8_L0`'s core function is linked to `cclRef 8 0`.** -/
theorem ccl_linked8_0 :
    cclMap8_0.check Fn.«child_claim_list_last__L8_L0».core
      (cclRef 8 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L8_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last8_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L8_L0» args rets ↔ ChildLastM 8 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L8_L0») (f := fn% «child_claim_list_last__L8_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked8_0 _ _).trans (cclRef_sem 8 0 rd _ _)

/-- `child_claim_list_last__L9_L0`'s map, computed at elaboration. -/
noncomputable def cclMap9_0 : Map CcName := ccl_map% 9 0

/-- **`child_claim_list_last__L9_L0`'s core function is linked to `cclRef 9 0`.** -/
theorem ccl_linked9_0 :
    cclMap9_0.check Fn.«child_claim_list_last__L9_L0».core
      (cclRef 9 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L9_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last9_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L9_L0» args rets ↔ ChildLastM 9 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L9_L0») (f := fn% «child_claim_list_last__L9_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked9_0 _ _).trans (cclRef_sem 9 0 rd _ _)

/-- `child_claim_list_last__L10_L0`'s map, computed at elaboration. -/
noncomputable def cclMap10_0 : Map CcName := ccl_map% 10 0

/-- **`child_claim_list_last__L10_L0`'s core function is linked to `cclRef 10 0`.** -/
theorem ccl_linked10_0 :
    cclMap10_0.check Fn.«child_claim_list_last__L10_L0».core
      (cclRef 10 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L10_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last10_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L10_L0» args rets ↔ ChildLastM 10 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L10_L0») (f := fn% «child_claim_list_last__L10_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked10_0 _ _).trans (cclRef_sem 10 0 rd _ _)

/-- `child_claim_list_last__L11_L0`'s map, computed at elaboration. -/
noncomputable def cclMap11_0 : Map CcName := ccl_map% 11 0

/-- **`child_claim_list_last__L11_L0`'s core function is linked to `cclRef 11 0`.** -/
theorem ccl_linked11_0 :
    cclMap11_0.check Fn.«child_claim_list_last__L11_L0».core
      (cclRef 11 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L11_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last11_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L11_L0» args rets ↔ ChildLastM 11 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L11_L0») (f := fn% «child_claim_list_last__L11_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked11_0 _ _).trans (cclRef_sem 11 0 rd _ _)

/-- `child_claim_list_last__L12_L0`'s map, computed at elaboration. -/
noncomputable def cclMap12_0 : Map CcName := ccl_map% 12 0

/-- **`child_claim_list_last__L12_L0`'s core function is linked to `cclRef 12 0`.** -/
theorem ccl_linked12_0 :
    cclMap12_0.check Fn.«child_claim_list_last__L12_L0».core
      (cclRef 12 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L12_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last12_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L12_L0» args rets ↔ ChildLastM 12 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L12_L0») (f := fn% «child_claim_list_last__L12_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked12_0 _ _).trans (cclRef_sem 12 0 rd _ _)

/-- `child_claim_list_last__L13_L0`'s map, computed at elaboration. -/
noncomputable def cclMap13_0 : Map CcName := ccl_map% 13 0

/-- **`child_claim_list_last__L13_L0`'s core function is linked to `cclRef 13 0`.** -/
theorem ccl_linked13_0 :
    cclMap13_0.check Fn.«child_claim_list_last__L13_L0».core
      (cclRef 13 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L13_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last13_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L13_L0» args rets ↔ ChildLastM 13 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L13_L0») (f := fn% «child_claim_list_last__L13_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked13_0 _ _).trans (cclRef_sem 13 0 rd _ _)

/-- `child_claim_list_last__L14_L0`'s map, computed at elaboration. -/
noncomputable def cclMap14_0 : Map CcName := ccl_map% 14 0

/-- **`child_claim_list_last__L14_L0`'s core function is linked to `cclRef 14 0`.** -/
theorem ccl_linked14_0 :
    cclMap14_0.check Fn.«child_claim_list_last__L14_L0».core
      (cclRef 14 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L14_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last14_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L14_L0» args rets ↔ ChildLastM 14 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L14_L0») (f := fn% «child_claim_list_last__L14_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked14_0 _ _).trans (cclRef_sem 14 0 rd _ _)

/-- `child_claim_list_last__L15_L0`'s map, computed at elaboration. -/
noncomputable def cclMap15_0 : Map CcName := ccl_map% 15 0

/-- **`child_claim_list_last__L15_L0`'s core function is linked to `cclRef 15 0`.** -/
theorem ccl_linked15_0 :
    cclMap15_0.check Fn.«child_claim_list_last__L15_L0».core
      (cclRef 15 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L15_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last15_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L15_L0» args rets ↔ ChildLastM 15 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L15_L0») (f := fn% «child_claim_list_last__L15_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked15_0 _ _).trans (cclRef_sem 15 0 rd _ _)

/-- `child_claim_list_last__L16_L0`'s map, computed at elaboration. -/
noncomputable def cclMap16_0 : Map CcName := ccl_map% 16 0

/-- **`child_claim_list_last__L16_L0`'s core function is linked to `cclRef 16 0`.** -/
theorem ccl_linked16_0 :
    cclMap16_0.check Fn.«child_claim_list_last__L16_L0».core
      (cclRef 16 0) = true := by
  decide +kernel

/-- **`child_claim_list_last__L16_L0`'s core IR is its meaning.** -/
theorem child_claim_list_last16_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L16_L0» args rets ↔ ChildLastM 16 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L16_L0») (f := fn% «child_claim_list_last__L16_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked16_0 _ _).trans (cclRef_sem 16 0 rd _ _)

/-- `child_claim_list_last__L0_L1`'s map, computed at elaboration. -/
noncomputable def cclMap0_1 : Map CcName := ccl_map% 0 1

/-- **`child_claim_list_last__L0_L1`'s core function is linked to `cclRef 0 1`.** -/
theorem ccl_linked0_1 :
    cclMap0_1.check Fn.«child_claim_list_last__L0_L1».core
      (cclRef 0 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L0_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last0_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L0_L1» args rets ↔ ChildLastM 0 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L0_L1») (f := fn% «child_claim_list_last__L0_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked0_1 _ _).trans (cclRef_sem 0 1 rd _ _)

/-- `child_claim_list_last__L1_L1`'s map, computed at elaboration. -/
noncomputable def cclMap1_1 : Map CcName := ccl_map% 1 1

/-- **`child_claim_list_last__L1_L1`'s core function is linked to `cclRef 1 1`.** -/
theorem ccl_linked1_1 :
    cclMap1_1.check Fn.«child_claim_list_last__L1_L1».core
      (cclRef 1 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L1_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last1_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L1_L1» args rets ↔ ChildLastM 1 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L1_L1») (f := fn% «child_claim_list_last__L1_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked1_1 _ _).trans (cclRef_sem 1 1 rd _ _)

/-- `child_claim_list_last__L2_L1`'s map, computed at elaboration. -/
noncomputable def cclMap2_1 : Map CcName := ccl_map% 2 1

/-- **`child_claim_list_last__L2_L1`'s core function is linked to `cclRef 2 1`.** -/
theorem ccl_linked2_1 :
    cclMap2_1.check Fn.«child_claim_list_last__L2_L1».core
      (cclRef 2 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L2_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last2_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L2_L1» args rets ↔ ChildLastM 2 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L2_L1») (f := fn% «child_claim_list_last__L2_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked2_1 _ _).trans (cclRef_sem 2 1 rd _ _)

/-- `child_claim_list_last__L3_L1`'s map, computed at elaboration. -/
noncomputable def cclMap3_1 : Map CcName := ccl_map% 3 1

/-- **`child_claim_list_last__L3_L1`'s core function is linked to `cclRef 3 1`.** -/
theorem ccl_linked3_1 :
    cclMap3_1.check Fn.«child_claim_list_last__L3_L1».core
      (cclRef 3 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L3_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last3_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L3_L1» args rets ↔ ChildLastM 3 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L3_L1») (f := fn% «child_claim_list_last__L3_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked3_1 _ _).trans (cclRef_sem 3 1 rd _ _)

/-- `child_claim_list_last__L4_L1`'s map, computed at elaboration. -/
noncomputable def cclMap4_1 : Map CcName := ccl_map% 4 1

/-- **`child_claim_list_last__L4_L1`'s core function is linked to `cclRef 4 1`.** -/
theorem ccl_linked4_1 :
    cclMap4_1.check Fn.«child_claim_list_last__L4_L1».core
      (cclRef 4 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L4_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last4_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L4_L1» args rets ↔ ChildLastM 4 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L4_L1») (f := fn% «child_claim_list_last__L4_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked4_1 _ _).trans (cclRef_sem 4 1 rd _ _)

/-- `child_claim_list_last__L5_L1`'s map, computed at elaboration. -/
noncomputable def cclMap5_1 : Map CcName := ccl_map% 5 1

/-- **`child_claim_list_last__L5_L1`'s core function is linked to `cclRef 5 1`.** -/
theorem ccl_linked5_1 :
    cclMap5_1.check Fn.«child_claim_list_last__L5_L1».core
      (cclRef 5 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L5_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last5_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L5_L1» args rets ↔ ChildLastM 5 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L5_L1») (f := fn% «child_claim_list_last__L5_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked5_1 _ _).trans (cclRef_sem 5 1 rd _ _)

/-- `child_claim_list_last__L6_L1`'s map, computed at elaboration. -/
noncomputable def cclMap6_1 : Map CcName := ccl_map% 6 1

/-- **`child_claim_list_last__L6_L1`'s core function is linked to `cclRef 6 1`.** -/
theorem ccl_linked6_1 :
    cclMap6_1.check Fn.«child_claim_list_last__L6_L1».core
      (cclRef 6 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L6_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last6_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L6_L1» args rets ↔ ChildLastM 6 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L6_L1») (f := fn% «child_claim_list_last__L6_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked6_1 _ _).trans (cclRef_sem 6 1 rd _ _)

/-- `child_claim_list_last__L7_L1`'s map, computed at elaboration. -/
noncomputable def cclMap7_1 : Map CcName := ccl_map% 7 1

/-- **`child_claim_list_last__L7_L1`'s core function is linked to `cclRef 7 1`.** -/
theorem ccl_linked7_1 :
    cclMap7_1.check Fn.«child_claim_list_last__L7_L1».core
      (cclRef 7 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L7_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last7_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L7_L1» args rets ↔ ChildLastM 7 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L7_L1») (f := fn% «child_claim_list_last__L7_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked7_1 _ _).trans (cclRef_sem 7 1 rd _ _)

/-- `child_claim_list_last__L8_L1`'s map, computed at elaboration. -/
noncomputable def cclMap8_1 : Map CcName := ccl_map% 8 1

/-- **`child_claim_list_last__L8_L1`'s core function is linked to `cclRef 8 1`.** -/
theorem ccl_linked8_1 :
    cclMap8_1.check Fn.«child_claim_list_last__L8_L1».core
      (cclRef 8 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L8_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last8_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L8_L1» args rets ↔ ChildLastM 8 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L8_L1») (f := fn% «child_claim_list_last__L8_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked8_1 _ _).trans (cclRef_sem 8 1 rd _ _)

/-- `child_claim_list_last__L9_L1`'s map, computed at elaboration. -/
noncomputable def cclMap9_1 : Map CcName := ccl_map% 9 1

/-- **`child_claim_list_last__L9_L1`'s core function is linked to `cclRef 9 1`.** -/
theorem ccl_linked9_1 :
    cclMap9_1.check Fn.«child_claim_list_last__L9_L1».core
      (cclRef 9 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L9_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last9_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L9_L1» args rets ↔ ChildLastM 9 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L9_L1») (f := fn% «child_claim_list_last__L9_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked9_1 _ _).trans (cclRef_sem 9 1 rd _ _)

/-- `child_claim_list_last__L10_L1`'s map, computed at elaboration. -/
noncomputable def cclMap10_1 : Map CcName := ccl_map% 10 1

/-- **`child_claim_list_last__L10_L1`'s core function is linked to `cclRef 10 1`.** -/
theorem ccl_linked10_1 :
    cclMap10_1.check Fn.«child_claim_list_last__L10_L1».core
      (cclRef 10 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L10_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last10_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L10_L1» args rets ↔ ChildLastM 10 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L10_L1») (f := fn% «child_claim_list_last__L10_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked10_1 _ _).trans (cclRef_sem 10 1 rd _ _)

/-- `child_claim_list_last__L11_L1`'s map, computed at elaboration. -/
noncomputable def cclMap11_1 : Map CcName := ccl_map% 11 1

/-- **`child_claim_list_last__L11_L1`'s core function is linked to `cclRef 11 1`.** -/
theorem ccl_linked11_1 :
    cclMap11_1.check Fn.«child_claim_list_last__L11_L1».core
      (cclRef 11 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L11_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last11_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L11_L1» args rets ↔ ChildLastM 11 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L11_L1») (f := fn% «child_claim_list_last__L11_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked11_1 _ _).trans (cclRef_sem 11 1 rd _ _)

/-- `child_claim_list_last__L12_L1`'s map, computed at elaboration. -/
noncomputable def cclMap12_1 : Map CcName := ccl_map% 12 1

/-- **`child_claim_list_last__L12_L1`'s core function is linked to `cclRef 12 1`.** -/
theorem ccl_linked12_1 :
    cclMap12_1.check Fn.«child_claim_list_last__L12_L1».core
      (cclRef 12 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L12_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last12_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L12_L1» args rets ↔ ChildLastM 12 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L12_L1») (f := fn% «child_claim_list_last__L12_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked12_1 _ _).trans (cclRef_sem 12 1 rd _ _)

/-- `child_claim_list_last__L13_L1`'s map, computed at elaboration. -/
noncomputable def cclMap13_1 : Map CcName := ccl_map% 13 1

/-- **`child_claim_list_last__L13_L1`'s core function is linked to `cclRef 13 1`.** -/
theorem ccl_linked13_1 :
    cclMap13_1.check Fn.«child_claim_list_last__L13_L1».core
      (cclRef 13 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L13_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last13_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L13_L1» args rets ↔ ChildLastM 13 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L13_L1») (f := fn% «child_claim_list_last__L13_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked13_1 _ _).trans (cclRef_sem 13 1 rd _ _)

/-- `child_claim_list_last__L14_L1`'s map, computed at elaboration. -/
noncomputable def cclMap14_1 : Map CcName := ccl_map% 14 1

/-- **`child_claim_list_last__L14_L1`'s core function is linked to `cclRef 14 1`.** -/
theorem ccl_linked14_1 :
    cclMap14_1.check Fn.«child_claim_list_last__L14_L1».core
      (cclRef 14 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L14_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last14_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L14_L1» args rets ↔ ChildLastM 14 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L14_L1») (f := fn% «child_claim_list_last__L14_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked14_1 _ _).trans (cclRef_sem 14 1 rd _ _)

/-- `child_claim_list_last__L15_L1`'s map, computed at elaboration. -/
noncomputable def cclMap15_1 : Map CcName := ccl_map% 15 1

/-- **`child_claim_list_last__L15_L1`'s core function is linked to `cclRef 15 1`.** -/
theorem ccl_linked15_1 :
    cclMap15_1.check Fn.«child_claim_list_last__L15_L1».core
      (cclRef 15 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L15_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last15_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L15_L1» args rets ↔ ChildLastM 15 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L15_L1») (f := fn% «child_claim_list_last__L15_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked15_1 _ _).trans (cclRef_sem 15 1 rd _ _)

/-- `child_claim_list_last__L16_L1`'s map, computed at elaboration. -/
noncomputable def cclMap16_1 : Map CcName := ccl_map% 16 1

/-- **`child_claim_list_last__L16_L1`'s core function is linked to `cclRef 16 1`.** -/
theorem ccl_linked16_1 :
    cclMap16_1.check Fn.«child_claim_list_last__L16_L1».core
      (cclRef 16 1) = true := by
  decide +kernel

/-- **`child_claim_list_last__L16_L1`'s core IR is its meaning.** -/
theorem child_claim_list_last16_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_last__L16_L1» args rets ↔ ChildLastM 16 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_last__L16_L1») (f := fn% «child_claim_list_last__L16_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff ccl_linked16_1 _ _).trans (cclRef_sem 16 1 rd _ _)

/-- **The last claims' core IR is their meaning**, by index `17 f + k` in `cclNames`. -/
theorem ccl_iff (rd : Reader) : ∀ k f, k < 17 → f < 2 → ∀ args rets : List E,
    coreProgram.Rel rd (cclNames.getD (17 * f + k) 0) args rets ↔ ChildLastM k f rd args rets
  | 0, 0, _, _ => child_claim_list_last0_0_iff rd
  | 1, 0, _, _ => child_claim_list_last1_0_iff rd
  | 2, 0, _, _ => child_claim_list_last2_0_iff rd
  | 3, 0, _, _ => child_claim_list_last3_0_iff rd
  | 4, 0, _, _ => child_claim_list_last4_0_iff rd
  | 5, 0, _, _ => child_claim_list_last5_0_iff rd
  | 6, 0, _, _ => child_claim_list_last6_0_iff rd
  | 7, 0, _, _ => child_claim_list_last7_0_iff rd
  | 8, 0, _, _ => child_claim_list_last8_0_iff rd
  | 9, 0, _, _ => child_claim_list_last9_0_iff rd
  | 10, 0, _, _ => child_claim_list_last10_0_iff rd
  | 11, 0, _, _ => child_claim_list_last11_0_iff rd
  | 12, 0, _, _ => child_claim_list_last12_0_iff rd
  | 13, 0, _, _ => child_claim_list_last13_0_iff rd
  | 14, 0, _, _ => child_claim_list_last14_0_iff rd
  | 15, 0, _, _ => child_claim_list_last15_0_iff rd
  | 16, 0, _, _ => child_claim_list_last16_0_iff rd
  | 0, 1, _, _ => child_claim_list_last0_1_iff rd
  | 1, 1, _, _ => child_claim_list_last1_1_iff rd
  | 2, 1, _, _ => child_claim_list_last2_1_iff rd
  | 3, 1, _, _ => child_claim_list_last3_1_iff rd
  | 4, 1, _, _ => child_claim_list_last4_1_iff rd
  | 5, 1, _, _ => child_claim_list_last5_1_iff rd
  | 6, 1, _, _ => child_claim_list_last6_1_iff rd
  | 7, 1, _, _ => child_claim_list_last7_1_iff rd
  | 8, 1, _, _ => child_claim_list_last8_1_iff rd
  | 9, 1, _, _ => child_claim_list_last9_1_iff rd
  | 10, 1, _, _ => child_claim_list_last10_1_iff rd
  | 11, 1, _, _ => child_claim_list_last11_1_iff rd
  | 12, 1, _, _ => child_claim_list_last12_1_iff rd
  | 13, 1, _, _ => child_claim_list_last13_1_iff rd
  | 14, 1, _, _ => child_claim_list_last14_1_iff rd
  | 15, 1, _, _ => child_claim_list_last15_1_iff rd
  | 16, 1, _, _ => child_claim_list_last16_1_iff rd
  | k + 17, _, hk, _ => absurd hk (by omega)
  | _, f + 2, _, hf => absurd hf (by omega)

end
end LeanVM.Guest.B1.Digest
