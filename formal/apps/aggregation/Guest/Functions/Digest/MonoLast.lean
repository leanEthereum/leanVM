/-
  Guest.Functions.Digest.MonoLast

  The function level for `child_claim_list_mono_last__L{k}`: the last claims of a child's claim list, walked by hinted gaps and
  hashed.
-/

module

public import Guest.Functions.Digest.MonoLastRef
public import Guest.Functions.Digest.MonoDefs
public import Guest.Functions.Common.Basic
public import Guest.Data.NameStrings
public import Guest.CoreData
import Guest.Functions.Common.Find
import Common.KernelRfl
meta import Guest.Ref.Elab
meta import Guest.Functions.Digest.MonoLastRef

/-!
# `child_claim_list_mono_last__L{k}`, linked

Each specialization, `k ≤ 16` claims, is its reference function `cmlRef k` (`cml_linked{k}`, one
kernel evaluation of the link check against the map `cml_map%` computes at elaboration), so its core
relation is `MonoLastM k` (`child_claim_list_mono_last{k}_iff`; `ml_iff` by its index in `mlNames`).
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open Common.Parameters

meta section

deriving instance Lean.ToExpr for CmName

/-- `cml_map% k`: the map of `child_claim_list_mono_last__L{k}`'s core function and `cmlRef k`, as a
literal. -/
syntax (name := cmlMapStx) "cml_map% " num : term

open Lean Elab Term in
def elabCmlMap : TermElab := fun stx _ => do
  let k := stx[1].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn s!"child_claim_list_mono_last__L{k}") "core"
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) (cmlRef k))

end

attribute [local term_elab cmlMapStx] elabCmlMap

open LeanVM.Parameters LeanVM.Semantics
open Common.Parameters

@[expose] public section

/-- `child_claim_list_mono_last__L0`'s map, computed at elaboration. -/
noncomputable def cmlMap0 : Map CmName := cml_map% 0

/-- **`child_claim_list_mono_last__L0`'s core function is linked to `cmlRef 0`.** -/
theorem cml_linked0 : cmlMap0.check Fn.«child_claim_list_mono_last__L0».core (cmlRef 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L0» args rets ↔ MonoLastM 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L0»)
    (f := fn% «child_claim_list_mono_last__L0») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked0 _ _).trans (cmlRef_sem 0 rd _ _)

/-- `child_claim_list_mono_last__L1`'s map, computed at elaboration. -/
noncomputable def cmlMap1 : Map CmName := cml_map% 1

/-- **`child_claim_list_mono_last__L1`'s core function is linked to `cmlRef 1`.** -/
theorem cml_linked1 : cmlMap1.check Fn.«child_claim_list_mono_last__L1».core (cmlRef 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L1» args rets ↔ MonoLastM 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L1»)
    (f := fn% «child_claim_list_mono_last__L1») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked1 _ _).trans (cmlRef_sem 1 rd _ _)

/-- `child_claim_list_mono_last__L2`'s map, computed at elaboration. -/
noncomputable def cmlMap2 : Map CmName := cml_map% 2

/-- **`child_claim_list_mono_last__L2`'s core function is linked to `cmlRef 2`.** -/
theorem cml_linked2 : cmlMap2.check Fn.«child_claim_list_mono_last__L2».core (cmlRef 2) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L2`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last2_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L2» args rets ↔ MonoLastM 2 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L2»)
    (f := fn% «child_claim_list_mono_last__L2») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked2 _ _).trans (cmlRef_sem 2 rd _ _)

/-- `child_claim_list_mono_last__L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3 : Map CmName := cml_map% 3

/-- **`child_claim_list_mono_last__L3`'s core function is linked to `cmlRef 3`.** -/
theorem cml_linked3 : cmlMap3.check Fn.«child_claim_list_mono_last__L3».core (cmlRef 3) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L3`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last3_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L3» args rets ↔ MonoLastM 3 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L3»)
    (f := fn% «child_claim_list_mono_last__L3») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked3 _ _).trans (cmlRef_sem 3 rd _ _)

/-- `child_claim_list_mono_last__L4`'s map, computed at elaboration. -/
noncomputable def cmlMap4 : Map CmName := cml_map% 4

/-- **`child_claim_list_mono_last__L4`'s core function is linked to `cmlRef 4`.** -/
theorem cml_linked4 : cmlMap4.check Fn.«child_claim_list_mono_last__L4».core (cmlRef 4) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L4`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last4_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L4» args rets ↔ MonoLastM 4 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L4»)
    (f := fn% «child_claim_list_mono_last__L4») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked4 _ _).trans (cmlRef_sem 4 rd _ _)

/-- `child_claim_list_mono_last__L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5 : Map CmName := cml_map% 5

/-- **`child_claim_list_mono_last__L5`'s core function is linked to `cmlRef 5`.** -/
theorem cml_linked5 : cmlMap5.check Fn.«child_claim_list_mono_last__L5».core (cmlRef 5) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L5`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last5_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L5» args rets ↔ MonoLastM 5 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L5»)
    (f := fn% «child_claim_list_mono_last__L5») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked5 _ _).trans (cmlRef_sem 5 rd _ _)

/-- `child_claim_list_mono_last__L6`'s map, computed at elaboration. -/
noncomputable def cmlMap6 : Map CmName := cml_map% 6

/-- **`child_claim_list_mono_last__L6`'s core function is linked to `cmlRef 6`.** -/
theorem cml_linked6 : cmlMap6.check Fn.«child_claim_list_mono_last__L6».core (cmlRef 6) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L6`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last6_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L6» args rets ↔ MonoLastM 6 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L6»)
    (f := fn% «child_claim_list_mono_last__L6») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked6 _ _).trans (cmlRef_sem 6 rd _ _)

/-- `child_claim_list_mono_last__L7`'s map, computed at elaboration. -/
noncomputable def cmlMap7 : Map CmName := cml_map% 7

/-- **`child_claim_list_mono_last__L7`'s core function is linked to `cmlRef 7`.** -/
theorem cml_linked7 : cmlMap7.check Fn.«child_claim_list_mono_last__L7».core (cmlRef 7) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L7`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last7_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L7» args rets ↔ MonoLastM 7 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L7»)
    (f := fn% «child_claim_list_mono_last__L7») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked7 _ _).trans (cmlRef_sem 7 rd _ _)

/-- `child_claim_list_mono_last__L8`'s map, computed at elaboration. -/
noncomputable def cmlMap8 : Map CmName := cml_map% 8

/-- **`child_claim_list_mono_last__L8`'s core function is linked to `cmlRef 8`.** -/
theorem cml_linked8 : cmlMap8.check Fn.«child_claim_list_mono_last__L8».core (cmlRef 8) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L8`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last8_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L8» args rets ↔ MonoLastM 8 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L8»)
    (f := fn% «child_claim_list_mono_last__L8») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked8 _ _).trans (cmlRef_sem 8 rd _ _)

/-- `child_claim_list_mono_last__L9`'s map, computed at elaboration. -/
noncomputable def cmlMap9 : Map CmName := cml_map% 9

/-- **`child_claim_list_mono_last__L9`'s core function is linked to `cmlRef 9`.** -/
theorem cml_linked9 : cmlMap9.check Fn.«child_claim_list_mono_last__L9».core (cmlRef 9) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L9`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last9_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L9» args rets ↔ MonoLastM 9 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L9»)
    (f := fn% «child_claim_list_mono_last__L9») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked9 _ _).trans (cmlRef_sem 9 rd _ _)

/-- `child_claim_list_mono_last__L10`'s map, computed at elaboration. -/
noncomputable def cmlMap10 : Map CmName := cml_map% 10

/-- **`child_claim_list_mono_last__L10`'s core function is linked to `cmlRef 10`.** -/
theorem cml_linked10 : cmlMap10.check Fn.«child_claim_list_mono_last__L10».core (cmlRef 10) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L10`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last10_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L10» args rets ↔ MonoLastM 10 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L10»)
    (f := fn% «child_claim_list_mono_last__L10») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked10 _ _).trans (cmlRef_sem 10 rd _ _)

/-- `child_claim_list_mono_last__L11`'s map, computed at elaboration. -/
noncomputable def cmlMap11 : Map CmName := cml_map% 11

/-- **`child_claim_list_mono_last__L11`'s core function is linked to `cmlRef 11`.** -/
theorem cml_linked11 : cmlMap11.check Fn.«child_claim_list_mono_last__L11».core (cmlRef 11) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L11`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last11_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L11» args rets ↔ MonoLastM 11 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L11»)
    (f := fn% «child_claim_list_mono_last__L11») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked11 _ _).trans (cmlRef_sem 11 rd _ _)

/-- `child_claim_list_mono_last__L12`'s map, computed at elaboration. -/
noncomputable def cmlMap12 : Map CmName := cml_map% 12

/-- **`child_claim_list_mono_last__L12`'s core function is linked to `cmlRef 12`.** -/
theorem cml_linked12 : cmlMap12.check Fn.«child_claim_list_mono_last__L12».core (cmlRef 12) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L12`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last12_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L12» args rets ↔ MonoLastM 12 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L12»)
    (f := fn% «child_claim_list_mono_last__L12») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked12 _ _).trans (cmlRef_sem 12 rd _ _)

/-- `child_claim_list_mono_last__L13`'s map, computed at elaboration. -/
noncomputable def cmlMap13 : Map CmName := cml_map% 13

/-- **`child_claim_list_mono_last__L13`'s core function is linked to `cmlRef 13`.** -/
theorem cml_linked13 : cmlMap13.check Fn.«child_claim_list_mono_last__L13».core (cmlRef 13) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L13`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last13_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L13» args rets ↔ MonoLastM 13 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L13»)
    (f := fn% «child_claim_list_mono_last__L13») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked13 _ _).trans (cmlRef_sem 13 rd _ _)

/-- `child_claim_list_mono_last__L14`'s map, computed at elaboration. -/
noncomputable def cmlMap14 : Map CmName := cml_map% 14

/-- **`child_claim_list_mono_last__L14`'s core function is linked to `cmlRef 14`.** -/
theorem cml_linked14 : cmlMap14.check Fn.«child_claim_list_mono_last__L14».core (cmlRef 14) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L14`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last14_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L14» args rets ↔ MonoLastM 14 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L14»)
    (f := fn% «child_claim_list_mono_last__L14») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked14 _ _).trans (cmlRef_sem 14 rd _ _)

/-- `child_claim_list_mono_last__L15`'s map, computed at elaboration. -/
noncomputable def cmlMap15 : Map CmName := cml_map% 15

/-- **`child_claim_list_mono_last__L15`'s core function is linked to `cmlRef 15`.** -/
theorem cml_linked15 : cmlMap15.check Fn.«child_claim_list_mono_last__L15».core (cmlRef 15) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L15`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last15_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L15» args rets ↔ MonoLastM 15 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L15»)
    (f := fn% «child_claim_list_mono_last__L15») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked15 _ _).trans (cmlRef_sem 15 rd _ _)

/-- `child_claim_list_mono_last__L16`'s map, computed at elaboration. -/
noncomputable def cmlMap16 : Map CmName := cml_map% 16

/-- **`child_claim_list_mono_last__L16`'s core function is linked to `cmlRef 16`.** -/
theorem cml_linked16 : cmlMap16.check Fn.«child_claim_list_mono_last__L16».core (cmlRef 16) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L16`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last16_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L16» args rets ↔ MonoLastM 16 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «child_claim_list_mono_last__L16»)
    (f := fn% «child_claim_list_mono_last__L16») (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cml_linked16 _ _).trans (cmlRef_sem 16 rd _ _)

/-- **`child_claim_list_mono_last`'s specializations, by index.** -/
theorem ml_iff (rd : Reader) : ∀ k, k < 17 → ∀ args rets : List E,
    coreProgram.Rel rd (mlNames.getD k 0) args rets ↔ MonoLastM k rd args rets
  | 0, _ => child_claim_list_mono_last0_iff rd
  | 1, _ => child_claim_list_mono_last1_iff rd
  | 2, _ => child_claim_list_mono_last2_iff rd
  | 3, _ => child_claim_list_mono_last3_iff rd
  | 4, _ => child_claim_list_mono_last4_iff rd
  | 5, _ => child_claim_list_mono_last5_iff rd
  | 6, _ => child_claim_list_mono_last6_iff rd
  | 7, _ => child_claim_list_mono_last7_iff rd
  | 8, _ => child_claim_list_mono_last8_iff rd
  | 9, _ => child_claim_list_mono_last9_iff rd
  | 10, _ => child_claim_list_mono_last10_iff rd
  | 11, _ => child_claim_list_mono_last11_iff rd
  | 12, _ => child_claim_list_mono_last12_iff rd
  | 13, _ => child_claim_list_mono_last13_iff rd
  | 14, _ => child_claim_list_mono_last14_iff rd
  | 15, _ => child_claim_list_mono_last15_iff rd
  | 16, _ => child_claim_list_mono_last16_iff rd
  | k + 17, hk => absurd hk (by omega)

end
end LeanVM.Guest.Functions.Digest
