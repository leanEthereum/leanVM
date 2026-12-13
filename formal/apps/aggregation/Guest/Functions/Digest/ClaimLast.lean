/-
  Guest.Functions.Digest.ClaimLast

  The function level for `claim_list_last__L{k}`: the last blocks of a declared claim list's hash.
-/

module

public import Guest.Functions.Digest.ClaimLastRef
public import Guest.Functions.Common.Basic
public import Guest.Data.NameStrings
public import Guest.CoreData
import Guest.Functions.Common.Find
import Common.KernelRfl
meta import Guest.Ref.Elab
meta import Guest.Functions.Digest.ClaimLastRef

/-!
# `claim_list_last__L{k}`, linked

Each specialization, `k ≤ 16` claims, is its reference function `clRef k` (`cl_linked{k}`, one
kernel evaluation of the link check against the map `cl_map%` computes at elaboration), so its core
relation is `ClaimLastM k` (`claim_list_last{k}_iff`; `cl_iff` by its index in `clNames`).
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open Common.Parameters

meta section

deriving instance Lean.ToExpr for ClName

/-- `cl_map% k`: the map of `claim_list_last__L{k}`'s core function and `clRef k`, as a literal. -/
syntax (name := clMapStx) "cl_map% " num : term

open Lean Elab Term in
def elabClMap : TermElab := fun stx _ => do
  let k := stx[1].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn s!"claim_list_last__L{k}") "core"
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) (clRef k))

end

attribute [local term_elab clMapStx] elabClMap

open LeanVM.Parameters LeanVM.Semantics
open Common.Parameters

@[expose] public section

/-- **The names of `claim_list_last`'s specializations**: `claim_list_last__L{k}` at `k`. -/
def clNames : List FnId :=
  [fn_idx% «claim_list_last__L0», fn_idx% «claim_list_last__L1», fn_idx% «claim_list_last__L2»,
    fn_idx% «claim_list_last__L3», fn_idx% «claim_list_last__L4», fn_idx% «claim_list_last__L5»,
    fn_idx% «claim_list_last__L6», fn_idx% «claim_list_last__L7», fn_idx% «claim_list_last__L8»,
    fn_idx% «claim_list_last__L9», fn_idx% «claim_list_last__L10», fn_idx% «claim_list_last__L11»,
    fn_idx% «claim_list_last__L12», fn_idx% «claim_list_last__L13», fn_idx% «claim_list_last__L14»,
    fn_idx% «claim_list_last__L15», fn_idx% «claim_list_last__L16»]

/-- `claim_list_last__L0`'s map, computed at elaboration. -/
noncomputable def clMap0 : Map ClName := cl_map% 0

/-- **`claim_list_last__L0`'s core function is linked to `clRef 0`.** -/
theorem cl_linked0 : clMap0.check Fn.«claim_list_last__L0».core (clRef 0) = true := by
  decide +kernel

/-- **`claim_list_last__L0`'s core IR is its meaning.** -/
theorem claim_list_last0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L0» args rets ↔ ClaimLastM 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L0») (f := fn% «claim_list_last__L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked0 _ _).trans (clRef_sem 0 rd _ _)

/-- `claim_list_last__L1`'s map, computed at elaboration. -/
noncomputable def clMap1 : Map ClName := cl_map% 1

/-- **`claim_list_last__L1`'s core function is linked to `clRef 1`.** -/
theorem cl_linked1 : clMap1.check Fn.«claim_list_last__L1».core (clRef 1) = true := by
  decide +kernel

/-- **`claim_list_last__L1`'s core IR is its meaning.** -/
theorem claim_list_last1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L1» args rets ↔ ClaimLastM 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L1») (f := fn% «claim_list_last__L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked1 _ _).trans (clRef_sem 1 rd _ _)

/-- `claim_list_last__L2`'s map, computed at elaboration. -/
noncomputable def clMap2 : Map ClName := cl_map% 2

/-- **`claim_list_last__L2`'s core function is linked to `clRef 2`.** -/
theorem cl_linked2 : clMap2.check Fn.«claim_list_last__L2».core (clRef 2) = true := by
  decide +kernel

/-- **`claim_list_last__L2`'s core IR is its meaning.** -/
theorem claim_list_last2_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L2» args rets ↔ ClaimLastM 2 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L2») (f := fn% «claim_list_last__L2»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked2 _ _).trans (clRef_sem 2 rd _ _)

/-- `claim_list_last__L3`'s map, computed at elaboration. -/
noncomputable def clMap3 : Map ClName := cl_map% 3

/-- **`claim_list_last__L3`'s core function is linked to `clRef 3`.** -/
theorem cl_linked3 : clMap3.check Fn.«claim_list_last__L3».core (clRef 3) = true := by
  decide +kernel

/-- **`claim_list_last__L3`'s core IR is its meaning.** -/
theorem claim_list_last3_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L3» args rets ↔ ClaimLastM 3 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L3») (f := fn% «claim_list_last__L3»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked3 _ _).trans (clRef_sem 3 rd _ _)

/-- `claim_list_last__L4`'s map, computed at elaboration. -/
noncomputable def clMap4 : Map ClName := cl_map% 4

/-- **`claim_list_last__L4`'s core function is linked to `clRef 4`.** -/
theorem cl_linked4 : clMap4.check Fn.«claim_list_last__L4».core (clRef 4) = true := by
  decide +kernel

/-- **`claim_list_last__L4`'s core IR is its meaning.** -/
theorem claim_list_last4_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L4» args rets ↔ ClaimLastM 4 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L4») (f := fn% «claim_list_last__L4»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked4 _ _).trans (clRef_sem 4 rd _ _)

/-- `claim_list_last__L5`'s map, computed at elaboration. -/
noncomputable def clMap5 : Map ClName := cl_map% 5

/-- **`claim_list_last__L5`'s core function is linked to `clRef 5`.** -/
theorem cl_linked5 : clMap5.check Fn.«claim_list_last__L5».core (clRef 5) = true := by
  decide +kernel

/-- **`claim_list_last__L5`'s core IR is its meaning.** -/
theorem claim_list_last5_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L5» args rets ↔ ClaimLastM 5 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L5») (f := fn% «claim_list_last__L5»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked5 _ _).trans (clRef_sem 5 rd _ _)

/-- `claim_list_last__L6`'s map, computed at elaboration. -/
noncomputable def clMap6 : Map ClName := cl_map% 6

/-- **`claim_list_last__L6`'s core function is linked to `clRef 6`.** -/
theorem cl_linked6 : clMap6.check Fn.«claim_list_last__L6».core (clRef 6) = true := by
  decide +kernel

/-- **`claim_list_last__L6`'s core IR is its meaning.** -/
theorem claim_list_last6_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L6» args rets ↔ ClaimLastM 6 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L6») (f := fn% «claim_list_last__L6»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked6 _ _).trans (clRef_sem 6 rd _ _)

/-- `claim_list_last__L7`'s map, computed at elaboration. -/
noncomputable def clMap7 : Map ClName := cl_map% 7

/-- **`claim_list_last__L7`'s core function is linked to `clRef 7`.** -/
theorem cl_linked7 : clMap7.check Fn.«claim_list_last__L7».core (clRef 7) = true := by
  decide +kernel

/-- **`claim_list_last__L7`'s core IR is its meaning.** -/
theorem claim_list_last7_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L7» args rets ↔ ClaimLastM 7 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L7») (f := fn% «claim_list_last__L7»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked7 _ _).trans (clRef_sem 7 rd _ _)

/-- `claim_list_last__L8`'s map, computed at elaboration. -/
noncomputable def clMap8 : Map ClName := cl_map% 8

/-- **`claim_list_last__L8`'s core function is linked to `clRef 8`.** -/
theorem cl_linked8 : clMap8.check Fn.«claim_list_last__L8».core (clRef 8) = true := by
  decide +kernel

/-- **`claim_list_last__L8`'s core IR is its meaning.** -/
theorem claim_list_last8_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L8» args rets ↔ ClaimLastM 8 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L8») (f := fn% «claim_list_last__L8»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked8 _ _).trans (clRef_sem 8 rd _ _)

/-- `claim_list_last__L9`'s map, computed at elaboration. -/
noncomputable def clMap9 : Map ClName := cl_map% 9

/-- **`claim_list_last__L9`'s core function is linked to `clRef 9`.** -/
theorem cl_linked9 : clMap9.check Fn.«claim_list_last__L9».core (clRef 9) = true := by
  decide +kernel

/-- **`claim_list_last__L9`'s core IR is its meaning.** -/
theorem claim_list_last9_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L9» args rets ↔ ClaimLastM 9 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L9») (f := fn% «claim_list_last__L9»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked9 _ _).trans (clRef_sem 9 rd _ _)

/-- `claim_list_last__L10`'s map, computed at elaboration. -/
noncomputable def clMap10 : Map ClName := cl_map% 10

/-- **`claim_list_last__L10`'s core function is linked to `clRef 10`.** -/
theorem cl_linked10 : clMap10.check Fn.«claim_list_last__L10».core (clRef 10) = true := by
  decide +kernel

/-- **`claim_list_last__L10`'s core IR is its meaning.** -/
theorem claim_list_last10_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L10» args rets ↔ ClaimLastM 10 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L10») (f := fn% «claim_list_last__L10»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked10 _ _).trans (clRef_sem 10 rd _ _)

/-- `claim_list_last__L11`'s map, computed at elaboration. -/
noncomputable def clMap11 : Map ClName := cl_map% 11

/-- **`claim_list_last__L11`'s core function is linked to `clRef 11`.** -/
theorem cl_linked11 : clMap11.check Fn.«claim_list_last__L11».core (clRef 11) = true := by
  decide +kernel

/-- **`claim_list_last__L11`'s core IR is its meaning.** -/
theorem claim_list_last11_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L11» args rets ↔ ClaimLastM 11 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L11») (f := fn% «claim_list_last__L11»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked11 _ _).trans (clRef_sem 11 rd _ _)

/-- `claim_list_last__L12`'s map, computed at elaboration. -/
noncomputable def clMap12 : Map ClName := cl_map% 12

/-- **`claim_list_last__L12`'s core function is linked to `clRef 12`.** -/
theorem cl_linked12 : clMap12.check Fn.«claim_list_last__L12».core (clRef 12) = true := by
  decide +kernel

/-- **`claim_list_last__L12`'s core IR is its meaning.** -/
theorem claim_list_last12_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L12» args rets ↔ ClaimLastM 12 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L12») (f := fn% «claim_list_last__L12»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked12 _ _).trans (clRef_sem 12 rd _ _)

/-- `claim_list_last__L13`'s map, computed at elaboration. -/
noncomputable def clMap13 : Map ClName := cl_map% 13

/-- **`claim_list_last__L13`'s core function is linked to `clRef 13`.** -/
theorem cl_linked13 : clMap13.check Fn.«claim_list_last__L13».core (clRef 13) = true := by
  decide +kernel

/-- **`claim_list_last__L13`'s core IR is its meaning.** -/
theorem claim_list_last13_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L13» args rets ↔ ClaimLastM 13 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L13») (f := fn% «claim_list_last__L13»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked13 _ _).trans (clRef_sem 13 rd _ _)

/-- `claim_list_last__L14`'s map, computed at elaboration. -/
noncomputable def clMap14 : Map ClName := cl_map% 14

/-- **`claim_list_last__L14`'s core function is linked to `clRef 14`.** -/
theorem cl_linked14 : clMap14.check Fn.«claim_list_last__L14».core (clRef 14) = true := by
  decide +kernel

/-- **`claim_list_last__L14`'s core IR is its meaning.** -/
theorem claim_list_last14_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L14» args rets ↔ ClaimLastM 14 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L14») (f := fn% «claim_list_last__L14»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked14 _ _).trans (clRef_sem 14 rd _ _)

/-- `claim_list_last__L15`'s map, computed at elaboration. -/
noncomputable def clMap15 : Map ClName := cl_map% 15

/-- **`claim_list_last__L15`'s core function is linked to `clRef 15`.** -/
theorem cl_linked15 : clMap15.check Fn.«claim_list_last__L15».core (clRef 15) = true := by
  decide +kernel

/-- **`claim_list_last__L15`'s core IR is its meaning.** -/
theorem claim_list_last15_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L15» args rets ↔ ClaimLastM 15 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L15») (f := fn% «claim_list_last__L15»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked15 _ _).trans (clRef_sem 15 rd _ _)

/-- `claim_list_last__L16`'s map, computed at elaboration. -/
noncomputable def clMap16 : Map ClName := cl_map% 16

/-- **`claim_list_last__L16`'s core function is linked to `clRef 16`.** -/
theorem cl_linked16 : clMap16.check Fn.«claim_list_last__L16».core (clRef 16) = true := by
  decide +kernel

/-- **`claim_list_last__L16`'s core IR is its meaning.** -/
theorem claim_list_last16_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L16» args rets ↔ ClaimLastM 16 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L16») (f := fn% «claim_list_last__L16»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked16 _ _).trans (clRef_sem 16 rd _ _)

/-- **`claim_list_last`'s specializations, by index.** -/
theorem cl_iff (rd : Reader) : ∀ k, k < 17 → ∀ args rets : List E,
    coreProgram.Rel rd (clNames.getD k 0) args rets ↔ ClaimLastM k rd args rets
  | 0, _ => claim_list_last0_iff rd
  | 1, _ => claim_list_last1_iff rd
  | 2, _ => claim_list_last2_iff rd
  | 3, _ => claim_list_last3_iff rd
  | 4, _ => claim_list_last4_iff rd
  | 5, _ => claim_list_last5_iff rd
  | 6, _ => claim_list_last6_iff rd
  | 7, _ => claim_list_last7_iff rd
  | 8, _ => claim_list_last8_iff rd
  | 9, _ => claim_list_last9_iff rd
  | 10, _ => claim_list_last10_iff rd
  | 11, _ => claim_list_last11_iff rd
  | 12, _ => claim_list_last12_iff rd
  | 13, _ => claim_list_last13_iff rd
  | 14, _ => claim_list_last14_iff rd
  | 15, _ => claim_list_last15_iff rd
  | 16, _ => claim_list_last16_iff rd
  | k + 17, hk => absurd hk (by omega)

end
end LeanVM.Guest.Functions.Digest
