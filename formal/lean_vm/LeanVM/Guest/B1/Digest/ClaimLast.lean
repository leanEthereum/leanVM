/-
  LeanVM.Guest.B1.Digest.ClaimLast

  B1 for `claim_list_last__L{k}_L{f}`: the last blocks of a declared claim list's hash.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimLastRef
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Digest.ClaimLastRef

/-!
# `claim_list_last__L{k}_L{f}`, linked

Each specialization, `k ≤ 16` claims and `fresh = f`, is its reference function `clRef k f`
(`cl_linked{k}_{f}`, one kernel evaluation of the link check against the map `cl_map%` computes at
elaboration), so its core relation is `ClaimLastM k f` (`claim_list_last{k}_{f}_iff`; `cl_iff` by
its index in `clNames`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for ClName

/-- `cl_map% k f`: the map of `claim_list_last__L{k}_L{f}`'s core function and `clRef k f`, as a
literal. -/
syntax (name := clMapStx) "cl_map% " num num : term

open Lean Elab Term in
def elabClMap : TermElab := fun stx _ => do
  let k := stx[1].isNatLit?.getD 0
  let f := stx[2].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn s!"claim_list_last__L{k}_L{f}") "core"
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) (clRef k f))

end

attribute [local term_elab clMapStx] elabClMap

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- **The names of `claim_list_last`'s specializations**: `claim_list_last__L{k}_L{f}` at `17 f + k`. -/
def clNames : List FnId :=
  [fn_idx% «claim_list_last__L0_L0», fn_idx% «claim_list_last__L1_L0»,
    fn_idx% «claim_list_last__L2_L0», fn_idx% «claim_list_last__L3_L0»,
    fn_idx% «claim_list_last__L4_L0», fn_idx% «claim_list_last__L5_L0»,
    fn_idx% «claim_list_last__L6_L0», fn_idx% «claim_list_last__L7_L0»,
    fn_idx% «claim_list_last__L8_L0», fn_idx% «claim_list_last__L9_L0»,
    fn_idx% «claim_list_last__L10_L0», fn_idx% «claim_list_last__L11_L0»,
    fn_idx% «claim_list_last__L12_L0», fn_idx% «claim_list_last__L13_L0»,
    fn_idx% «claim_list_last__L14_L0», fn_idx% «claim_list_last__L15_L0»,
    fn_idx% «claim_list_last__L16_L0», fn_idx% «claim_list_last__L0_L1»,
    fn_idx% «claim_list_last__L1_L1», fn_idx% «claim_list_last__L2_L1»,
    fn_idx% «claim_list_last__L3_L1», fn_idx% «claim_list_last__L4_L1»,
    fn_idx% «claim_list_last__L5_L1», fn_idx% «claim_list_last__L6_L1»,
    fn_idx% «claim_list_last__L7_L1», fn_idx% «claim_list_last__L8_L1»,
    fn_idx% «claim_list_last__L9_L1», fn_idx% «claim_list_last__L10_L1»,
    fn_idx% «claim_list_last__L11_L1», fn_idx% «claim_list_last__L12_L1»,
    fn_idx% «claim_list_last__L13_L1», fn_idx% «claim_list_last__L14_L1»,
    fn_idx% «claim_list_last__L15_L1», fn_idx% «claim_list_last__L16_L1»]

/-- `claim_list_last__L0_L0`'s map, computed at elaboration. -/
noncomputable def clMap0_0 : Map ClName := cl_map% 0 0

/-- **`claim_list_last__L0_L0`'s core function is linked to `clRef 0 0`.** -/
theorem cl_linked0_0 : clMap0_0.check Fn.«claim_list_last__L0_L0».core (clRef 0 0) = true := by
  decide +kernel

/-- **`claim_list_last__L0_L0`'s core IR is its meaning.** -/
theorem claim_list_last0_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L0_L0» args rets ↔ ClaimLastM 0 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L0_L0») (f := fn% «claim_list_last__L0_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked0_0 _ _).trans (clRef_sem 0 0 rd _ _)

/-- `claim_list_last__L1_L0`'s map, computed at elaboration. -/
noncomputable def clMap1_0 : Map ClName := cl_map% 1 0

/-- **`claim_list_last__L1_L0`'s core function is linked to `clRef 1 0`.** -/
theorem cl_linked1_0 : clMap1_0.check Fn.«claim_list_last__L1_L0».core (clRef 1 0) = true := by
  decide +kernel

/-- **`claim_list_last__L1_L0`'s core IR is its meaning.** -/
theorem claim_list_last1_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L1_L0» args rets ↔ ClaimLastM 1 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L1_L0») (f := fn% «claim_list_last__L1_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked1_0 _ _).trans (clRef_sem 1 0 rd _ _)

/-- `claim_list_last__L2_L0`'s map, computed at elaboration. -/
noncomputable def clMap2_0 : Map ClName := cl_map% 2 0

/-- **`claim_list_last__L2_L0`'s core function is linked to `clRef 2 0`.** -/
theorem cl_linked2_0 : clMap2_0.check Fn.«claim_list_last__L2_L0».core (clRef 2 0) = true := by
  decide +kernel

/-- **`claim_list_last__L2_L0`'s core IR is its meaning.** -/
theorem claim_list_last2_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L2_L0» args rets ↔ ClaimLastM 2 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L2_L0») (f := fn% «claim_list_last__L2_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked2_0 _ _).trans (clRef_sem 2 0 rd _ _)

/-- `claim_list_last__L3_L0`'s map, computed at elaboration. -/
noncomputable def clMap3_0 : Map ClName := cl_map% 3 0

/-- **`claim_list_last__L3_L0`'s core function is linked to `clRef 3 0`.** -/
theorem cl_linked3_0 : clMap3_0.check Fn.«claim_list_last__L3_L0».core (clRef 3 0) = true := by
  decide +kernel

/-- **`claim_list_last__L3_L0`'s core IR is its meaning.** -/
theorem claim_list_last3_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L3_L0» args rets ↔ ClaimLastM 3 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L3_L0») (f := fn% «claim_list_last__L3_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked3_0 _ _).trans (clRef_sem 3 0 rd _ _)

/-- `claim_list_last__L4_L0`'s map, computed at elaboration. -/
noncomputable def clMap4_0 : Map ClName := cl_map% 4 0

/-- **`claim_list_last__L4_L0`'s core function is linked to `clRef 4 0`.** -/
theorem cl_linked4_0 : clMap4_0.check Fn.«claim_list_last__L4_L0».core (clRef 4 0) = true := by
  decide +kernel

/-- **`claim_list_last__L4_L0`'s core IR is its meaning.** -/
theorem claim_list_last4_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L4_L0» args rets ↔ ClaimLastM 4 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L4_L0») (f := fn% «claim_list_last__L4_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked4_0 _ _).trans (clRef_sem 4 0 rd _ _)

/-- `claim_list_last__L5_L0`'s map, computed at elaboration. -/
noncomputable def clMap5_0 : Map ClName := cl_map% 5 0

/-- **`claim_list_last__L5_L0`'s core function is linked to `clRef 5 0`.** -/
theorem cl_linked5_0 : clMap5_0.check Fn.«claim_list_last__L5_L0».core (clRef 5 0) = true := by
  decide +kernel

/-- **`claim_list_last__L5_L0`'s core IR is its meaning.** -/
theorem claim_list_last5_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L5_L0» args rets ↔ ClaimLastM 5 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L5_L0») (f := fn% «claim_list_last__L5_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked5_0 _ _).trans (clRef_sem 5 0 rd _ _)

/-- `claim_list_last__L6_L0`'s map, computed at elaboration. -/
noncomputable def clMap6_0 : Map ClName := cl_map% 6 0

/-- **`claim_list_last__L6_L0`'s core function is linked to `clRef 6 0`.** -/
theorem cl_linked6_0 : clMap6_0.check Fn.«claim_list_last__L6_L0».core (clRef 6 0) = true := by
  decide +kernel

/-- **`claim_list_last__L6_L0`'s core IR is its meaning.** -/
theorem claim_list_last6_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L6_L0» args rets ↔ ClaimLastM 6 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L6_L0») (f := fn% «claim_list_last__L6_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked6_0 _ _).trans (clRef_sem 6 0 rd _ _)

/-- `claim_list_last__L7_L0`'s map, computed at elaboration. -/
noncomputable def clMap7_0 : Map ClName := cl_map% 7 0

/-- **`claim_list_last__L7_L0`'s core function is linked to `clRef 7 0`.** -/
theorem cl_linked7_0 : clMap7_0.check Fn.«claim_list_last__L7_L0».core (clRef 7 0) = true := by
  decide +kernel

/-- **`claim_list_last__L7_L0`'s core IR is its meaning.** -/
theorem claim_list_last7_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L7_L0» args rets ↔ ClaimLastM 7 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L7_L0») (f := fn% «claim_list_last__L7_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked7_0 _ _).trans (clRef_sem 7 0 rd _ _)

/-- `claim_list_last__L8_L0`'s map, computed at elaboration. -/
noncomputable def clMap8_0 : Map ClName := cl_map% 8 0

/-- **`claim_list_last__L8_L0`'s core function is linked to `clRef 8 0`.** -/
theorem cl_linked8_0 : clMap8_0.check Fn.«claim_list_last__L8_L0».core (clRef 8 0) = true := by
  decide +kernel

/-- **`claim_list_last__L8_L0`'s core IR is its meaning.** -/
theorem claim_list_last8_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L8_L0» args rets ↔ ClaimLastM 8 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L8_L0») (f := fn% «claim_list_last__L8_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked8_0 _ _).trans (clRef_sem 8 0 rd _ _)

/-- `claim_list_last__L9_L0`'s map, computed at elaboration. -/
noncomputable def clMap9_0 : Map ClName := cl_map% 9 0

/-- **`claim_list_last__L9_L0`'s core function is linked to `clRef 9 0`.** -/
theorem cl_linked9_0 : clMap9_0.check Fn.«claim_list_last__L9_L0».core (clRef 9 0) = true := by
  decide +kernel

/-- **`claim_list_last__L9_L0`'s core IR is its meaning.** -/
theorem claim_list_last9_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L9_L0» args rets ↔ ClaimLastM 9 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L9_L0») (f := fn% «claim_list_last__L9_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked9_0 _ _).trans (clRef_sem 9 0 rd _ _)

/-- `claim_list_last__L10_L0`'s map, computed at elaboration. -/
noncomputable def clMap10_0 : Map ClName := cl_map% 10 0

/-- **`claim_list_last__L10_L0`'s core function is linked to `clRef 10 0`.** -/
theorem cl_linked10_0 : clMap10_0.check Fn.«claim_list_last__L10_L0».core (clRef 10 0) = true := by
  decide +kernel

/-- **`claim_list_last__L10_L0`'s core IR is its meaning.** -/
theorem claim_list_last10_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L10_L0» args rets ↔ ClaimLastM 10 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L10_L0») (f := fn% «claim_list_last__L10_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked10_0 _ _).trans (clRef_sem 10 0 rd _ _)

/-- `claim_list_last__L11_L0`'s map, computed at elaboration. -/
noncomputable def clMap11_0 : Map ClName := cl_map% 11 0

/-- **`claim_list_last__L11_L0`'s core function is linked to `clRef 11 0`.** -/
theorem cl_linked11_0 : clMap11_0.check Fn.«claim_list_last__L11_L0».core (clRef 11 0) = true := by
  decide +kernel

/-- **`claim_list_last__L11_L0`'s core IR is its meaning.** -/
theorem claim_list_last11_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L11_L0» args rets ↔ ClaimLastM 11 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L11_L0») (f := fn% «claim_list_last__L11_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked11_0 _ _).trans (clRef_sem 11 0 rd _ _)

/-- `claim_list_last__L12_L0`'s map, computed at elaboration. -/
noncomputable def clMap12_0 : Map ClName := cl_map% 12 0

/-- **`claim_list_last__L12_L0`'s core function is linked to `clRef 12 0`.** -/
theorem cl_linked12_0 : clMap12_0.check Fn.«claim_list_last__L12_L0».core (clRef 12 0) = true := by
  decide +kernel

/-- **`claim_list_last__L12_L0`'s core IR is its meaning.** -/
theorem claim_list_last12_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L12_L0» args rets ↔ ClaimLastM 12 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L12_L0») (f := fn% «claim_list_last__L12_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked12_0 _ _).trans (clRef_sem 12 0 rd _ _)

/-- `claim_list_last__L13_L0`'s map, computed at elaboration. -/
noncomputable def clMap13_0 : Map ClName := cl_map% 13 0

/-- **`claim_list_last__L13_L0`'s core function is linked to `clRef 13 0`.** -/
theorem cl_linked13_0 : clMap13_0.check Fn.«claim_list_last__L13_L0».core (clRef 13 0) = true := by
  decide +kernel

/-- **`claim_list_last__L13_L0`'s core IR is its meaning.** -/
theorem claim_list_last13_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L13_L0» args rets ↔ ClaimLastM 13 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L13_L0») (f := fn% «claim_list_last__L13_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked13_0 _ _).trans (clRef_sem 13 0 rd _ _)

/-- `claim_list_last__L14_L0`'s map, computed at elaboration. -/
noncomputable def clMap14_0 : Map ClName := cl_map% 14 0

/-- **`claim_list_last__L14_L0`'s core function is linked to `clRef 14 0`.** -/
theorem cl_linked14_0 : clMap14_0.check Fn.«claim_list_last__L14_L0».core (clRef 14 0) = true := by
  decide +kernel

/-- **`claim_list_last__L14_L0`'s core IR is its meaning.** -/
theorem claim_list_last14_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L14_L0» args rets ↔ ClaimLastM 14 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L14_L0») (f := fn% «claim_list_last__L14_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked14_0 _ _).trans (clRef_sem 14 0 rd _ _)

/-- `claim_list_last__L15_L0`'s map, computed at elaboration. -/
noncomputable def clMap15_0 : Map ClName := cl_map% 15 0

/-- **`claim_list_last__L15_L0`'s core function is linked to `clRef 15 0`.** -/
theorem cl_linked15_0 : clMap15_0.check Fn.«claim_list_last__L15_L0».core (clRef 15 0) = true := by
  decide +kernel

/-- **`claim_list_last__L15_L0`'s core IR is its meaning.** -/
theorem claim_list_last15_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L15_L0» args rets ↔ ClaimLastM 15 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L15_L0») (f := fn% «claim_list_last__L15_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked15_0 _ _).trans (clRef_sem 15 0 rd _ _)

/-- `claim_list_last__L16_L0`'s map, computed at elaboration. -/
noncomputable def clMap16_0 : Map ClName := cl_map% 16 0

/-- **`claim_list_last__L16_L0`'s core function is linked to `clRef 16 0`.** -/
theorem cl_linked16_0 : clMap16_0.check Fn.«claim_list_last__L16_L0».core (clRef 16 0) = true := by
  decide +kernel

/-- **`claim_list_last__L16_L0`'s core IR is its meaning.** -/
theorem claim_list_last16_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L16_L0» args rets ↔ ClaimLastM 16 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L16_L0») (f := fn% «claim_list_last__L16_L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked16_0 _ _).trans (clRef_sem 16 0 rd _ _)

/-- `claim_list_last__L0_L1`'s map, computed at elaboration. -/
noncomputable def clMap0_1 : Map ClName := cl_map% 0 1

/-- **`claim_list_last__L0_L1`'s core function is linked to `clRef 0 1`.** -/
theorem cl_linked0_1 : clMap0_1.check Fn.«claim_list_last__L0_L1».core (clRef 0 1) = true := by
  decide +kernel

/-- **`claim_list_last__L0_L1`'s core IR is its meaning.** -/
theorem claim_list_last0_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L0_L1» args rets ↔ ClaimLastM 0 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L0_L1») (f := fn% «claim_list_last__L0_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked0_1 _ _).trans (clRef_sem 0 1 rd _ _)

/-- `claim_list_last__L1_L1`'s map, computed at elaboration. -/
noncomputable def clMap1_1 : Map ClName := cl_map% 1 1

/-- **`claim_list_last__L1_L1`'s core function is linked to `clRef 1 1`.** -/
theorem cl_linked1_1 : clMap1_1.check Fn.«claim_list_last__L1_L1».core (clRef 1 1) = true := by
  decide +kernel

/-- **`claim_list_last__L1_L1`'s core IR is its meaning.** -/
theorem claim_list_last1_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L1_L1» args rets ↔ ClaimLastM 1 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L1_L1») (f := fn% «claim_list_last__L1_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked1_1 _ _).trans (clRef_sem 1 1 rd _ _)

/-- `claim_list_last__L2_L1`'s map, computed at elaboration. -/
noncomputable def clMap2_1 : Map ClName := cl_map% 2 1

/-- **`claim_list_last__L2_L1`'s core function is linked to `clRef 2 1`.** -/
theorem cl_linked2_1 : clMap2_1.check Fn.«claim_list_last__L2_L1».core (clRef 2 1) = true := by
  decide +kernel

/-- **`claim_list_last__L2_L1`'s core IR is its meaning.** -/
theorem claim_list_last2_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L2_L1» args rets ↔ ClaimLastM 2 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L2_L1») (f := fn% «claim_list_last__L2_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked2_1 _ _).trans (clRef_sem 2 1 rd _ _)

/-- `claim_list_last__L3_L1`'s map, computed at elaboration. -/
noncomputable def clMap3_1 : Map ClName := cl_map% 3 1

/-- **`claim_list_last__L3_L1`'s core function is linked to `clRef 3 1`.** -/
theorem cl_linked3_1 : clMap3_1.check Fn.«claim_list_last__L3_L1».core (clRef 3 1) = true := by
  decide +kernel

/-- **`claim_list_last__L3_L1`'s core IR is its meaning.** -/
theorem claim_list_last3_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L3_L1» args rets ↔ ClaimLastM 3 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L3_L1») (f := fn% «claim_list_last__L3_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked3_1 _ _).trans (clRef_sem 3 1 rd _ _)

/-- `claim_list_last__L4_L1`'s map, computed at elaboration. -/
noncomputable def clMap4_1 : Map ClName := cl_map% 4 1

/-- **`claim_list_last__L4_L1`'s core function is linked to `clRef 4 1`.** -/
theorem cl_linked4_1 : clMap4_1.check Fn.«claim_list_last__L4_L1».core (clRef 4 1) = true := by
  decide +kernel

/-- **`claim_list_last__L4_L1`'s core IR is its meaning.** -/
theorem claim_list_last4_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L4_L1» args rets ↔ ClaimLastM 4 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L4_L1») (f := fn% «claim_list_last__L4_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked4_1 _ _).trans (clRef_sem 4 1 rd _ _)

/-- `claim_list_last__L5_L1`'s map, computed at elaboration. -/
noncomputable def clMap5_1 : Map ClName := cl_map% 5 1

/-- **`claim_list_last__L5_L1`'s core function is linked to `clRef 5 1`.** -/
theorem cl_linked5_1 : clMap5_1.check Fn.«claim_list_last__L5_L1».core (clRef 5 1) = true := by
  decide +kernel

/-- **`claim_list_last__L5_L1`'s core IR is its meaning.** -/
theorem claim_list_last5_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L5_L1» args rets ↔ ClaimLastM 5 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L5_L1») (f := fn% «claim_list_last__L5_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked5_1 _ _).trans (clRef_sem 5 1 rd _ _)

/-- `claim_list_last__L6_L1`'s map, computed at elaboration. -/
noncomputable def clMap6_1 : Map ClName := cl_map% 6 1

/-- **`claim_list_last__L6_L1`'s core function is linked to `clRef 6 1`.** -/
theorem cl_linked6_1 : clMap6_1.check Fn.«claim_list_last__L6_L1».core (clRef 6 1) = true := by
  decide +kernel

/-- **`claim_list_last__L6_L1`'s core IR is its meaning.** -/
theorem claim_list_last6_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L6_L1» args rets ↔ ClaimLastM 6 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L6_L1») (f := fn% «claim_list_last__L6_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked6_1 _ _).trans (clRef_sem 6 1 rd _ _)

/-- `claim_list_last__L7_L1`'s map, computed at elaboration. -/
noncomputable def clMap7_1 : Map ClName := cl_map% 7 1

/-- **`claim_list_last__L7_L1`'s core function is linked to `clRef 7 1`.** -/
theorem cl_linked7_1 : clMap7_1.check Fn.«claim_list_last__L7_L1».core (clRef 7 1) = true := by
  decide +kernel

/-- **`claim_list_last__L7_L1`'s core IR is its meaning.** -/
theorem claim_list_last7_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L7_L1» args rets ↔ ClaimLastM 7 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L7_L1») (f := fn% «claim_list_last__L7_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked7_1 _ _).trans (clRef_sem 7 1 rd _ _)

/-- `claim_list_last__L8_L1`'s map, computed at elaboration. -/
noncomputable def clMap8_1 : Map ClName := cl_map% 8 1

/-- **`claim_list_last__L8_L1`'s core function is linked to `clRef 8 1`.** -/
theorem cl_linked8_1 : clMap8_1.check Fn.«claim_list_last__L8_L1».core (clRef 8 1) = true := by
  decide +kernel

/-- **`claim_list_last__L8_L1`'s core IR is its meaning.** -/
theorem claim_list_last8_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L8_L1» args rets ↔ ClaimLastM 8 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L8_L1») (f := fn% «claim_list_last__L8_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked8_1 _ _).trans (clRef_sem 8 1 rd _ _)

/-- `claim_list_last__L9_L1`'s map, computed at elaboration. -/
noncomputable def clMap9_1 : Map ClName := cl_map% 9 1

/-- **`claim_list_last__L9_L1`'s core function is linked to `clRef 9 1`.** -/
theorem cl_linked9_1 : clMap9_1.check Fn.«claim_list_last__L9_L1».core (clRef 9 1) = true := by
  decide +kernel

/-- **`claim_list_last__L9_L1`'s core IR is its meaning.** -/
theorem claim_list_last9_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L9_L1» args rets ↔ ClaimLastM 9 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L9_L1») (f := fn% «claim_list_last__L9_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked9_1 _ _).trans (clRef_sem 9 1 rd _ _)

/-- `claim_list_last__L10_L1`'s map, computed at elaboration. -/
noncomputable def clMap10_1 : Map ClName := cl_map% 10 1

/-- **`claim_list_last__L10_L1`'s core function is linked to `clRef 10 1`.** -/
theorem cl_linked10_1 : clMap10_1.check Fn.«claim_list_last__L10_L1».core (clRef 10 1) = true := by
  decide +kernel

/-- **`claim_list_last__L10_L1`'s core IR is its meaning.** -/
theorem claim_list_last10_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L10_L1» args rets ↔ ClaimLastM 10 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L10_L1») (f := fn% «claim_list_last__L10_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked10_1 _ _).trans (clRef_sem 10 1 rd _ _)

/-- `claim_list_last__L11_L1`'s map, computed at elaboration. -/
noncomputable def clMap11_1 : Map ClName := cl_map% 11 1

/-- **`claim_list_last__L11_L1`'s core function is linked to `clRef 11 1`.** -/
theorem cl_linked11_1 : clMap11_1.check Fn.«claim_list_last__L11_L1».core (clRef 11 1) = true := by
  decide +kernel

/-- **`claim_list_last__L11_L1`'s core IR is its meaning.** -/
theorem claim_list_last11_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L11_L1» args rets ↔ ClaimLastM 11 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L11_L1») (f := fn% «claim_list_last__L11_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked11_1 _ _).trans (clRef_sem 11 1 rd _ _)

/-- `claim_list_last__L12_L1`'s map, computed at elaboration. -/
noncomputable def clMap12_1 : Map ClName := cl_map% 12 1

/-- **`claim_list_last__L12_L1`'s core function is linked to `clRef 12 1`.** -/
theorem cl_linked12_1 : clMap12_1.check Fn.«claim_list_last__L12_L1».core (clRef 12 1) = true := by
  decide +kernel

/-- **`claim_list_last__L12_L1`'s core IR is its meaning.** -/
theorem claim_list_last12_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L12_L1» args rets ↔ ClaimLastM 12 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L12_L1») (f := fn% «claim_list_last__L12_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked12_1 _ _).trans (clRef_sem 12 1 rd _ _)

/-- `claim_list_last__L13_L1`'s map, computed at elaboration. -/
noncomputable def clMap13_1 : Map ClName := cl_map% 13 1

/-- **`claim_list_last__L13_L1`'s core function is linked to `clRef 13 1`.** -/
theorem cl_linked13_1 : clMap13_1.check Fn.«claim_list_last__L13_L1».core (clRef 13 1) = true := by
  decide +kernel

/-- **`claim_list_last__L13_L1`'s core IR is its meaning.** -/
theorem claim_list_last13_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L13_L1» args rets ↔ ClaimLastM 13 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L13_L1») (f := fn% «claim_list_last__L13_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked13_1 _ _).trans (clRef_sem 13 1 rd _ _)

/-- `claim_list_last__L14_L1`'s map, computed at elaboration. -/
noncomputable def clMap14_1 : Map ClName := cl_map% 14 1

/-- **`claim_list_last__L14_L1`'s core function is linked to `clRef 14 1`.** -/
theorem cl_linked14_1 : clMap14_1.check Fn.«claim_list_last__L14_L1».core (clRef 14 1) = true := by
  decide +kernel

/-- **`claim_list_last__L14_L1`'s core IR is its meaning.** -/
theorem claim_list_last14_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L14_L1» args rets ↔ ClaimLastM 14 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L14_L1») (f := fn% «claim_list_last__L14_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked14_1 _ _).trans (clRef_sem 14 1 rd _ _)

/-- `claim_list_last__L15_L1`'s map, computed at elaboration. -/
noncomputable def clMap15_1 : Map ClName := cl_map% 15 1

/-- **`claim_list_last__L15_L1`'s core function is linked to `clRef 15 1`.** -/
theorem cl_linked15_1 : clMap15_1.check Fn.«claim_list_last__L15_L1».core (clRef 15 1) = true := by
  decide +kernel

/-- **`claim_list_last__L15_L1`'s core IR is its meaning.** -/
theorem claim_list_last15_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L15_L1» args rets ↔ ClaimLastM 15 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L15_L1») (f := fn% «claim_list_last__L15_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked15_1 _ _).trans (clRef_sem 15 1 rd _ _)

/-- `claim_list_last__L16_L1`'s map, computed at elaboration. -/
noncomputable def clMap16_1 : Map ClName := cl_map% 16 1

/-- **`claim_list_last__L16_L1`'s core function is linked to `clRef 16 1`.** -/
theorem cl_linked16_1 : clMap16_1.check Fn.«claim_list_last__L16_L1».core (clRef 16 1) = true := by
  decide +kernel

/-- **`claim_list_last__L16_L1`'s core IR is its meaning.** -/
theorem claim_list_last16_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_last__L16_L1» args rets ↔ ClaimLastM 16 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_last__L16_L1») (f := fn% «claim_list_last__L16_L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.check_sem_iff cl_linked16_1 _ _).trans (clRef_sem 16 1 rd _ _)

/-- **`claim_list_last`'s specializations, by index.** -/
theorem cl_iff (rd : Reader) : ∀ k f, k < 17 → f < 2 → ∀ args rets : List E,
    coreProgram.Rel rd (clNames.getD (17 * f + k) 0) args rets ↔ ClaimLastM k f rd args rets
  | 0, 0, _, _ => claim_list_last0_0_iff rd
  | 1, 0, _, _ => claim_list_last1_0_iff rd
  | 2, 0, _, _ => claim_list_last2_0_iff rd
  | 3, 0, _, _ => claim_list_last3_0_iff rd
  | 4, 0, _, _ => claim_list_last4_0_iff rd
  | 5, 0, _, _ => claim_list_last5_0_iff rd
  | 6, 0, _, _ => claim_list_last6_0_iff rd
  | 7, 0, _, _ => claim_list_last7_0_iff rd
  | 8, 0, _, _ => claim_list_last8_0_iff rd
  | 9, 0, _, _ => claim_list_last9_0_iff rd
  | 10, 0, _, _ => claim_list_last10_0_iff rd
  | 11, 0, _, _ => claim_list_last11_0_iff rd
  | 12, 0, _, _ => claim_list_last12_0_iff rd
  | 13, 0, _, _ => claim_list_last13_0_iff rd
  | 14, 0, _, _ => claim_list_last14_0_iff rd
  | 15, 0, _, _ => claim_list_last15_0_iff rd
  | 16, 0, _, _ => claim_list_last16_0_iff rd
  | 0, 1, _, _ => claim_list_last0_1_iff rd
  | 1, 1, _, _ => claim_list_last1_1_iff rd
  | 2, 1, _, _ => claim_list_last2_1_iff rd
  | 3, 1, _, _ => claim_list_last3_1_iff rd
  | 4, 1, _, _ => claim_list_last4_1_iff rd
  | 5, 1, _, _ => claim_list_last5_1_iff rd
  | 6, 1, _, _ => claim_list_last6_1_iff rd
  | 7, 1, _, _ => claim_list_last7_1_iff rd
  | 8, 1, _, _ => claim_list_last8_1_iff rd
  | 9, 1, _, _ => claim_list_last9_1_iff rd
  | 10, 1, _, _ => claim_list_last10_1_iff rd
  | 11, 1, _, _ => claim_list_last11_1_iff rd
  | 12, 1, _, _ => claim_list_last12_1_iff rd
  | 13, 1, _, _ => claim_list_last13_1_iff rd
  | 14, 1, _, _ => claim_list_last14_1_iff rd
  | 15, 1, _, _ => claim_list_last15_1_iff rd
  | 16, 1, _, _ => claim_list_last16_1_iff rd
  | k + 17, _, hk, _ => absurd hk (by omega)
  | _, f + 2, _, hf => absurd hf (by omega)

end
end LeanVM.Guest.B1.Digest
