/-
  LeanVM.Guest.B1.Digest.MonoLast

  B1 for `child_claim_list_mono_last__L{k}_L{f}`: the last claims of a child's claim list, walked by hinted gaps and
  hashed.
-/

module

public import LeanVM.Guest.B1.Digest.MonoLastRef
public import LeanVM.Guest.B1.Digest.MonoDefs
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Digest.MonoLastRef

/-!
# `child_claim_list_mono_last__L{k}_L{f}`, linked

Each specialization, `k ≤ 16` claims and `fresh = f`, is its reference function `cmlRef k f`
(`cml_linked{k}_{f}`, one kernel evaluation of the link check against the map `cml_map%` computes at
elaboration), so its core relation is `MonoLastM k f` (`child_claim_list_mono_last{k}_{f}_iff`;
`ml_iff` by its index in `mlNames`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for CmName

/-- `cml_map% k f`: the map of `child_claim_list_mono_last__L{k}_L{f}`'s core function and `cmlRef k f`, as a
literal. -/
syntax (name := cmlMapStx) "cml_map% " num num : term

open Lean Elab Term in
def elabCmlMap : TermElab := fun stx _ => do
  let k := stx[1].isNatLit?.getD 0
  let f := stx[2].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn s!"child_claim_list_mono_last__L{k}_L{f}") "core"
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) (cmlRef k f))

end

attribute [local term_elab cmlMapStx] elabCmlMap

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- `child_claim_list_mono_last__L0_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap0_0 : Map CmName := cml_map% 0 0

/-- **`child_claim_list_mono_last__L0_L0`'s core function is linked to `cmlRef 0 0`.** -/
theorem cml_linked0_0 : cmlMap0_0.check Fn.«child_claim_list_mono_last__L0_L0».core (cmlRef 0 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L0_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last0_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L0_L0» args rets ↔ MonoLastM 0 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L0_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked0_0 _ _).trans (cmlRef_sem 0 0 rd _ _)

/-- `child_claim_list_mono_last__L1_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap1_0 : Map CmName := cml_map% 1 0

/-- **`child_claim_list_mono_last__L1_L0`'s core function is linked to `cmlRef 1 0`.** -/
theorem cml_linked1_0 : cmlMap1_0.check Fn.«child_claim_list_mono_last__L1_L0».core (cmlRef 1 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L1_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last1_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L1_L0» args rets ↔ MonoLastM 1 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L1_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked1_0 _ _).trans (cmlRef_sem 1 0 rd _ _)

/-- `child_claim_list_mono_last__L2_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap2_0 : Map CmName := cml_map% 2 0

/-- **`child_claim_list_mono_last__L2_L0`'s core function is linked to `cmlRef 2 0`.** -/
theorem cml_linked2_0 : cmlMap2_0.check Fn.«child_claim_list_mono_last__L2_L0».core (cmlRef 2 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L2_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last2_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L2_L0» args rets ↔ MonoLastM 2 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L2_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked2_0 _ _).trans (cmlRef_sem 2 0 rd _ _)

/-- `child_claim_list_mono_last__L3_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap3_0 : Map CmName := cml_map% 3 0

/-- **`child_claim_list_mono_last__L3_L0`'s core function is linked to `cmlRef 3 0`.** -/
theorem cml_linked3_0 : cmlMap3_0.check Fn.«child_claim_list_mono_last__L3_L0».core (cmlRef 3 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L3_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last3_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L3_L0» args rets ↔ MonoLastM 3 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L3_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked3_0 _ _).trans (cmlRef_sem 3 0 rd _ _)

/-- `child_claim_list_mono_last__L4_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap4_0 : Map CmName := cml_map% 4 0

/-- **`child_claim_list_mono_last__L4_L0`'s core function is linked to `cmlRef 4 0`.** -/
theorem cml_linked4_0 : cmlMap4_0.check Fn.«child_claim_list_mono_last__L4_L0».core (cmlRef 4 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L4_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last4_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L4_L0» args rets ↔ MonoLastM 4 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L4_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked4_0 _ _).trans (cmlRef_sem 4 0 rd _ _)

/-- `child_claim_list_mono_last__L5_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap5_0 : Map CmName := cml_map% 5 0

/-- **`child_claim_list_mono_last__L5_L0`'s core function is linked to `cmlRef 5 0`.** -/
theorem cml_linked5_0 : cmlMap5_0.check Fn.«child_claim_list_mono_last__L5_L0».core (cmlRef 5 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L5_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last5_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L5_L0» args rets ↔ MonoLastM 5 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L5_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked5_0 _ _).trans (cmlRef_sem 5 0 rd _ _)

/-- `child_claim_list_mono_last__L6_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap6_0 : Map CmName := cml_map% 6 0

/-- **`child_claim_list_mono_last__L6_L0`'s core function is linked to `cmlRef 6 0`.** -/
theorem cml_linked6_0 : cmlMap6_0.check Fn.«child_claim_list_mono_last__L6_L0».core (cmlRef 6 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L6_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last6_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L6_L0» args rets ↔ MonoLastM 6 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L6_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked6_0 _ _).trans (cmlRef_sem 6 0 rd _ _)

/-- `child_claim_list_mono_last__L7_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap7_0 : Map CmName := cml_map% 7 0

/-- **`child_claim_list_mono_last__L7_L0`'s core function is linked to `cmlRef 7 0`.** -/
theorem cml_linked7_0 : cmlMap7_0.check Fn.«child_claim_list_mono_last__L7_L0».core (cmlRef 7 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L7_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last7_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L7_L0» args rets ↔ MonoLastM 7 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L7_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked7_0 _ _).trans (cmlRef_sem 7 0 rd _ _)

/-- `child_claim_list_mono_last__L8_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap8_0 : Map CmName := cml_map% 8 0

/-- **`child_claim_list_mono_last__L8_L0`'s core function is linked to `cmlRef 8 0`.** -/
theorem cml_linked8_0 : cmlMap8_0.check Fn.«child_claim_list_mono_last__L8_L0».core (cmlRef 8 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L8_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last8_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L8_L0» args rets ↔ MonoLastM 8 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L8_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked8_0 _ _).trans (cmlRef_sem 8 0 rd _ _)

/-- `child_claim_list_mono_last__L9_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap9_0 : Map CmName := cml_map% 9 0

/-- **`child_claim_list_mono_last__L9_L0`'s core function is linked to `cmlRef 9 0`.** -/
theorem cml_linked9_0 : cmlMap9_0.check Fn.«child_claim_list_mono_last__L9_L0».core (cmlRef 9 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L9_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last9_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L9_L0» args rets ↔ MonoLastM 9 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L9_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked9_0 _ _).trans (cmlRef_sem 9 0 rd _ _)

/-- `child_claim_list_mono_last__L10_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap10_0 : Map CmName := cml_map% 10 0

/-- **`child_claim_list_mono_last__L10_L0`'s core function is linked to `cmlRef 10 0`.** -/
theorem cml_linked10_0 : cmlMap10_0.check Fn.«child_claim_list_mono_last__L10_L0».core (cmlRef 10 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L10_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last10_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L10_L0» args rets ↔ MonoLastM 10 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L10_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked10_0 _ _).trans (cmlRef_sem 10 0 rd _ _)

/-- `child_claim_list_mono_last__L11_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap11_0 : Map CmName := cml_map% 11 0

/-- **`child_claim_list_mono_last__L11_L0`'s core function is linked to `cmlRef 11 0`.** -/
theorem cml_linked11_0 : cmlMap11_0.check Fn.«child_claim_list_mono_last__L11_L0».core (cmlRef 11 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L11_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last11_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L11_L0» args rets ↔ MonoLastM 11 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L11_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked11_0 _ _).trans (cmlRef_sem 11 0 rd _ _)

/-- `child_claim_list_mono_last__L12_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap12_0 : Map CmName := cml_map% 12 0

/-- **`child_claim_list_mono_last__L12_L0`'s core function is linked to `cmlRef 12 0`.** -/
theorem cml_linked12_0 : cmlMap12_0.check Fn.«child_claim_list_mono_last__L12_L0».core (cmlRef 12 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L12_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last12_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L12_L0» args rets ↔ MonoLastM 12 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L12_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked12_0 _ _).trans (cmlRef_sem 12 0 rd _ _)

/-- `child_claim_list_mono_last__L13_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap13_0 : Map CmName := cml_map% 13 0

/-- **`child_claim_list_mono_last__L13_L0`'s core function is linked to `cmlRef 13 0`.** -/
theorem cml_linked13_0 : cmlMap13_0.check Fn.«child_claim_list_mono_last__L13_L0».core (cmlRef 13 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L13_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last13_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L13_L0» args rets ↔ MonoLastM 13 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L13_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked13_0 _ _).trans (cmlRef_sem 13 0 rd _ _)

/-- `child_claim_list_mono_last__L14_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap14_0 : Map CmName := cml_map% 14 0

/-- **`child_claim_list_mono_last__L14_L0`'s core function is linked to `cmlRef 14 0`.** -/
theorem cml_linked14_0 : cmlMap14_0.check Fn.«child_claim_list_mono_last__L14_L0».core (cmlRef 14 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L14_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last14_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L14_L0» args rets ↔ MonoLastM 14 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L14_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked14_0 _ _).trans (cmlRef_sem 14 0 rd _ _)

/-- `child_claim_list_mono_last__L15_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap15_0 : Map CmName := cml_map% 15 0

/-- **`child_claim_list_mono_last__L15_L0`'s core function is linked to `cmlRef 15 0`.** -/
theorem cml_linked15_0 : cmlMap15_0.check Fn.«child_claim_list_mono_last__L15_L0».core (cmlRef 15 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L15_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last15_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L15_L0» args rets ↔ MonoLastM 15 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L15_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked15_0 _ _).trans (cmlRef_sem 15 0 rd _ _)

/-- `child_claim_list_mono_last__L16_L0`'s map, computed at elaboration. -/
noncomputable def cmlMap16_0 : Map CmName := cml_map% 16 0

/-- **`child_claim_list_mono_last__L16_L0`'s core function is linked to `cmlRef 16 0`.** -/
theorem cml_linked16_0 : cmlMap16_0.check Fn.«child_claim_list_mono_last__L16_L0».core (cmlRef 16 0) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L16_L0`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last16_0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L16_L0» args rets ↔ MonoLastM 16 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L16_L0») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked16_0 _ _).trans (cmlRef_sem 16 0 rd _ _)

/-- `child_claim_list_mono_last__L0_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap0_1 : Map CmName := cml_map% 0 1

/-- **`child_claim_list_mono_last__L0_L1`'s core function is linked to `cmlRef 0 1`.** -/
theorem cml_linked0_1 : cmlMap0_1.check Fn.«child_claim_list_mono_last__L0_L1».core (cmlRef 0 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L0_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last0_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L0_L1» args rets ↔ MonoLastM 0 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L0_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked0_1 _ _).trans (cmlRef_sem 0 1 rd _ _)

/-- `child_claim_list_mono_last__L1_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap1_1 : Map CmName := cml_map% 1 1

/-- **`child_claim_list_mono_last__L1_L1`'s core function is linked to `cmlRef 1 1`.** -/
theorem cml_linked1_1 : cmlMap1_1.check Fn.«child_claim_list_mono_last__L1_L1».core (cmlRef 1 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L1_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last1_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L1_L1» args rets ↔ MonoLastM 1 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L1_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked1_1 _ _).trans (cmlRef_sem 1 1 rd _ _)

/-- `child_claim_list_mono_last__L2_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap2_1 : Map CmName := cml_map% 2 1

/-- **`child_claim_list_mono_last__L2_L1`'s core function is linked to `cmlRef 2 1`.** -/
theorem cml_linked2_1 : cmlMap2_1.check Fn.«child_claim_list_mono_last__L2_L1».core (cmlRef 2 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L2_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last2_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L2_L1» args rets ↔ MonoLastM 2 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L2_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked2_1 _ _).trans (cmlRef_sem 2 1 rd _ _)

/-- `child_claim_list_mono_last__L3_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap3_1 : Map CmName := cml_map% 3 1

/-- **`child_claim_list_mono_last__L3_L1`'s core function is linked to `cmlRef 3 1`.** -/
theorem cml_linked3_1 : cmlMap3_1.check Fn.«child_claim_list_mono_last__L3_L1».core (cmlRef 3 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L3_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last3_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L3_L1» args rets ↔ MonoLastM 3 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L3_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked3_1 _ _).trans (cmlRef_sem 3 1 rd _ _)

/-- `child_claim_list_mono_last__L4_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap4_1 : Map CmName := cml_map% 4 1

/-- **`child_claim_list_mono_last__L4_L1`'s core function is linked to `cmlRef 4 1`.** -/
theorem cml_linked4_1 : cmlMap4_1.check Fn.«child_claim_list_mono_last__L4_L1».core (cmlRef 4 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L4_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last4_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L4_L1» args rets ↔ MonoLastM 4 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L4_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked4_1 _ _).trans (cmlRef_sem 4 1 rd _ _)

/-- `child_claim_list_mono_last__L5_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap5_1 : Map CmName := cml_map% 5 1

/-- **`child_claim_list_mono_last__L5_L1`'s core function is linked to `cmlRef 5 1`.** -/
theorem cml_linked5_1 : cmlMap5_1.check Fn.«child_claim_list_mono_last__L5_L1».core (cmlRef 5 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L5_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last5_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L5_L1» args rets ↔ MonoLastM 5 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L5_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked5_1 _ _).trans (cmlRef_sem 5 1 rd _ _)

/-- `child_claim_list_mono_last__L6_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap6_1 : Map CmName := cml_map% 6 1

/-- **`child_claim_list_mono_last__L6_L1`'s core function is linked to `cmlRef 6 1`.** -/
theorem cml_linked6_1 : cmlMap6_1.check Fn.«child_claim_list_mono_last__L6_L1».core (cmlRef 6 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L6_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last6_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L6_L1» args rets ↔ MonoLastM 6 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L6_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked6_1 _ _).trans (cmlRef_sem 6 1 rd _ _)

/-- `child_claim_list_mono_last__L7_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap7_1 : Map CmName := cml_map% 7 1

/-- **`child_claim_list_mono_last__L7_L1`'s core function is linked to `cmlRef 7 1`.** -/
theorem cml_linked7_1 : cmlMap7_1.check Fn.«child_claim_list_mono_last__L7_L1».core (cmlRef 7 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L7_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last7_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L7_L1» args rets ↔ MonoLastM 7 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L7_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked7_1 _ _).trans (cmlRef_sem 7 1 rd _ _)

/-- `child_claim_list_mono_last__L8_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap8_1 : Map CmName := cml_map% 8 1

/-- **`child_claim_list_mono_last__L8_L1`'s core function is linked to `cmlRef 8 1`.** -/
theorem cml_linked8_1 : cmlMap8_1.check Fn.«child_claim_list_mono_last__L8_L1».core (cmlRef 8 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L8_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last8_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L8_L1» args rets ↔ MonoLastM 8 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L8_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked8_1 _ _).trans (cmlRef_sem 8 1 rd _ _)

/-- `child_claim_list_mono_last__L9_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap9_1 : Map CmName := cml_map% 9 1

/-- **`child_claim_list_mono_last__L9_L1`'s core function is linked to `cmlRef 9 1`.** -/
theorem cml_linked9_1 : cmlMap9_1.check Fn.«child_claim_list_mono_last__L9_L1».core (cmlRef 9 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L9_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last9_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L9_L1» args rets ↔ MonoLastM 9 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L9_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked9_1 _ _).trans (cmlRef_sem 9 1 rd _ _)

/-- `child_claim_list_mono_last__L10_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap10_1 : Map CmName := cml_map% 10 1

/-- **`child_claim_list_mono_last__L10_L1`'s core function is linked to `cmlRef 10 1`.** -/
theorem cml_linked10_1 : cmlMap10_1.check Fn.«child_claim_list_mono_last__L10_L1».core (cmlRef 10 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L10_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last10_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L10_L1» args rets ↔ MonoLastM 10 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L10_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked10_1 _ _).trans (cmlRef_sem 10 1 rd _ _)

/-- `child_claim_list_mono_last__L11_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap11_1 : Map CmName := cml_map% 11 1

/-- **`child_claim_list_mono_last__L11_L1`'s core function is linked to `cmlRef 11 1`.** -/
theorem cml_linked11_1 : cmlMap11_1.check Fn.«child_claim_list_mono_last__L11_L1».core (cmlRef 11 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L11_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last11_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L11_L1» args rets ↔ MonoLastM 11 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L11_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked11_1 _ _).trans (cmlRef_sem 11 1 rd _ _)

/-- `child_claim_list_mono_last__L12_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap12_1 : Map CmName := cml_map% 12 1

/-- **`child_claim_list_mono_last__L12_L1`'s core function is linked to `cmlRef 12 1`.** -/
theorem cml_linked12_1 : cmlMap12_1.check Fn.«child_claim_list_mono_last__L12_L1».core (cmlRef 12 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L12_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last12_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L12_L1» args rets ↔ MonoLastM 12 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L12_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked12_1 _ _).trans (cmlRef_sem 12 1 rd _ _)

/-- `child_claim_list_mono_last__L13_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap13_1 : Map CmName := cml_map% 13 1

/-- **`child_claim_list_mono_last__L13_L1`'s core function is linked to `cmlRef 13 1`.** -/
theorem cml_linked13_1 : cmlMap13_1.check Fn.«child_claim_list_mono_last__L13_L1».core (cmlRef 13 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L13_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last13_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L13_L1» args rets ↔ MonoLastM 13 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L13_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked13_1 _ _).trans (cmlRef_sem 13 1 rd _ _)

/-- `child_claim_list_mono_last__L14_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap14_1 : Map CmName := cml_map% 14 1

/-- **`child_claim_list_mono_last__L14_L1`'s core function is linked to `cmlRef 14 1`.** -/
theorem cml_linked14_1 : cmlMap14_1.check Fn.«child_claim_list_mono_last__L14_L1».core (cmlRef 14 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L14_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last14_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L14_L1» args rets ↔ MonoLastM 14 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L14_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked14_1 _ _).trans (cmlRef_sem 14 1 rd _ _)

/-- `child_claim_list_mono_last__L15_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap15_1 : Map CmName := cml_map% 15 1

/-- **`child_claim_list_mono_last__L15_L1`'s core function is linked to `cmlRef 15 1`.** -/
theorem cml_linked15_1 : cmlMap15_1.check Fn.«child_claim_list_mono_last__L15_L1».core (cmlRef 15 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L15_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last15_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L15_L1» args rets ↔ MonoLastM 15 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L15_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked15_1 _ _).trans (cmlRef_sem 15 1 rd _ _)

/-- `child_claim_list_mono_last__L16_L1`'s map, computed at elaboration. -/
noncomputable def cmlMap16_1 : Map CmName := cml_map% 16 1

/-- **`child_claim_list_mono_last__L16_L1`'s core function is linked to `cmlRef 16 1`.** -/
theorem cml_linked16_1 : cmlMap16_1.check Fn.«child_claim_list_mono_last__L16_L1».core (cmlRef 16 1) = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L16_L1`'s core IR is its meaning.** -/
theorem child_claim_list_mono_last16_1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_last__L16_L1» args rets ↔ MonoLastM 16 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L16_L1») rfl) _ _).trans <|
    (Map.check_sem_iff cml_linked16_1 _ _).trans (cmlRef_sem 16 1 rd _ _)

/-- **The last claims' core IR is their meaning**, by index `17 f + k` in `mlNames`. -/
theorem ml_iff (rd : Reader) : ∀ k f, k < 17 → f < 2 → ∀ args rets : List E,
    coreProgram.Rel rd (mlNames.getD (17 * f + k) 0) args rets ↔ MonoLastM k f rd args rets
  | 0, 0, _, _ => child_claim_list_mono_last0_0_iff rd
  | 1, 0, _, _ => child_claim_list_mono_last1_0_iff rd
  | 2, 0, _, _ => child_claim_list_mono_last2_0_iff rd
  | 3, 0, _, _ => child_claim_list_mono_last3_0_iff rd
  | 4, 0, _, _ => child_claim_list_mono_last4_0_iff rd
  | 5, 0, _, _ => child_claim_list_mono_last5_0_iff rd
  | 6, 0, _, _ => child_claim_list_mono_last6_0_iff rd
  | 7, 0, _, _ => child_claim_list_mono_last7_0_iff rd
  | 8, 0, _, _ => child_claim_list_mono_last8_0_iff rd
  | 9, 0, _, _ => child_claim_list_mono_last9_0_iff rd
  | 10, 0, _, _ => child_claim_list_mono_last10_0_iff rd
  | 11, 0, _, _ => child_claim_list_mono_last11_0_iff rd
  | 12, 0, _, _ => child_claim_list_mono_last12_0_iff rd
  | 13, 0, _, _ => child_claim_list_mono_last13_0_iff rd
  | 14, 0, _, _ => child_claim_list_mono_last14_0_iff rd
  | 15, 0, _, _ => child_claim_list_mono_last15_0_iff rd
  | 16, 0, _, _ => child_claim_list_mono_last16_0_iff rd
  | 0, 1, _, _ => child_claim_list_mono_last0_1_iff rd
  | 1, 1, _, _ => child_claim_list_mono_last1_1_iff rd
  | 2, 1, _, _ => child_claim_list_mono_last2_1_iff rd
  | 3, 1, _, _ => child_claim_list_mono_last3_1_iff rd
  | 4, 1, _, _ => child_claim_list_mono_last4_1_iff rd
  | 5, 1, _, _ => child_claim_list_mono_last5_1_iff rd
  | 6, 1, _, _ => child_claim_list_mono_last6_1_iff rd
  | 7, 1, _, _ => child_claim_list_mono_last7_1_iff rd
  | 8, 1, _, _ => child_claim_list_mono_last8_1_iff rd
  | 9, 1, _, _ => child_claim_list_mono_last9_1_iff rd
  | 10, 1, _, _ => child_claim_list_mono_last10_1_iff rd
  | 11, 1, _, _ => child_claim_list_mono_last11_1_iff rd
  | 12, 1, _, _ => child_claim_list_mono_last12_1_iff rd
  | 13, 1, _, _ => child_claim_list_mono_last13_1_iff rd
  | 14, 1, _, _ => child_claim_list_mono_last14_1_iff rd
  | 15, 1, _, _ => child_claim_list_mono_last15_1_iff rd
  | 16, 1, _, _ => child_claim_list_mono_last16_1_iff rd
  | k + 17, _, hk, _ => absurd hk (by omega)
  | _, f + 2, _, hf => absurd hf (by omega)

end
end LeanVM.Guest.B1.Digest
