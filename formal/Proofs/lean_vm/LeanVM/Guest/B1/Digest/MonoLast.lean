/-
  LeanVM.Guest.B1.Digest.MonoLast

  B1 for `child_claim_list_mono_last__L{k}_L{cells}`: the last entries of a child's list, by hinted gaps.
-/

module

public import LeanVM.Guest.B1.Digest.MonoLastRef
public import LeanVM.Guest.B1.Digest.ListFns
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Digest.MonoLastRef

/-!
# `child_claim_list_mono_last__L{k}_L{cells}`, linked

Each specialization, `k ≤ 16` entries of `cells` cells, is its reference function `cmlRef cells k`
(`cml_linked{cells}_{k}`, one kernel evaluation of the link check against the map `cml_map%` computes at
elaboration), so its core relation is `MonoLastM cells k` (`monoLast_iff_of_linked`; `ml_iff` at each compiled size, by its
index in the size's names).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for CmName

/-- `cml_map% nc k`: the map of `child_claim_list_mono_last__L{k}_L{nc}`'s core function and `cmlRef nc k`, as a literal. -/
syntax (name := cmlMapStx) "cml_map% " num num : term

open Lean Elab Term in
def elabCmlMap : TermElab := fun stx _ => do
  let nc := stx[1].isNatLit?.getD 0
  let k := stx[2].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn s!"child_claim_list_mono_last__L{k}_L{nc}") "core"
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) (cmlRef nc k))

end

attribute [local term_elab cmlMapStx] elabCmlMap

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- **A core function linked to `cmlRef nc k` has `MonoLastM nc k` as its relation.** -/
theorem monoLast_iff_of_linked {nc k : ℕ} (hnc : 1 ≤ nc) {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {m : Map CmName} (h : m.check fn (cmlRef nc k) = true) (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd f args rets ↔ MonoLastM nc k rd args rets :=
  (rel_iff_sem hf _ _).trans <| (Map.check_sem_iff h _ _).trans (cmlRef_sem hnc k rd _ _)

/-! ## Signature claims -/

/-- `child_claim_list_mono_last__L0_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_0 : Map CmName := cml_map% 5 0

/-- **`child_claim_list_mono_last__L0_L5`'s core function is linked to `cmlRef 5 0`.** -/
theorem cml_linked5_0 : cmlMap5_0.check Fn.«child_claim_list_mono_last__L0_L5».core (cmlRef 5 0) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L1_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_1 : Map CmName := cml_map% 5 1

/-- **`child_claim_list_mono_last__L1_L5`'s core function is linked to `cmlRef 5 1`.** -/
theorem cml_linked5_1 : cmlMap5_1.check Fn.«child_claim_list_mono_last__L1_L5».core (cmlRef 5 1) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L2_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_2 : Map CmName := cml_map% 5 2

/-- **`child_claim_list_mono_last__L2_L5`'s core function is linked to `cmlRef 5 2`.** -/
theorem cml_linked5_2 : cmlMap5_2.check Fn.«child_claim_list_mono_last__L2_L5».core (cmlRef 5 2) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L3_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_3 : Map CmName := cml_map% 5 3

/-- **`child_claim_list_mono_last__L3_L5`'s core function is linked to `cmlRef 5 3`.** -/
theorem cml_linked5_3 : cmlMap5_3.check Fn.«child_claim_list_mono_last__L3_L5».core (cmlRef 5 3) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L4_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_4 : Map CmName := cml_map% 5 4

/-- **`child_claim_list_mono_last__L4_L5`'s core function is linked to `cmlRef 5 4`.** -/
theorem cml_linked5_4 : cmlMap5_4.check Fn.«child_claim_list_mono_last__L4_L5».core (cmlRef 5 4) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L5_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_5 : Map CmName := cml_map% 5 5

/-- **`child_claim_list_mono_last__L5_L5`'s core function is linked to `cmlRef 5 5`.** -/
theorem cml_linked5_5 : cmlMap5_5.check Fn.«child_claim_list_mono_last__L5_L5».core (cmlRef 5 5) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L6_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_6 : Map CmName := cml_map% 5 6

/-- **`child_claim_list_mono_last__L6_L5`'s core function is linked to `cmlRef 5 6`.** -/
theorem cml_linked5_6 : cmlMap5_6.check Fn.«child_claim_list_mono_last__L6_L5».core (cmlRef 5 6) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L7_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_7 : Map CmName := cml_map% 5 7

/-- **`child_claim_list_mono_last__L7_L5`'s core function is linked to `cmlRef 5 7`.** -/
theorem cml_linked5_7 : cmlMap5_7.check Fn.«child_claim_list_mono_last__L7_L5».core (cmlRef 5 7) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L8_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_8 : Map CmName := cml_map% 5 8

/-- **`child_claim_list_mono_last__L8_L5`'s core function is linked to `cmlRef 5 8`.** -/
theorem cml_linked5_8 : cmlMap5_8.check Fn.«child_claim_list_mono_last__L8_L5».core (cmlRef 5 8) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L9_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_9 : Map CmName := cml_map% 5 9

/-- **`child_claim_list_mono_last__L9_L5`'s core function is linked to `cmlRef 5 9`.** -/
theorem cml_linked5_9 : cmlMap5_9.check Fn.«child_claim_list_mono_last__L9_L5».core (cmlRef 5 9) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L10_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_10 : Map CmName := cml_map% 5 10

/-- **`child_claim_list_mono_last__L10_L5`'s core function is linked to `cmlRef 5 10`.** -/
theorem cml_linked5_10 : cmlMap5_10.check Fn.«child_claim_list_mono_last__L10_L5».core (cmlRef 5 10) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L11_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_11 : Map CmName := cml_map% 5 11

/-- **`child_claim_list_mono_last__L11_L5`'s core function is linked to `cmlRef 5 11`.** -/
theorem cml_linked5_11 : cmlMap5_11.check Fn.«child_claim_list_mono_last__L11_L5».core (cmlRef 5 11) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L12_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_12 : Map CmName := cml_map% 5 12

/-- **`child_claim_list_mono_last__L12_L5`'s core function is linked to `cmlRef 5 12`.** -/
theorem cml_linked5_12 : cmlMap5_12.check Fn.«child_claim_list_mono_last__L12_L5».core (cmlRef 5 12) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L13_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_13 : Map CmName := cml_map% 5 13

/-- **`child_claim_list_mono_last__L13_L5`'s core function is linked to `cmlRef 5 13`.** -/
theorem cml_linked5_13 : cmlMap5_13.check Fn.«child_claim_list_mono_last__L13_L5».core (cmlRef 5 13) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L14_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_14 : Map CmName := cml_map% 5 14

/-- **`child_claim_list_mono_last__L14_L5`'s core function is linked to `cmlRef 5 14`.** -/
theorem cml_linked5_14 : cmlMap5_14.check Fn.«child_claim_list_mono_last__L14_L5».core (cmlRef 5 14) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L15_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_15 : Map CmName := cml_map% 5 15

/-- **`child_claim_list_mono_last__L15_L5`'s core function is linked to `cmlRef 5 15`.** -/
theorem cml_linked5_15 : cmlMap5_15.check Fn.«child_claim_list_mono_last__L15_L5».core (cmlRef 5 15) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L16_L5`'s map, computed at elaboration. -/
noncomputable def cmlMap5_16 : Map CmName := cml_map% 5 16

/-- **`child_claim_list_mono_last__L16_L5`'s core function is linked to `cmlRef 5 16`.** -/
theorem cml_linked5_16 : cmlMap5_16.check Fn.«child_claim_list_mono_last__L16_L5».core (cmlRef 5 16) = true := by
  decide +kernel

/-! ## leanPCS statements -/

/-- `child_claim_list_mono_last__L0_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_0 : Map CmName := cml_map% 3 0

/-- **`child_claim_list_mono_last__L0_L3`'s core function is linked to `cmlRef 3 0`.** -/
theorem cml_linked3_0 : cmlMap3_0.check Fn.«child_claim_list_mono_last__L0_L3».core (cmlRef 3 0) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L1_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_1 : Map CmName := cml_map% 3 1

/-- **`child_claim_list_mono_last__L1_L3`'s core function is linked to `cmlRef 3 1`.** -/
theorem cml_linked3_1 : cmlMap3_1.check Fn.«child_claim_list_mono_last__L1_L3».core (cmlRef 3 1) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L2_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_2 : Map CmName := cml_map% 3 2

/-- **`child_claim_list_mono_last__L2_L3`'s core function is linked to `cmlRef 3 2`.** -/
theorem cml_linked3_2 : cmlMap3_2.check Fn.«child_claim_list_mono_last__L2_L3».core (cmlRef 3 2) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L3_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_3 : Map CmName := cml_map% 3 3

/-- **`child_claim_list_mono_last__L3_L3`'s core function is linked to `cmlRef 3 3`.** -/
theorem cml_linked3_3 : cmlMap3_3.check Fn.«child_claim_list_mono_last__L3_L3».core (cmlRef 3 3) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L4_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_4 : Map CmName := cml_map% 3 4

/-- **`child_claim_list_mono_last__L4_L3`'s core function is linked to `cmlRef 3 4`.** -/
theorem cml_linked3_4 : cmlMap3_4.check Fn.«child_claim_list_mono_last__L4_L3».core (cmlRef 3 4) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L5_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_5 : Map CmName := cml_map% 3 5

/-- **`child_claim_list_mono_last__L5_L3`'s core function is linked to `cmlRef 3 5`.** -/
theorem cml_linked3_5 : cmlMap3_5.check Fn.«child_claim_list_mono_last__L5_L3».core (cmlRef 3 5) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L6_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_6 : Map CmName := cml_map% 3 6

/-- **`child_claim_list_mono_last__L6_L3`'s core function is linked to `cmlRef 3 6`.** -/
theorem cml_linked3_6 : cmlMap3_6.check Fn.«child_claim_list_mono_last__L6_L3».core (cmlRef 3 6) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L7_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_7 : Map CmName := cml_map% 3 7

/-- **`child_claim_list_mono_last__L7_L3`'s core function is linked to `cmlRef 3 7`.** -/
theorem cml_linked3_7 : cmlMap3_7.check Fn.«child_claim_list_mono_last__L7_L3».core (cmlRef 3 7) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L8_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_8 : Map CmName := cml_map% 3 8

/-- **`child_claim_list_mono_last__L8_L3`'s core function is linked to `cmlRef 3 8`.** -/
theorem cml_linked3_8 : cmlMap3_8.check Fn.«child_claim_list_mono_last__L8_L3».core (cmlRef 3 8) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L9_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_9 : Map CmName := cml_map% 3 9

/-- **`child_claim_list_mono_last__L9_L3`'s core function is linked to `cmlRef 3 9`.** -/
theorem cml_linked3_9 : cmlMap3_9.check Fn.«child_claim_list_mono_last__L9_L3».core (cmlRef 3 9) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L10_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_10 : Map CmName := cml_map% 3 10

/-- **`child_claim_list_mono_last__L10_L3`'s core function is linked to `cmlRef 3 10`.** -/
theorem cml_linked3_10 : cmlMap3_10.check Fn.«child_claim_list_mono_last__L10_L3».core (cmlRef 3 10) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L11_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_11 : Map CmName := cml_map% 3 11

/-- **`child_claim_list_mono_last__L11_L3`'s core function is linked to `cmlRef 3 11`.** -/
theorem cml_linked3_11 : cmlMap3_11.check Fn.«child_claim_list_mono_last__L11_L3».core (cmlRef 3 11) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L12_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_12 : Map CmName := cml_map% 3 12

/-- **`child_claim_list_mono_last__L12_L3`'s core function is linked to `cmlRef 3 12`.** -/
theorem cml_linked3_12 : cmlMap3_12.check Fn.«child_claim_list_mono_last__L12_L3».core (cmlRef 3 12) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L13_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_13 : Map CmName := cml_map% 3 13

/-- **`child_claim_list_mono_last__L13_L3`'s core function is linked to `cmlRef 3 13`.** -/
theorem cml_linked3_13 : cmlMap3_13.check Fn.«child_claim_list_mono_last__L13_L3».core (cmlRef 3 13) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L14_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_14 : Map CmName := cml_map% 3 14

/-- **`child_claim_list_mono_last__L14_L3`'s core function is linked to `cmlRef 3 14`.** -/
theorem cml_linked3_14 : cmlMap3_14.check Fn.«child_claim_list_mono_last__L14_L3».core (cmlRef 3 14) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L15_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_15 : Map CmName := cml_map% 3 15

/-- **`child_claim_list_mono_last__L15_L3`'s core function is linked to `cmlRef 3 15`.** -/
theorem cml_linked3_15 : cmlMap3_15.check Fn.«child_claim_list_mono_last__L15_L3».core (cmlRef 3 15) = true := by
  decide +kernel

/-- `child_claim_list_mono_last__L16_L3`'s map, computed at elaboration. -/
noncomputable def cmlMap3_16 : Map CmName := cml_map% 3 16

/-- **`child_claim_list_mono_last__L16_L3`'s core function is linked to `cmlRef 3 16`.** -/
theorem cml_linked3_16 : cmlMap3_16.check Fn.«child_claim_list_mono_last__L16_L3».core (cmlRef 3 16) = true := by
  decide +kernel

/-! ## By index -/

private theorem ml_iff5 (rd : Reader) : ∀ k, k < 17 → ∀ args rets : List E,
    coreProgram.Rel rd (listFns5.monoLast.getD k 0) args rets ↔ MonoLastM listFns5.cells k rd args rets
  | 0, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L0_L5» cml_linked5_0 rd
  | 1, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L1_L5» cml_linked5_1 rd
  | 2, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L2_L5» cml_linked5_2 rd
  | 3, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L3_L5» cml_linked5_3 rd
  | 4, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L4_L5» cml_linked5_4 rd
  | 5, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L5_L5» cml_linked5_5 rd
  | 6, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L6_L5» cml_linked5_6 rd
  | 7, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L7_L5» cml_linked5_7 rd
  | 8, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L8_L5» cml_linked5_8 rd
  | 9, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L9_L5» cml_linked5_9 rd
  | 10, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L10_L5» cml_linked5_10 rd
  | 11, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L11_L5» cml_linked5_11 rd
  | 12, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L12_L5» cml_linked5_12 rd
  | 13, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L13_L5» cml_linked5_13 rd
  | 14, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L14_L5» cml_linked5_14 rd
  | 15, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L15_L5» cml_linked5_15 rd
  | 16, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L16_L5» cml_linked5_16 rd
  | k + 17, hk => absurd hk (by omega)

private theorem ml_iff3 (rd : Reader) : ∀ k, k < 17 → ∀ args rets : List E,
    coreProgram.Rel rd (listFns3.monoLast.getD k 0) args rets ↔ MonoLastM listFns3.cells k rd args rets
  | 0, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L0_L3» cml_linked3_0 rd
  | 1, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L1_L3» cml_linked3_1 rd
  | 2, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L2_L3» cml_linked3_2 rd
  | 3, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L3_L3» cml_linked3_3 rd
  | 4, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L4_L3» cml_linked3_4 rd
  | 5, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L5_L3» cml_linked3_5 rd
  | 6, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L6_L3» cml_linked3_6 rd
  | 7, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L7_L3» cml_linked3_7 rd
  | 8, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L8_L3» cml_linked3_8 rd
  | 9, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L9_L3» cml_linked3_9 rd
  | 10, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L10_L3» cml_linked3_10 rd
  | 11, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L11_L3» cml_linked3_11 rd
  | 12, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L12_L3» cml_linked3_12 rd
  | 13, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L13_L3» cml_linked3_13 rd
  | 14, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L14_L3» cml_linked3_14 rd
  | 15, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L15_L3» cml_linked3_15 rd
  | 16, _ => monoLast_iff_of_linked (by decide) find% «child_claim_list_mono_last__L16_L3» cml_linked3_16 rd
  | k + 17, hk => absurd hk (by omega)

/-- **`child_claim_list_mono_last`'s specializations at a compiled size, by index.** -/
theorem ml_iff {W : ListFns} (hW : W ∈ listFnsAll) (rd : Reader) : ∀ k, k < 17 → ∀ args rets : List E,
    coreProgram.Rel rd (W.monoLast.getD k 0) args rets ↔ MonoLastM W.cells k rd args rets :=
  forall_listFnsAll (p := fun W => ∀ k, k < 17 → ∀ args rets : List E,
    coreProgram.Rel rd (W.monoLast.getD k 0) args rets ↔ MonoLastM W.cells k rd args rets)
    (ml_iff5 rd) (ml_iff3 rd) W hW

end
end LeanVM.Guest.B1.Digest
