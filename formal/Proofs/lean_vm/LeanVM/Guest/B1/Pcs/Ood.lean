/-
  LeanVM.Guest.B1.Pcs.Ood

  B1 for `pcs_ood_coordinate`: a coordinate of the out-of-domain point.
-/

module

public import LeanVM.Guest.B1.Pcs.OodRef
public import LeanVM.Guest.B1.Pcs.ByteFns
public import LeanVM.Guest.B1.Pcs.Roles
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Digest.RefSeed
meta import LeanVM.Guest.B1.Pcs.OodRef

/-!
# `pcs_ood_coordinate`, linked

`oc_linked` is one kernel evaluation of the link check, calls included, of `pcs_ood_coordinate`
against `ocRef`, on a map computed when this module is elaborated (`inferSparse`: `split_limbs`
reads its hinted limb in a sum before the `assert_in_k` that names it).

* **`pcs_ood_coordinate_iff`**: on a memory image, the window table, four cells with zero top
  limbs that hold the out-of-domain input, and `b = g^i` with `i < 32`, the function's core
  relation is "it returns `oodCoordinate n root i`".
* `pcs_ood_coordinate_meaning`: `MeaningOodCoordinate n root i` (`Roles.lean`) of the returned
  word, for `i < n ≤ 32`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for OcName

/-- `oc_map%`: the map of `pcs_ood_coordinate`'s core function and `ocRef`, as a literal. -/
syntax (name := ocMapStx) "oc_map%" : term

open Lean Elab Term in
def elabOcMap : TermElab := fun _ _ => do
  let f ← Ref.Elab.decFn (Name.str (Name.str `LeanVM.Guest.Fn "pcs_ood_coordinate") "core")
  return Ref.Elab.mapE (inferSparse f (ocRef 0 fun _ _ _ => True))

end

attribute [local term_elab ocMapStx] elabOcMap

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.B1 LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol
open LeanVM.Protocol.Verifier (gen)
open LeanPcs (Digest320)

@[expose] public section

/-- `pcs_ood_coordinate`'s map, computed at elaboration. -/
noncomputable def ocMap : Map OcName := oc_map%

/-- **`pcs_ood_coordinate`'s core function is linked to `ocRef`**, calls included. -/
theorem oc_linked : ocMap.checkC Fn.«pcs_ood_coordinate».core
    (ocRef fn_idx% «pcs_reverse» fun rd => coreProgram.Rel rd fn_idx% «pcs_reverse») = true := by
  decide +kernel

/-- `ocRef`'s calls name `pcs_reverse`'s relation. -/
private theorem oc_callsOk (rd : Reader) : Cmd.CallsOk (coreProgram.Rel rd) rd
    (ocRef fn_idx% «pcs_reverse» fun rd => coreProgram.Rel rd fn_idx% «pcs_reverse»).body :=
  ⟨trivial, trivial, trivial, trivial, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, trivial⟩

/-- **`pcs_ood_coordinate`'s core IR is its meaning**: on a memory image, the window table, four
cells with zero top limbs that hold the out-of-domain input of `root`, and `b = g^i` with
`i < 32`, it returns coordinate `i` of the out-of-domain point. -/
theorem pcs_ood_coordinate_iff {rd : Reader} (hr : GrindImage rd) {tabs c0 c1 c2 rend : E}
    (ht : WinTabs rd tabs) {n i : ℕ} {root : Digest320} (hi : i < 32)
    (hbytes : cellsBytes [c0, c1, c2, rend] = oodInput n root ++ List.replicate 11 0)
    (htop : c0.limb 2 = 0 ∧ c1.limb 2 = 0 ∧ c2.limb 2 = 0 ∧ rend.limb 2 = 0) (rets : List E) :
    coreProgram.Rel rd fn_idx% «pcs_ood_coordinate» [tabs, c0, c1, c2, rend, gen ^ i] rets ↔
      rets = [oodCoordinate n root i] :=
  ((rel_iff_sem find% «pcs_ood_coordinate» _ _).trans
    (Map.checkC_sem_iff oc_linked _ _ (oc_callsOk rd))).trans
    (ocRef_sem ht hi (fun x rets => pcs_reverse_holds hr ht x rets) hbytes htop rets)

/-- **`pcs_ood_coordinate` returns a coordinate of the out-of-domain point**
(`MeaningOodCoordinate`), for a commitment to `2^n` words, `n ≤ 32`, and `b = g^i`, `i < n`. -/
theorem pcs_ood_coordinate_meaning {rd : Reader} (hr : GrindImage rd) {tabs c0 c1 c2 rend : E}
    (ht : WinTabs rd tabs) {n i : ℕ} {root : Digest320} (hin : i < n) (h32 : n ≤ 32)
    (hbytes : cellsBytes [c0, c1, c2, rend] = oodInput n root ++ List.replicate 11 0)
    (htop : c0.limb 2 = 0 ∧ c1.limb 2 = 0 ∧ c2.limb 2 = 0 ∧ rend.limb 2 = 0) {ret : E}
    (h : coreProgram.Rel rd fn_idx% «pcs_ood_coordinate» [tabs, c0, c1, c2, rend, gen ^ i] [ret]) :
    MeaningOodCoordinate n root i ret := by
  have he := (pcs_ood_coordinate_iff hr ht (by omega) hbytes htop _).mp h
  simp only [List.cons.injEq, and_true] at he
  rw [MeaningOodCoordinate, he]
  exact oodPoint_getElem? hin root

end
end LeanVM.Guest.B1.Pcs
