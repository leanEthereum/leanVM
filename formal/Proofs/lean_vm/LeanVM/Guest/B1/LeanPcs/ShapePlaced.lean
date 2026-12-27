/-
  LeanVM.Guest.B1.LeanPcs.ShapePlaced

  `lean_pcs_shape`, placed: on a memory that holds the shape record of a size, by a tree that pops
  nothing and is exact, within its leaf's words.
-/

module

public import LeanVM.Guest.B1.LeanPcs.ShapeFn
public import LeanVM.Guest.B1.LeanPcs.RoundsPlaced
public import LeanVM.Guest.Budget.LeanPcsCount
import LeanVM.Guest.B1.Tables.Kids.Direct
import LeanVM.Guest.B1.Fwd.PureIn
import LeanVM.Guest.B1.Common.NoWitMute
import LeanVM.Guest.Exact.Ok

/-!
# `lean_pcs_shape`, placed

`lean_pcs_shape__L{i}(shape)` stores a constant a cell of the caller's shape record, so it is a pure
leaf that loads the caller's words: complete on every memory that holds the record
(`lean_pcs_shape_complete`), by a tree that pops nothing and is exact at every node.

* `shapeArm_words`: the arm's leaf has a bound, read off an opening's (`openingProofShp_words`);
* `shape_dload`, `shape_pure`, `shape_noWit`, `shape_exactOk`: the seventeen specializations load
  through `shape` within the record, place nothing, pop nothing and have no inexact hint, a kernel
  check each;
* `lean_pcs_shape_completeAt`: completeness at any frame sizes, within a bound of its trees' words;
* **`lean_pcs_shape_placed`**: `PlacedAt` at the arm `n - LEAN_PCS_MIN_VARIABLES` of `lean_pcs_open`'s dispatch,
  the shape `openShp n` lists for it.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

public section

variable {cert : FnId → V → ℕ}

/-! ## The leaf's words -/

/-- The arms of `lean_pcs_open`'s first dispatch, as the count's data lists them, are `shapeFns`. -/
theorem leanPcsShapeArms_eq : leanPcsShapeArms = shapeFns := by decide

/-- **The arm's leaf has a bound**, at every size: an opening's shape has one. -/
theorem shapeArm_words {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    ∃ v, (armShp leanPcsShapeArms (n - leanPcsMinVars) []).eval true wcertOf LeanVM.Guest.Deployed.fs =
      some v := by
  have h := openingProofShp_words h16 h32
  rw [openingProofShp] at h
  obtain ⟨_, h, -⟩ := Shp.eval_node_some h
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨_, _, h, -, -⟩ := Shp.evalL_cons_some h
  rw [openShp] at h
  obtain ⟨_, h, -⟩ := Shp.eval_node_some h
  obtain ⟨v, _, h, -, -⟩ := Shp.evalL_cons_some h
  exact ⟨v, h⟩

/-! ## The specializations, statically -/

/-- The words of the shape record's buffer. -/
abbrev shapeLen : ℕ := leanPcsHead + leanPcsLs * leanPcsMaxLevels

/-- Every specialization's body is a leaf that loads through `shape`, inside the record. -/
private theorem shape_dload : (shapeFns.all fun g ↦ Tables.dloadCheck g [shapeLen]) = true := by
  decide +kernel

/-- **`lean_pcs_shape` places nothing.** -/
theorem shape_pure : coreProgram.PureIn shapeFns := Tables.pureIn_of_pureInB (by decide +kernel)

/-- **`lean_pcs_shape` pops nothing**, at every specialization. -/
theorem shape_noWit : ∀ g ∈ shapeFns, NoWitG g := by
  have h : (shapeFns.all fun g ↦ noWitCallee (idx% «lean_pcs_open») g) = true := by decide +kernel
  exact fun g hg ↦ noWitG_of_callee (List.all_eq_true.mp h g hg)

/-- **`lean_pcs_shape` is exact on every valid tree.** -/
theorem shape_exactOk : ∀ g ∈ shapeFns, ExactOk g := by
  have h : (shapeFns.all fun g ↦ exactCallee (idx% «lean_pcs_open») g) = true := by decide +kernel
  exact fun g hg ↦ .free (exactFreeG_of_callee (List.all_eq_true.mp h g hg))

theorem shapeFns_getD_mem {i : ℕ} (hi : i < shapeFns.length) : shapeFns.getD i 0 ∈ shapeFns := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-! ## Completeness -/

variable {fs : FnId → ℕ}

/-- **`lean_pcs_shape` is complete, placed**: specialization `i`, on words of its caller that hold the
shape record of `2^(LEAN_PCS_MIN_VARIABLES + i)` words at `shapeE` and cover the record's buffer,
returns `0`, within a bound `B` of its trees' words, by a tree that pops nothing and is exact at
every node. -/
theorem lean_pcs_shape_completeAt (κ : ℕ) {i : ℕ} (hi : i < shapeFns.length) (shapeE : ℕ)
    (Lin : Layout)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin →
      ShapeAt rd (VerifySub.ptr shapeE) (leanPcsMinVars + i))
    (hreg : ∀ k < shapeLen, RegionL Lin (shapeE + k)) {B : ℕ}
    (hT : TotalLe coreProgram fs (shapeFns.getD i 0) (fun _ ↦ B)) :
    CompleteAtDTBR fs cert κ (shapeFns.getD i 0) Lin [VerifySub.ptr shapeE] (Returns [0])
      (fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) B :=
  CompleteAtDTBR.static (shape_noWit _ (shapeFns_getD_mem hi))
    (shape_exactOk _ (shapeFns_getD_mem hi))
    (completeAtDTB_of_relIn shape_pure (shapeFns_getD_mem hi)
      (fun rd t rets' hn hv hb ↦ hT rd t _ rets' hn hv hb) fun rd hl hm ↦
      Tables.relIn_of_dload (List.all_eq_true.mp shape_dload _ (shapeFns_getD_mem hi))
        (fun p hp _ ↦ by
          obtain rfl : p = 0 := Nat.lt_one_iff.mp hp
          exact Tables.ptrIn_ofK hreg)
        (lean_pcs_shape_complete hi (hmem rd hl hm))).toR

/-- **`lean_pcs_shape`, placed**: the arm of `lean_pcs_open`'s dispatch at a size `16 ≤ n ≤ 32`, on words
that hold the shape record of `2^n` words at `shapeE` and cover the record's buffer. -/
theorem lean_pcs_shape_placed {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (shapeE : ℕ) (Lin : Layout)
    (hmem : ∀ rd, LowDef 16 rd → MemL rd Lin → ShapeAt rd (VerifySub.ptr shapeE) n)
    (hreg : ∀ k < shapeLen, RegionL Lin (shapeE + k)) :
    PlacedAt cert (leanPcsShapeArms.getD (n - leanPcsMinVars) 0) Lin [VerifySub.ptr shapeE] (Returns [0])
      (armShp leanPcsShapeArms (n - leanPcsMinVars) []) [] := by
  obtain ⟨v, hv⟩ := shapeArm_words h16 h32
  have hi : n - leanPcsMinVars < shapeFns.length := by
    show n - 16 < 17
    omega
  rw [armShp] at hv ⊢
  refine placedAt_of_leaf hv le_rfl (fun _ h ↦ absurd h List.not_mem_nil) ?_
  rw [leanPcsShapeArms_eq] at hv ⊢
  refine lean_pcs_shape_completeAt 16 hi shapeE Lin (fun rd hl hm ↦ ?_) hreg
    fun rd t args rets hn hvd hb ↦ Shp.leaf_total_le LeanVM.Guest.Deployed.fs_tailKey_le w_checked
      w_handOk hv hn hvd hb fun _ h ↦ absurd h List.not_mem_nil
  rw [Nat.add_sub_cancel' h16]
  exact hmem rd hl hm

end
end LeanVM.Guest.B1.LeanPcs
