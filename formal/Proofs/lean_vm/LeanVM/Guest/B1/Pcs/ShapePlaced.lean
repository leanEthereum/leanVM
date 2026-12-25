/-
  LeanVM.Guest.B1.Pcs.ShapePlaced

  `pcs_shape`, placed: on a memory that holds the shape record of a size, by a tree that pops
  nothing and is exact, within its leaf's words.
-/

module

public import LeanVM.Guest.B1.Pcs.ShapeFn
public import LeanVM.Guest.B1.Pcs.RoundsPlaced
public import LeanVM.Guest.Budget.PcsCount
import LeanVM.Guest.B1.Tables.Kids.Direct
import LeanVM.Guest.B1.Fwd.PureIn
import LeanVM.Guest.B1.Common.NoWitMute
import LeanVM.Guest.Exact.Ok

/-!
# `pcs_shape`, placed

`pcs_shape__L{i}(shape)` stores a constant a cell of the caller's shape record, so it is a pure
leaf that loads the caller's words: complete on every memory that holds the record
(`pcs_shape_complete`), by a tree that pops nothing and is exact at every node.

* `Shp.evalL_cons_some`, `Shp.eval_node_some`: a node's bound has its callees' bounds, for a
  callee's bound read off its caller's;
* `shapeArm_words`: the arm's leaf has a bound, read off an opening's (`openingShp_words`);
* `shape_dload`, `shape_pure`, `shape_noWit`, `shape_exactOk`: the seventeen specializations load
  through `shape` within the record, place nothing, pop nothing and have no inexact hint, a kernel
  check each;
* `pcs_shape_completeAt`: completeness at any frame sizes, within a bound of its trees' words;
* **`pcs_shape_placed`**: `PlacedAt` at the arm `n - PCS_MIN_VARIABLES` of `pcs_open`'s dispatch,
  the shape `openShp n` lists for it.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

public section

/-- **A list of shapes with a bound**: its head's and its tail's, summed. -/
theorem Shp.evalL_cons_some {α : Bool} {cert : FnId → Cert} {ω : FnId → ℕ} {s : Shp}
    {ss : List Shp} {v : ℕ} (h : Shp.evalL α cert ω (s :: ss) = some v) :
    ∃ a b, s.eval α cert ω = some a ∧ Shp.evalL α cert ω ss = some b ∧ v = a + b := by
  rw [Shp.evalL] at h
  rcases ha : s.eval α cert ω with _ | a
  · rw [ha] at h
    cases h
  · rcases hb : Shp.evalL α cert ω ss with _ | b
    · rw [ha, hb] at h
      cases h
    · rw [ha, hb] at h
      exact ⟨a, b, rfl, rfl, (Option.some.inj h).symm⟩

/-- **A node with a bound**: its callees have one, and the node's is its frame, its `HeapBuf`s when
words are counted, and theirs. -/
theorem Shp.eval_node_some {α : Bool} {cert : FnId → Cert} {ω : FnId → ℕ} {f : FnId} {heap : ℕ}
    {kids : List Shp} {v : ℕ} (h : (Shp.node f heap kids).eval α cert ω = some v) :
    ∃ n, Shp.evalL α cert ω kids = some n ∧ v = ω f + (bif α then heap else 0) + n := by
  rw [Shp.eval] at h
  obtain ⟨n, hn, hv⟩ := Option.map_eq_some_iff.mp h
  exact ⟨n, hn, hv.symm⟩

end

end LeanVM.Guest.Budget

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

public section

variable {cert : FnId → V → ℕ}

/-! ## The leaf's words -/

/-- The arms of `pcs_open`'s first dispatch, as the count's data lists them, are `shapeFns`. -/
theorem pcsShapeArms_eq : pcsShapeArms = shapeFns := by decide

/-- **The arm's leaf has a bound**, at every size: an opening's shape has one. -/
theorem shapeArm_words {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    ∃ v, (armShp pcsShapeArms (n - pcsMinVars) []).eval true wcertOf LeanVM.Guest.Deployed.fs =
      some v := by
  have h := openingShp_words h16 h32
  rw [openingShp] at h
  obtain ⟨_, h, -⟩ := Shp.eval_node_some h
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨_, _, h, -, -⟩ := Shp.evalL_cons_some h
  rw [openShp] at h
  obtain ⟨_, h, -⟩ := Shp.eval_node_some h
  obtain ⟨v, _, h, -, -⟩ := Shp.evalL_cons_some h
  exact ⟨v, h⟩

/-! ## The specializations, statically -/

/-- The words of the shape record's buffer. -/
abbrev shapeLen : ℕ := pcsHead + pcsLs * pcsMaxLevels

/-- Every specialization's body is a leaf that loads through `shape`, inside the record. -/
private theorem shape_dload : (shapeFns.all fun g ↦ Tables.dloadCheck g [shapeLen]) = true := by
  decide +kernel

/-- **`pcs_shape` places nothing.** -/
theorem shape_pure : coreProgram.PureIn shapeFns := Tables.pureIn_of_pureInB (by decide +kernel)

/-- **`pcs_shape` pops nothing**, at every specialization. -/
theorem shape_noWit : ∀ g ∈ shapeFns, NoWitG g := by
  have h : (shapeFns.all fun g ↦ noWitCallee (idx% «pcs_open») g) = true := by decide +kernel
  exact fun g hg ↦ noWitG_of_callee (List.all_eq_true.mp h g hg)

/-- **`pcs_shape` is exact on every valid tree.** -/
theorem shape_exactOk : ∀ g ∈ shapeFns, ExactOk g := by
  have h : (shapeFns.all fun g ↦ exactCallee (idx% «pcs_open») g) = true := by decide +kernel
  exact fun g hg ↦ .free (exactFreeG_of_callee (List.all_eq_true.mp h g hg))

theorem shapeFns_getD_mem {i : ℕ} (hi : i < shapeFns.length) : shapeFns.getD i 0 ∈ shapeFns := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-! ## Completeness -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`pcs_shape` is complete, placed**: specialization `i`, on words of its caller that hold the
shape record of `2^(PCS_MIN_VARIABLES + i)` words at `shapeE` and cover the record's buffer,
returns `0`, within a bound `B` of its trees' words, by a tree that pops nothing and is exact at
every node. -/
theorem pcs_shape_completeAt (κ : ℕ) {i : ℕ} (hi : i < shapeFns.length) (shapeE : ℕ)
    (Lin : Layout)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin →
      ShapeAt rd (VerifySub.ptr shapeE) (pcsMinVars + i))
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
        (pcs_shape_complete hi (hmem rd hl hm))).toR

/-- **`pcs_shape`, placed**: the arm of `pcs_open`'s dispatch at a size `16 ≤ n ≤ 32`, on words
that hold the shape record of `2^n` words at `shapeE` and cover the record's buffer. -/
theorem pcs_shape_placed {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (shapeE : ℕ) (Lin : Layout)
    (hmem : ∀ rd, LowDef 16 rd → MemL rd Lin → ShapeAt rd (VerifySub.ptr shapeE) n)
    (hreg : ∀ k < shapeLen, RegionL Lin (shapeE + k)) :
    PlacedAt cert (pcsShapeArms.getD (n - pcsMinVars) 0) Lin [VerifySub.ptr shapeE] (Returns [0])
      (armShp pcsShapeArms (n - pcsMinVars) []) [] := by
  obtain ⟨v, hv⟩ := shapeArm_words h16 h32
  have hi : n - pcsMinVars < shapeFns.length := by
    show n - 16 < 17
    omega
  rw [armShp] at hv ⊢
  refine placedAt_of_leaf hv le_rfl (fun _ h ↦ absurd h List.not_mem_nil) ?_
  rw [pcsShapeArms_eq] at hv ⊢
  refine pcs_shape_completeAt 16 hi shapeE Lin (fun rd hl hm ↦ ?_) hreg
    fun rd t args rets hn hvd hb ↦ Shp.leaf_total_le LeanVM.Guest.Deployed.fs_tailKey_le w_checked
      w_handOk hv hn hvd hb fun _ h ↦ absurd h List.not_mem_nil
  rw [Nat.add_sub_cancel' h16]
  exact hmem rd hl hm

end
end LeanVM.Guest.B1.Pcs
