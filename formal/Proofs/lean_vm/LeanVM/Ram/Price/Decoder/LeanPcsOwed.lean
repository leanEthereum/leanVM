module

public import LeanVM.Ram.Price.Decoder.LinkRead
public import LeanVM.Ram.Price.Decoder.LeanPcsFit
public import LeanVM.Ram.Decoder.CompiledLeanPcs
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# What the two lower layers of a raw leanPCS statement's price share

`LinkLeanPcsOpen.lean` assembles the price of the readers of a raw leanPCS statement
(`Guest/DecodeR/LeanPcs.lean`) from two lower layers, `LinkLeanPcsPath.lean` (a frame's words at a site, a
level's walked paths) and `LinkLeanPcsFull.lean` (the cap's siblings, the openings rebuilt, one a
sampled query). Here are the constants their bounds are stated in, `OpeningFit`, and three prices
both read: a node off its cells, an exponent off the lane table, a level's kind.
-/

namespace LeanVM.Ram.Price.Dec.LeanPcs

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open _root_.LeanPcs (Opening)

@[expose] public section

/-! ## The constants -/

/-- A frame's word at a site, above the memory word. -/
def siteWordM : ℕ := 2800

/-- A walked path: at most `244` frame words and its frames' lookups. -/
def walkedM (cW : ℕ) : ℕ := 244 * (cW + siteWordM) + 352700

/-- A level's walked paths, apart from the paths: the powers of `g` its recursion starts from. -/
def walkTopM : ℕ := 136000

/-- A sibling inside the cap: a node of three memory words. -/
def capNodeM (cW : ℕ) : ℕ := 3 * cW + 6000

/-- A path's siblings inside the cap, apart from its levels: the power of `g` of the position
above the cap. -/
def capTopM : ℕ := 45000

/-- An opening rebuilt from its walked path, apart from the openings before it. -/
def fullStepM : ℕ := 150000

/-- An opening rebuilt, for each opening before it. -/
def fullAccM : ℕ := 400

/-- A sampled query's opening by its mark: a memory word and a lookup. -/
def markM (cW : ℕ) : ℕ := cW + 2000

/-! ## The rebuilt openings -/

/-- An opening as the walk of the proof reads it: a row of at most `96` words at a position
below `2^64`. -/
def OpeningFit (o : Opening) : Prop := o.leaf.length ≤ 96 ∧ o.leafIndex < 2 ^ 64

/-! ## Prices both layers read -/

section Shared

open LeanVM.Ram.Price.Ext
open LeanVM.CostMachine (Op limbs)

/-- A node off its three cells: five lanes, the vector. -/
theorem nodeOfCells_le (c0 c1 c2 : E) :
    Auto.LeanVM.Guest.B1.LeanPcs.nodeOfCells.c0.price c0 c1 c2 ≤ 460 := by
  rw [Auto.LeanVM.Guest.B1.LeanPcs.nodeOfCells.c0.price_eq]
  link_norm
  omega

/-- **An exponent below `512` off the lane table**: one lookup. -/
theorem idxLogR_price_le {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ}
    {cW cL : ℕ} (h : ReadOK d L dl₀ pdl₀ cW cL) (x : E) :
    Auto.LeanVM.Guest.DecodeR.idxLogR.c0.price d x ≤ 400 := by
  have h1 := tagKey_c0_le (t := tagLanes) (by decide) (x.limb 0)
  have h2 := (dict_lane_le (t := tagLanes) (by decide) (laneCode_lt64 (x.limb 0))).1
  have hv := h.lanes (x.limb 0)
  rw [Auto.LeanVM.Guest.DecodeR.idxLogR.c0.price_eq]
  generalize d.get (tagKey tagLanes (Guest.Located.laneCode (x.limb 0))) = v at *
  generalize LeanVM.Ram.tagKey.c0.price tagLanes (Guest.Located.laneCode (x.limb 0)) = u at *
  cases v with
  | zero => simp only [Nat.rec_zero]; bound_ops; dl_omega
  | succ k => simp only [ite_self]; bound_ops; dl_omega

/-- A level's kind. -/
theorem lvKind_price_le {i : ℕ} (hi : i < 2 ^ 64) :
    Auto.LeanVM.Guest.DecodeR.lvKind.c0.price i ≤ 100 := by
  rw [Auto.LeanVM.Guest.DecodeR.lvKind.c0.price_eq]
  simp only [ite_self]
  bound_ops
  link_norm
  link_omega

end Shared

end

end LeanVM.Ram.Price.Dec.LeanPcs
