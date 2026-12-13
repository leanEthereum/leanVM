/-
  Guest.Functions.KeccakGkr.LayerCLift

  `keccak_layer`'s layout: the claim's record, the layer's buffers and the caller's words.
-/

module

public import Guest.Functions.KeccakGkr.LayerCHon
public import Guest.Functions.KeccakGkr.LayerCF
public import Guest.Functions.KeccakGkr.WinTab
public import Guest.Functions.KeccakGkr.Algebra
public import Guest.Memory.Uniform
import Mathlib.Data.List.GetD

/-!
# `keccak_layer`, placed

* `ClaimLay`: where the caller keeps a claim's record and its buffers (`ClaimLay.L`), and what
  they hold (`ClaimLay.Ok`).
* `layerBufs D first cur b`: the layer's buffers from `b`: the pack challenges, the round records,
  the local point, the next claim's lanes and flips.
* `layRunAt cert first fp`: the cell of the layer's frame where `β`'s run starts, whose address
  the layer returns; `LayerData.betaSt`: the state there; `sRunAt`: where `s`'s run starts.
* `layerLin`: the caller's words: the sponge's run at `spE`, the next claim's record at `out`
  pointing into `layerBufs`, the stream at `cur`, the claim's layout and the grind's window tables
  (`winTabWords`, at `tbE`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Memory
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters
open LeanVM.Guest.Functions.Main (MemL RegionL)
open Common

@[expose] public section

/-! ## The claim's record -/

/-- Where the caller keeps a claim's record and its buffers. -/
structure ClaimLay where
  bclaim : ℕ
  cw : List E
  bpp : ℕ
  blp : ℕ
  lanes : List E
  blc : ℕ
  locC : List E
  bfl : ℕ

namespace ClaimLay

/-- The record, the point, the lanes and, for a later claim, the local point and the flips. -/
def L (CL : ClaimLay) (first : ℕ) (c : KeccakClaim) : Main.Layout :=
  [(CL.bclaim, CL.cw), (CL.bpp, c.point), (CL.blp, CL.lanes)] ++
    if first = 1 then [] else [(CL.blc, CL.locC), (CL.bfl, flipsOf c.weights)]

/-- What the record holds (`KC_*`). -/
def Ok (CL : ClaimLay) (first : ℕ) (c : KeccakClaim) (y : ℕ) : Prop :=
  CL.cw.length = 22 ∧ c.mu.length = 16 ∧ c.point.length = y ∧ CL.cw.getD 0 0 = c.value ∧
    CL.cw.getD 1 0 = sumE c.mu ∧ CL.cw.getD 2 0 = ptr CL.bpp ∧ CL.cw.getD 3 0 = ptr CL.blp ∧
    (∀ i < 16, CL.cw.getD (6 + i) 0 = c.mu.getD i 0) ∧
    if first = 1 then CL.lanes.length = keccakOutputWords ∧ c.weights = firstWeights CL.lanes
    else CL.lanes.length = 25 ∧ CL.cw.getD 4 0 = ptr CL.blc ∧ CL.cw.getD 5 0 = ptr CL.bfl ∧
      CL.locC.length = 11 ∧ c.weights = laterWeights CL.lanes (eqKernel (CL.locC.take 6))

theorem getD_load {rd : Reader} {p : E} {ws : List E} (h : ReadsAt rd p ws) {k : ℕ}
    (hk : k < ws.length) : LoadHolds rd p k (ws.getD k 0) := by
  rw [List.getD_eq_getElem _ _ hk]; exact h k hk

/-- **A memory holding the claim's layout holds its record.** -/
theorem claimRec {CL : ClaimLay} {first : ℕ} {c : KeccakClaim} {y : ℕ} (h : CL.Ok first c y)
    {rd : Reader} (hm : MemL rd (CL.L first c)) :
    ClaimRec rd (first = 1) (ptr CL.bclaim) c y := by
  obtain ⟨hl, hmu, hpt, h0, h1, h2, h3, h6, hw⟩ := h
  have hcw := memL_entry hm (b := CL.bclaim) (ws := CL.cw) (by simp [L])
  have hpp := memL_entry hm (b := CL.bpp) (ws := c.point) (by simp [L])
  have hlp := memL_entry hm (b := CL.blp) (ws := CL.lanes) (by simp [L])
  refine ⟨hmu, hpt, by rw [← h0]; exact getD_load hcw (by omega),
    by rw [← h1]; exact getD_load hcw (by omega),
    fun i hi ↦ by
      have hi' : i < 16 := hi
      rw [← h6 i hi']; exact getD_load hcw (by omega),
    ⟨ptr CL.bpp, by rw [← h2]; exact getD_load hcw (by omega), hpp⟩,
    ptr CL.blp, CL.lanes, by rw [← h3]; exact getD_load hcw (by omega), hlp, ?_⟩
  by_cases hf : first = 1
  · simp only [hf, decide_true, ↓reduceIte] at hw ⊢
    exact hw
  · simp only [hf, decide_false, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    obtain ⟨hll, h4, h5, hlc, hwt⟩ := hw
    have hlcR := memL_entry hm (b := CL.blc) (ws := CL.locC) (by simp [L, hf])
    have hslR := memL_entry hm (b := CL.bfl) (ws := flipsOf c.weights) (by simp [L, hf])
    exact ⟨hll, ptr CL.blc, ptr CL.bfl, CL.locC, by rw [← h4]; exact getD_load hcw (by omega), hlc,
      hlcR, by rw [← h5]; exact getD_load hcw (by omega), hslR, hwt⟩

end ClaimLay

/-! ## The layer's layout -/

/-- The state after `β`, at the run the layer returns. -/
def LayerData.betaSt (D : LayerData) (first : ℕ) : KeccakState := (D.beta first).2.state

/-- The cell of the frame at `fp` where `β`'s run starts. -/
def layRunAt (cert : FnId → V → ℕ) (first fp : ℕ) : ℕ := fp + cert (layerName first) (.n (tW first + 9))

/-- The cell of the frame at `fp` where `s`'s run starts. -/
def sRunAt (cert : FnId → V → ℕ) (first fp : ℕ) : ℕ :=
  fp + cert (layerName first) (.n (layOff first + 533))

/-- The sizes of the layer's buffers. -/
def layerSizes (D : LayerData) : List ℕ := [D.y, 33, 11, 25, 7]

/-- The words of the layer's buffers. -/
def layerOwn (D : LayerData) (first : ℕ) (cur : E) (rp : ℕ → E) : List (List E) :=
  [D.chs first, D.recWords first cur rp, D.locPt first, lanesOut (D.locPt first) (D.beta first).1,
    flipsOf (laterWeights (lanesOut (D.locPt first) (D.beta first).1)
      (eqKernel ((D.locPt first).take 6)))]

/-- **The layer's buffers from `b`**, record `j`'s pointer `rp j` (the address of the run of its
state). -/
def layerBufs (D : LayerData) (first : ℕ) (cur : E) (rp : ℕ → E) (b : ℕ) : Main.Layout :=
  bufL b (layerSizes D) (layerOwn D first cur rp)

theorem layerBufs_eq (D : LayerData) (first : ℕ) (cur : E) (rp : ℕ → E) (b : ℕ) :
    layerBufs D first cur rp b = [(b, D.chs first), (b + D.y, D.recWords first cur rp),
      (b + D.y + 33, D.locPt first), (b + D.y + 44, lanesOut (D.locPt first) (D.beta first).1),
      (b + D.y + 69, flipsOf (laterWeights (lanesOut (D.locPt first) (D.beta first).1)
        (eqKernel ((D.locPt first).take 6))))] := by
  simp [layerBufs, bufL, layerSizes, layerOwn, bases]

theorem recWords_length (D : LayerData) (first : ℕ) (cur : E) (rp : ℕ → E) :
    (D.recWords first cur rp).length = 33 := by simp [LayerData.recWords]

/-- **The caller's words**: the sponge's run at `spE`, the next claim's record at `out` (its
pointers into `layerBufs` from `b`), the stream at `cur`, the claim's layout, the window tables at
`tbE`. -/
noncomputable def layerLin (D : LayerData) (first : ℕ) (CL : ClaimLay) (spE bcur bout tbE b : ℕ) :
    Main.Layout :=
  [(spE, cellsList D.S),
    (bout, D.outW first (ptr b) (ptr (b + D.y + 44)) (ptr (b + D.y + 33)) (ptr (b + D.y + 69))),
    (bcur, D.xs)] ++ CL.L first D.c ++ [(tbE, winTabWords)]

end
end LeanVM.Guest.Functions.VerifySub
