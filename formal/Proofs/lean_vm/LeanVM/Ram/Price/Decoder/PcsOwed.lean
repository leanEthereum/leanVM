module

public import LeanVM.Ram.Price.Decoder.LinkRead
public import LeanVM.Ram.Price.Decoder.PcsFit
public import LeanVM.Ram.Decoder.CompiledPcs
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# What the price of a raw leanPCS statement's readers takes from its two lower layers

`LinkPcsOpen.lean` assembles the price of the readers of a raw leanPCS statement
(`Guest/DecodeR/Pcs.lean`) from two lower layers, each stated here as one proposition over named
constants:

* `PathOwed`: a frame's words at a site within `siteWordM` a word above the memory's, a level's
  walked paths within `walkedM` a path, as many as asked, each `WalkedFit`;
* `FullOwed`: the cap's siblings within `capTopM` a path and `capNodeM` a level, the openings
  rebuilt within `fullStepM` a path and `fullAccM` a pair of paths, one opening a sampled query
  within `markM`, and the sizes of what they return.

`LinkPcsPath.lean` proves the first (`pathOwed`), `LinkPcsFull.lean` the second (`fullOwed`).
Three prices both read are bounded here: a node off its cells, an exponent off the lane table, a level's kind.
-/

namespace LeanVM.Ram.Price.Dec.Pcs

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanPcs (Walked Opening Digest320)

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

/-! ## The path readers -/

/-- **What the path readers' prices give**: a site's words, a level's walked paths, their count
and their sizes. -/
structure PathOwed : Prop where
  /-- The `n` words of a frame at a site's cells from `k`. -/
  siteWords : ∀ {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ}
    {cW cL : ℕ}, ReadOK d L dl₀ pdl₀ cW cL → ∀ (fo : Option K) {a : Array ℕ}, Small a →
    ∀ {k n : ℕ}, k + n < 2 ^ 63 →
      siteWordsC.price d L fo a k n ≤ n * (cW + siteWordM) + 1500
  /-- The walked paths `j, j + 1, …` of a level of `w ≤ 4` windows, `n` of them. -/
  walkeds : ∀ {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ}
    {cW cL : ℕ}, ReadOK d L dl₀ pdl₀ cW cL → ∀ {T : CellTabs}, TabsSmall T →
    ∀ (i : ℕ), i < 2 ^ 64 → ∀ {w : ℕ}, 1 ≤ w → w ≤ 4 →
    ∀ (links eqw tabs leaves reached : E) {la : List E}, la.length = 8 →
    ∀ (n j : ℕ), j + n ≤ 512 →
      Auto.LeanVM.Guest.DecodeR.walkedsR.c0.price T d L i w links eqw tabs leaves reached la n j ≤
        n * walkedM cW + walkTopM
  /-- As many walked paths as asked. -/
  length : ∀ {κ : ℕ} (T : CellTabs) (d : Dict) (L : MemoryImage κ) (i w : ℕ)
    (links eqw tabs leaves reached : E) (la : List E) (n j : ℕ),
      (walkedsR T d L i w links eqw tabs leaves reached la n j).length = n
  /-- Each walked path of a level of `w ≤ 4` windows fits. -/
  fit : ∀ {κ : ℕ} (T : CellTabs) (d : Dict) (L : MemoryImage κ) (i : ℕ) {w : ℕ}, w ≤ 4 →
    ∀ (links eqw tabs leaves reached : E) (la : List E) (n j : ℕ),
      ∀ x ∈ walkedsR T d L i w links eqw tabs leaves reached la n j, WalkedFit x

/-! ## The rebuilt openings -/

/-- An opening as the walk of the proof reads it: a row of at most `96` words at a position
below `2^64`. -/
def OpeningFit (o : Opening) : Prop := o.leaf.length ≤ 96 ∧ o.leafIndex < 2 ^ 64

/-- **What the rebuilt openings' prices give**: the cap's siblings, the openings rebuilt from the
walked paths, one a sampled query, and their sizes. -/
structure FullOwed : Prop where
  /-- Each walked path with the cap's siblings of its position, the cap `cd` levels deep over
  leaves at level `pd`. -/
  withCap : ∀ {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ}
    {cW cL : ℕ}, ReadOK d L dl₀ pdl₀ cW cL → ∀ (cap : E) {pd cd : ℕ}, pd + cd ≤ 27 →
    ∀ {ws : List Walked}, (∀ w ∈ ws, WalkedFit w) → ws.length ≤ 512 →
      Auto.LeanVM.Guest.DecodeR.withCapR.c0.price d L cap pd cd ws ≤
        ws.length * (cd * capNodeM cW + capTopM) + 500
  /-- One pair a walked path. -/
  capLength : ∀ {κ : ℕ} (d : Dict) (L : MemoryImage κ) (cap : E) (pd cd : ℕ) (ws : List Walked),
    (withCapR d L cap pd cd ws).length = ws.length
  /-- Each pair holds a walked path of the list and at most `cd` siblings. -/
  capFit : ∀ {κ : ℕ} (d : Dict) (L : MemoryImage κ) (cap : E) (pd cd : ℕ) {ws : List Walked},
    (∀ w ∈ ws, WalkedFit w) →
      ∀ p ∈ withCapR d L cap pd cd ws, WalkedFit p.1 ∧ p.2.length ≤ cd
  /-- The openings rebuilt from the pairs `ps` of the walked paths `ws`, from none. -/
  fullFrom : ∀ {depth : ℕ}, depth ≤ 24 → ∀ {ws : List Walked}, (∀ w ∈ ws, WalkedFit w) →
    ws.length ≤ 512 → ∀ {ps : List (Walked × List Digest320)},
    (∀ p ∈ ps, WalkedFit p.1 ∧ p.2.length ≤ 27) → ps.length ≤ 512 →
      Auto.LeanVM.Guest.DecodeR.fullFromP.c0.price depth ws ps [] ≤
        ps.length * (fullStepM + fullAccM * ps.length) + 500
  /-- One opening a pair. -/
  fullLength : ∀ (depth : ℕ) (ws : List Walked) (ps : List (Walked × List Digest320)),
    (fullFromP depth ws ps []).length = ps.length
  /-- Each rebuilt opening fits. -/
  fullFit : ∀ {depth : ℕ}, depth ≤ 24 → ∀ {ws : List Walked}, (∀ w ∈ ws, WalkedFit w) →
    ∀ {ps : List (Walked × List Digest320)}, (∀ p ∈ ps, WalkedFit p.1 ∧ p.2.length ≤ 27) →
      ∀ o ∈ fullFromP depth ws ps [], OpeningFit o
  /-- One opening a sampled query, the first `n ≤ 512` queries. -/
  marks : ∀ {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ}
    {cW cL : ℕ}, ReadOK d L dl₀ pdl₀ cW cL → ∀ {full : Array Opening}, full.size ≤ 512 →
    ∀ (queries : E) {n : ℕ}, n ≤ 512 →
      Auto.LeanVM.Guest.DecodeR.queryMarksR.c0.price d L full queries n 0 ≤ n * markM cW + 500
  /-- One opening a query. -/
  marksLength : ∀ {κ : ℕ} (d : Dict) (L : MemoryImage κ) (full : Array Opening) (queries : E)
    (n q : ℕ), (queryMarksR d L full queries n q).length = n
  /-- Each query's opening fits, where the rebuilt ones do. -/
  marksFit : ∀ {κ : ℕ} (d : Dict) (L : MemoryImage κ) {full : Array Opening},
    (∀ o ∈ full.toList, OpeningFit o) → ∀ (queries : E) (n q : ℕ),
      ∀ o ∈ queryMarksR d L full queries n q, OpeningFit o

/-! ## Prices both layers read -/

section Shared

open LeanVM.Ram.Price.Ext
open LeanVM.CostMachine (Op limbs)

/-- A node off its three cells: five lanes, the vector. -/
theorem nodeOfCells_le (c0 c1 c2 : E) :
    Auto.LeanVM.Guest.B1.Pcs.nodeOfCells.c0.price c0 c1 c2 ≤ 460 := by
  rw [Auto.LeanVM.Guest.B1.Pcs.nodeOfCells.c0.price_eq]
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

end LeanVM.Ram.Price.Dec.Pcs
