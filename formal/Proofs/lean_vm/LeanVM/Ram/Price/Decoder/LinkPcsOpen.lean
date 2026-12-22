module

public import LeanVM.Ram.Price.Decoder.LinkRead
public import LeanVM.Ram.Price.Decoder.PcsOwed
public import LeanVM.Ram.Price.Decoder.PcsWalk
public import LeanVM.Guest.B1.Pcs.Shape
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Decoder.LinkWalkOpen
import LeanVM.Ram.Price.Extractor.LinkKeys
import LeanVM.Guest.DecodeR.BytesLength
import LeanVM.Protocol.Pcs.Claim
import LeanVM.Protocol.Pcs.OpenPruned
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# The decoder's readers within their bounds: a raw leanPCS statement

The readers of a raw leanPCS statement's claims and openings (`Guest/DecodeR/Pcs.lean`) compiled,
under `ReadOK`, on the two lower layers `Pcs.PathOwed` and `Pcs.FullOwed`
(`PcsOwed.lean`), which this module assumes:

* `LevelFit n i`: what the prices take of a level's shape, from the ladder's tables
  (`levelFit`);
* the shape's small functions (`levelCapDepth_price_le`, `levelWindows_price_le`,
  `treeShapeArgs_price_le`, the pointers into the records), a power of `g` by squaring a
  hypothesis (`PowSqLe`);
* **`pcsWalkR_le`**: a level's walked paths, `walkedM` a query;
* **`pcsOpeningR_le`**, **`pcsWitR_le`**: a claim with its opening within `openingM`, and a
  statement's claims, `openingM` each;
* **`rawPcsR_le`**, **`rawPcsListR_le`**: a raw statement off `main`'s frame and the raw
  statements' loop, the slot's search, the statement's cells, the window table and the chain
  cells' logarithms each within a bound given as a hypothesis; `rawPcsListR_count_le`: the raw
  statements are at most their claims;
* **`pcsPhaseR_le`**: a level's phase of openings: its walked paths, the cap's siblings, the
  openings rebuilt, one a sampled query; `pcsPhaseR_fit`: as many openings as queries, each a row
  of at most `96` words at a position below `2^64`.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanVM.Guest.B1.Pcs (levelWindows levelCapDepth qw pcsCapMin)
open LeanPcs (levelQueries levelDepth levelCount levelVars levelRate)
open LeanVM.CostMachine (Op limbs)

@[expose] public section

/-! ## A level's shape -/

/-- **What the prices take of level `i` of `2^n` words**: at most `292` queries, one to four
windows, a tree of at most `27` levels, the cap above the windows and one of `PCS_CAPS` depths
from `PCS_CAP_MIN`. -/
structure LevelFit (n i : ℕ) : Prop where
  queries : levelQueries n i ≤ 292
  windows1 : 1 ≤ levelWindows n i
  windows4 : levelWindows n i ≤ 4
  depth : levelDepth n i ≤ 27
  cap : levelCapDepth n i + qw * levelWindows n i = levelDepth n i
  capDepth : levelCapDepth n i < pcsCapMin + Guest.B1.Pcs.pcsCaps

/-- **Every level of an opening of `2^n` words fits**, for `16 ≤ n ≤ 32`. -/
theorem levelFit {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    LevelFit n i := by
  obtain ⟨-, hq, -, -, hd⟩ := LeanPcs.level_bounds h16 h32 hi
  have ht := Guest.B1.Pcs.levelTables h16 h32 hi
  unfold Guest.B1.Pcs.LevelTables at ht
  obtain ⟨-, -, -, -, -, -, -, -, -, hcd, -, hw1, hw4, hcap, -⟩ := ht
  have h4 : Guest.B1.Pcs.pcsWindows = 4 := rfl
  exact ⟨hq, hw1, by omega, hd, hcap, hcd⟩

/-! ## The shape's small functions -/

/-- **A power in `E` by squaring**, `n < 2^k`, within `4900` a bit: the bound `LinkSigsKids.lean`
proves (`powSqE_le`), a hypothesis here so that this module does not import that one. -/
def PowSqLe : Prop := ∀ (a : E) (k n : ℕ), n < 2 ^ k → k ≤ 64 →
  Auto.LeanVM.Ram.Lang.Rewrite.powSq.c2.price a n ≤ k * 4900 + 130

theorem lvKind_price_le {i : ℕ} (hi : i < 2 ^ 64) :
    Auto.LeanVM.Guest.DecodeR.lvKind.c0.price i ≤ 300 := by
  rw [Auto.LeanVM.Guest.DecodeR.lvKind.c0.price_eq]
  simp only [ite_self]
  bound_ops
  link_norm
  link_omega

theorem treeFn_price_le {i : ℕ} (hi : i < 2 ^ 64) :
    Auto.LeanVM.Guest.B1.Pcs.treeFn.c0.price i ≤ 300 := by
  rw [Auto.LeanVM.Guest.B1.Pcs.treeFn.c0.price_eq]
  simp only [ite_self]
  bound_ops
  link_norm
  link_omega

theorem levelFn_price_le {i : ℕ} (hi : i < 2 ^ 64) :
    Auto.LeanVM.Guest.B1.Pcs.levelFn.c0.price i ≤ 300 := by
  rw [Auto.LeanVM.Guest.B1.Pcs.levelFn.c0.price_eq]
  simp only [ite_self]
  bound_ops
  link_norm
  link_omega

theorem queriesFn_price_le {i w : ℕ} (hi : i < 2 ^ 64) (hw : w < 2 ^ 64) :
    Auto.LeanVM.Guest.B1.Pcs.queriesFn.c0.price i w ≤ 400 := by
  rw [Auto.LeanVM.Guest.B1.Pcs.queriesFn.c0.price_eq]
  simp only [ite_self]
  split_ifs <;> (bound_ops; link_norm; link_omega)

/-- A level's cap's depth, from the ladder. -/
theorem levelCapDepth_price_le {n i : ℕ} (hn : n ≤ 32) (hi : i ≤ 8)
    (hd : levelDepth n i ≤ 27) :
    Auto.LeanVM.Guest.B1.Pcs.levelCapDepth.c0.price n i ≤ 600 := by
  have e1 := Pcs.levelVars_price_le (n := n) (i := i) (by omega) (by omega)
  have e2 := Pcs.levelRate_price_le (i := i) (by omega)
  have hsum : levelDepth n i = levelVars n i + levelRate i := rfl
  have hq : qw < 2 ^ 64 := by decide
  have hc : pcsCapMin < 2 ^ 64 := by decide
  have hmod := Nat.mod_lt (levelDepth n i - pcsCapMin) (show 0 < qw by decide)
  rw [Auto.LeanVM.Guest.B1.Pcs.levelCapDepth.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- A level's windows, from the ladder. -/
theorem levelWindows_price_le {n i : ℕ} (hn : n ≤ 32) (hi : i ≤ 8) (hf : LevelFit n i) :
    Auto.LeanVM.Guest.B1.Pcs.levelWindows.c0.price n i ≤ 1400 := by
  have hd := hf.depth
  have hcap := hf.cap
  have e1 := Pcs.levelVars_price_le (n := n) (i := i) (by omega) (by omega)
  have e2 := Pcs.levelRate_price_le (i := i) (by omega)
  have e3 := levelCapDepth_price_le hn hi hd
  have hsum : levelDepth n i = levelVars n i + levelRate i := rfl
  have hq : qw < 2 ^ 64 := by decide
  rw [Auto.LeanVM.Guest.B1.Pcs.levelWindows.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- The shape arguments of a level's `pcs_tree` call: three powers of `g`. -/
theorem treeShapeArgs_price_le (hpow : PowSqLe) {n i : ℕ} (hn : n ≤ 32) (hi : i ≤ 8)
    (hf : LevelFit n i) :
    Auto.LeanVM.Guest.B1.Pcs.treeShapeArgs.c0.price n i ≤ 128000 := by
  have hd := hf.depth
  have hcap := hf.cap
  have hq := hf.queries
  have hw := hf.windows4
  have e1 := Pcs.levelQueries_price_le (n := n) (i := i) hn hi
  have e2 := levelCapDepth_price_le hn hi hd
  have e3 := levelWindows_price_le hn hi hf
  have p1 := hpow Protocol.Verifier.gen 10 (levelQueries n i) (by omega) (by omega)
  have p2 := hpow Protocol.Verifier.gen 5 (levelCapDepth n i - pcsCapMin) (by omega)
    (by omega)
  have p3 := hpow Protocol.Verifier.gen 3 (levelWindows n i - 1) (by omega) (by omega)
  have hc : pcsCapMin < 2 ^ 64 := by decide
  rw [Auto.LeanVM.Guest.B1.Pcs.treeShapeArgs.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- A level's record in the opening's chain. -/
theorem levelRecPtr_price_le (hpow : PowSqLe) (chain : E) {i : ℕ} (hi : i ≤ 8) :
    Auto.LeanVM.Guest.B1.Pcs.levelRecPtr.c0.price chain i ≤ 152000 := by
  have hlv : Guest.B1.Pcs.pcsLv ≤ 16 := by decide
  have hl : Guest.B1.Pcs.pcsLv * i < 2 ^ 10 := by
    have := Nat.mul_le_mul hlv hi
    omega
  have p1 := hpow Protocol.Verifier.gen 10 (Guest.B1.Pcs.pcsLv * i) hl (by omega)
  rw [Auto.LeanVM.Guest.B1.Pcs.levelRecPtr.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- A level's cells in the shape record. -/
theorem levelShapePtr_price_le (hpow : PowSqLe) (shape : E) {i : ℕ} (hi : i ≤ 8) :
    Auto.LeanVM.Guest.B1.Pcs.levelShapePtr.c0.price shape i ≤ 152000 := by
  have hls : Guest.B1.Pcs.pcsLs ≤ 16 := by decide
  have hh : Guest.B1.Pcs.pcsHead ≤ 16 := by decide
  have hl : Guest.B1.Pcs.pcsHead + Guest.B1.Pcs.pcsLs * i < 2 ^ 10 := by
    have := Nat.mul_le_mul hls hi
    omega
  have p1 := hpow Protocol.Verifier.gen 10 (Guest.B1.Pcs.pcsHead + Guest.B1.Pcs.pcsLs * i)
    hl (by omega)
  rw [Auto.LeanVM.Guest.B1.Pcs.levelShapePtr.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- A claim's hash in a statement's list. -/
theorem hashPtr_price_le (hpow : PowSqLe) (hl : E) {c : ℕ} (hc : c ≤ 16) :
    Auto.LeanVM.Guest.B1.Pcs.hashPtr.c0.price hl c ≤ 107000 := by
  have p1 := hpow Protocol.Verifier.gen 7 (5 * c) (by omega) (by omega)
  rw [Auto.LeanVM.Guest.B1.Pcs.hashPtr.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-! ## A level's walked paths -/

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-- As many walked paths as the level has queries. -/
theorem length_pcsWalkR (hP : Pcs.PathOwed) (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (n i : ℕ) (tw : Array E) (queries tabs : E) :
    (pcsWalkR T d L n i tw queries tabs).length = levelQueries n i := by
  unfold pcsWalkR
  exact hP.length _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Each walked path of a level fits. -/
theorem pcsWalkR_fit (hP : Pcs.PathOwed) {n i : ℕ} (hf : LevelFit n i) (T : CellTabs) (d : Dict)
    (L : MemoryImage κ) (tw : Array E) (queries tabs : E) :
    ∀ x ∈ pcsWalkR T d L n i tw queries tabs, Pcs.WalkedFit x := by
  unfold pcsWalkR
  exact hP.fit _ _ _ _ hf.windows4 _ _ _ _ _ _ _ _

/-- **A level's walked paths** off `pcs_tree`'s words: `pcs_queries`' frame, its two words, then
`walkedM` a query. -/
theorem pcsWalkR_le (hpow : PowSqLe) (hP : Pcs.PathOwed) (h : ReadOK d L dl₀ pdl₀ cW cL)
    {T : CellTabs} (hT : TabsSmall T) {n i : ℕ} (hn : n ≤ 32) (hi : i ≤ 8) (hf : LevelFit n i)
    (tw : Array E) (queries tabs : E) :
    pcsWalkRC.price T d L n i tw queries tabs ≤
      levelQueries n i * Pcs.walkedM cW + 2 * cW + 290000 := by
  have hq := hf.queries
  have hw1 := hf.windows1
  have hw4 := hf.windows4
  have hk := lvKind_lt i
  have hfo : Guest.B1.Pcs.levelFolds i ≤ 8 := by
    unfold Guest.B1.Pcs.levelFolds
    split <;> decide
  have h2 : 2 ^ Guest.B1.Pcs.levelFolds i ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hfo
  have e1 := levelWindows_price_le hn hi hf
  have e2 := Pcs.levelQueries_price_le (n := n) (i := i) hn hi
  have p1 := hpow Protocol.Verifier.gen 10 (levelQueries n i) (by omega) (by omega)
  have p2 := hpow Protocol.Verifier.gen 8 (2 ^ Guest.B1.Pcs.levelFolds i - 2) (by omega)
    (by omega)
  have e3 := queriesFn_price_le (i := i) (w := levelWindows n i) (by omega) (by omega)
  have e4 := lvKind_price_le (i := i) (by omega)
  have hs : Pcs.siteWordM = 2800 := rfl
  rw [pcsWalkRC.price_eq]
  simp only [ite_self]
  generalize hX : Auto.LeanVM.Guest.DecodeR.walkedsR.c0.price T d L i (levelWindows n i) _ _ tabs
    _ _ _ (levelQueries n i) 0 = X
  have e7 : X ≤ levelQueries n i * Pcs.walkedM cW + 500 := by
    rw [← hX]
    exact hP.walkeds h hT i hw1 hw4 _ _ _ _ _ (by rfl) _ _ (by omega)
  generalize hS : siteWordsC.price d L _ T.pcsQueriesWords _ 2 = S
  have e6 : S ≤ 2 * (cW + Pcs.siteWordM) + 1500 := by
    rw [← hS]
    exact hP.siteWords h _ hT.pcsQueriesWords (by omega)
  generalize hF5 : frRC.price d (Guest.B1.Pcs.queriesFn i (levelWindows n i)) _ _ = F5
  have e5 : F5 ≤ 20 * (7 * 7) + 4000 * 7 + 5000 := by
    rw [← hF5]
    exact fr_le h _ _ _ (by rfl) (by omega)
  bound_ops
  link_norm
  link_omega

/-! ## A level's phase -/

/-- **The bound on a level's phase, its part in the queries**: for each of the level's queries a
walked path, the cap's siblings at the cap's depth, an opening rebuilt (and `fullAccM` for each
opening before it), a mark. -/
def phaseM (cW n i : ℕ) : ℕ :=
  levelQueries n i * Pcs.walkedM cW +
    levelQueries n i * (levelCapDepth n i * Pcs.capNodeM cW + 3000) +
    levelQueries n i * (Pcs.fullStepM + Pcs.fullAccM * levelQueries n i) +
    levelQueries n i * Pcs.markM cW

/-- **A level's phase has its queries' openings, each fitting the walk of the proof.** -/
theorem pcsPhaseR_fit (hP : Pcs.PathOwed) (hF : Pcs.FullOwed) {n i : ℕ} (hf : LevelFit n i)
    (T : CellTabs) (d : Dict) (L : MemoryImage κ) (ft : Option K) (queries tabs : E) :
    (pcsPhaseR T d L n i ft queries tabs).length = levelQueries n i ∧
      ∀ o ∈ pcsPhaseR T d L n i ft queries tabs, Pcs.OpeningFit o := by
  have hqw : qw = 6 := rfl
  have hw4 := hf.windows4
  have hcap := hf.cap
  have hd := hf.depth
  unfold pcsPhaseR
  dsimp only
  generalize siteWords d L ft T.pcsTreeWords (lvKind i * 4) 4 = tw
  have hfit := pcsWalkR_fit hP hf T d L tw queries tabs
  generalize pcsWalkR T d L n i tw queries tabs = ws at *
  have hcf := hF.capFit d L (tw.getD 0 0) (qw * levelWindows n i) (levelCapDepth n i) hfit
  generalize withCapR d L (tw.getD 0 0) (qw * levelWindows n i) (levelCapDepth n i) ws = ps at *
  have hdep : qw * levelWindows n i ≤ 24 := by rw [hqw]; omega
  have hps : ∀ p ∈ ps, Pcs.WalkedFit p.1 ∧ p.2.length ≤ 27 := fun p hp ↦
    ⟨(hcf p hp).1, (hcf p hp).2.trans (by omega)⟩
  have hff := hF.fullFit hdep hfit hps
  generalize fullFromP (qw * levelWindows n i) ws ps [] = full at *
  exact ⟨hF.marksLength d L _ queries _ 0,
    hF.marksFit d L (full := full.toArray) (by simpa using hff) queries _ 0⟩

/-- **A level's phase of openings** off `pcs_tree`'s frame: its four words, its walked paths, the
cap's siblings of each, the openings rebuilt, one a sampled query. -/
theorem pcsPhaseR_le (hpow : PowSqLe) (hP : Pcs.PathOwed) (hF : Pcs.FullOwed)
    (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) {n i : ℕ} (hn : n ≤ 32)
    (hi : i ≤ 8) (hf : LevelFit n i) (ft : Option K) (queries tabs : E) :
    pcsPhaseRC.price T d L n i ft queries tabs ≤
      phaseM cW n i + 6 * cW + 360000 := by
  unfold phaseM
  have hq := hf.queries
  have hw4 := hf.windows4
  have hcap := hf.cap
  have hd := hf.depth
  have hk := lvKind_lt i
  have hqw : qw = 6 := rfl
  have e0 := lvKind_price_le (i := i) (by omega)
  have e1 := levelWindows_price_le hn hi hf
  have e2 := levelCapDepth_price_le hn hi hf.depth
  have e3 := Pcs.levelQueries_price_le (n := n) (i := i) hn hi
  have hs : Pcs.siteWordM = 2800 := rfl
  have e4 := hP.siteWords h ft hT.pcsTreeWords (k := lvKind i * 4) (n := 4) (by omega)
  rw [pcsPhaseRC.price_eq]
  generalize siteWords d L ft T.pcsTreeWords (lvKind i * 4) 4 = tw
  have e5 := pcsWalkR_le hpow hP h hT hn hi hf tw queries tabs
  have hl := length_pcsWalkR hP T d L n i tw queries tabs
  have hfit := pcsWalkR_fit hP hf T d L tw queries tabs
  generalize pcsWalkR T d L n i tw queries tabs = ws at *
  have hpd : qw * levelWindows n i + levelCapDepth n i ≤ 27 := by omega
  have hdep : qw * levelWindows n i ≤ 24 := by rw [hqw]; omega
  have e6 := hF.withCap h (tw.getD 0 0) hpd hfit (by omega)
  have hcl := hF.capLength d L (tw.getD 0 0) (qw * levelWindows n i) (levelCapDepth n i) ws
  have hcf := hF.capFit d L (tw.getD 0 0) (qw * levelWindows n i) (levelCapDepth n i) hfit
  generalize withCapR d L (tw.getD 0 0) (qw * levelWindows n i) (levelCapDepth n i) ws = ps at *
  have hps : ∀ p ∈ ps, Pcs.WalkedFit p.1 ∧ p.2.length ≤ 27 := fun p hp ↦
    ⟨(hcf p hp).1, (hcf p hp).2.trans (by omega)⟩
  have e7 := hF.fullFrom hdep hfit (by omega) hps (by omega)
  have hfl := hF.fullLength (qw * levelWindows n i) ws ps
  generalize fullFromP (qw * levelWindows n i) ws ps [] = full at *
  have e8 := hF.marks h (full := full.toArray) (by rw [List.size_toArray]; omega) queries
    (n := levelQueries n i) (by omega)
  rw [hl] at e6
  rw [hcl, hl] at e7
  rw [hfl, hcl, hl]
  bound_ops
  link_norm
  link_omega

/-! ## A level off `pcs_open`'s words -/

theorem residualVars_price_le {n : ℕ} (hn : n ≤ 32) :
    Auto.LeanPcs.residualVars.c0.price n ≤ 300 := by
  rw [Auto.LeanPcs.residualVars.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- **The phase of a level of an opening** off `pcs_open`'s words: the level's record and shape
cells, its `pcs_level` call's frame (`pcs_final`'s at the last level) and four words, its
`pcs_tree` call's frame, then the phase. -/
theorem pcsLevelR_le (hpow : PowSqLe) (hP : Pcs.PathOwed) (hF : Pcs.FullOwed)
    (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) {n i : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (hi : i < levelCount n) (ow : Array E) (tabs : E) :
    pcsLevelRC.price T d L n ow tabs i ≤ phaseM cW n i + 10 * cW + 1200000 := by
  have hf := levelFit h16 h32 hi
  have hc := (LeanPcs.levelCount_bounds h16 h32).2
  have hi8 : i ≤ 8 := by omega
  have hk := lvKind_lt i
  have hpf : Guest.B1.Pcs.pcsFold ≤ 8 := by decide
  have hpi : Guest.B1.Pcs.pcsFold * i ≤ 8 * 8 := Nat.mul_le_mul hpf hi8
  have hr : LeanPcs.residualVars n ≤ 5 := by unfold LeanPcs.residualVars; omega
  have e1 := levelRecPtr_price_le hpow (ow.getD 0 0) hi8
  have e2 := levelShapePtr_price_le hpow (ow.getD 1 0) hi8
  have e3 := Pcs.levelCount_price_le (n := n) (by omega)
  have e4 := levelFn_price_le (i := i) (by omega)
  have e5 := treeFn_price_le (i := i) (by omega)
  have e6 := lvKind_price_le (i := i) (by omega)
  have e7 := treeShapeArgs_price_le hpow h32 hi8 hf
  have e8 := residualVars_price_le h32
  have p1 := hpow Protocol.Verifier.gen 10 (1 + Guest.B1.Pcs.pcsFold * i) (by omega) (by omega)
  have p2 := hpow Protocol.Verifier.gen 3 (LeanPcs.residualVars n - 1) (by omega) (by omega)
  have hs : Pcs.siteWordM = 2800 := rfl
  rw [pcsLevelRC.price_eq]
  by_cases hlast : i + 1 < levelCount n
  · simp only [hlast, ↓reduceIte]
    generalize hA : frRC.price d (Guest.B1.Pcs.levelFn i) _ _ = A
    have eA : A ≤ 20 * (4 * 4) + 4000 * 4 + 5000 := by
      rw [← hA]
      exact fr_le h _ _ _ (by rfl) (by omega)
    generalize frR d (Guest.B1.Pcs.levelFn i) _ _ = fl
    generalize hS : siteWordsC.price d L fl T.pcsLevelWords _ 4 = S
    have eS : S ≤ 4 * (cW + Pcs.siteWordM) + 1500 := by
      rw [← hS]
      exact hP.siteWords h _ hT.pcsLevelWords (by omega)
    generalize siteWords d L fl T.pcsLevelWords (lvKind i * 4) 4 = lw
    generalize hB : frRC.price d (Guest.B1.Pcs.treeFn i) _ _ = B
    have eB : B ≤ 20 * (9 * 9) + 4000 * 9 + 5000 := by
      rw [← hB]
      exact fr_le h _ _ _ (by rfl) (by omega)
    generalize hC : pcsPhaseRC.price T d L n i _ _ tabs = C
    have eC : C ≤ phaseM cW n i + 6 * cW + 360000 := by
      rw [← hC]
      exact pcsPhaseR_le hpow hP hF h hT h32 hi8 hf _ _ _
    split_ifs <;> (bound_ops; link_norm; link_omega)
  · simp only [hlast, ↓reduceIte]
    generalize hB : frRC.price d (Guest.B1.Pcs.treeFn i) _ _ = B
    have eB : B ≤ 20 * (9 * 9) + 4000 * 9 + 5000 := by
      rw [← hB]
      exact fr_le h _ _ _ (by rfl) (by omega)
    generalize hC : pcsPhaseRC.price T d L n i _ _ tabs = C
    have eC : C ≤ phaseM cW n i + 6 * cW + 360000 := by
      rw [← hC]
      exact pcsPhaseR_le hpow hP hF h hT h32 hi8 hf _ _ _
    generalize hA : frRC.price d _ _ _ = A
    have eA : A ≤ 20 * (7 * 7) + 4000 * 7 + 5000 := by
      rw [← hA]
      exact fr_le h _ _ _ (by rfl) (by omega)
    generalize hS : siteWordsC.price d L _ T.pcsWords 13 4 = S
    have eS : S ≤ 4 * (cW + Pcs.siteWordM) + 1500 := by
      rw [← hS]
      exact hP.siteWords h _ hT.pcsWords (by omega)
    split_ifs <;> (bound_ops; link_norm; link_omega)

/-- A level's phase has its queries' openings, each fitting the walk of the proof. -/
theorem pcsLevelR_fit (hP : Pcs.PathOwed) (hF : Pcs.FullOwed) {n i : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (hi : i < levelCount n) (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (ow : Array E) (tabs : E) :
    (pcsLevelR T d L n ow tabs i).length = levelQueries n i ∧
      ∀ o ∈ pcsLevelR T d L n ow tabs i, Pcs.OpeningFit o := by
  have hf := levelFit h16 h32 hi
  unfold pcsLevelR
  dsimp only
  split <;> exact pcsPhaseR_fit hP hF hf T d L _ _ _

/-! ## An opening's levels -/

/-- The levels `i, i + 1, …`, `m` of them: each level's queries' openings, each fitting. -/
theorem pcsLevelsR_fit (hP : Pcs.PathOwed) (hF : Pcs.FullOwed) {n : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (T : CellTabs) (d : Dict) (L : MemoryImage κ) (ow : Array E) (tabs : E) :
    ∀ (m i : ℕ), i + m ≤ levelCount n →
      (pcsLevelsR T d L n ow tabs m i).map List.length = (List.range' i m).map (levelQueries n) ∧
        ∀ phase ∈ pcsLevelsR T d L n ow tabs m i, ∀ o ∈ phase, Pcs.OpeningFit o
  | 0, i, _ => ⟨rfl, by simp [pcsLevelsR]⟩
  | m + 1, i, hm => by
    obtain ⟨h1, h2⟩ := pcsLevelR_fit hP hF h16 h32 (show i < levelCount n by omega) T d L ow tabs
    obtain ⟨ih1, ih2⟩ := pcsLevelsR_fit hP hF h16 h32 T d L ow tabs m (i + 1) (by omega)
    rw [pcsLevelsR]
    refine ⟨by rw [List.map_cons, h1, ih1, List.range'_succ, List.map_cons], fun phase hp o ho ↦ ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h2 o ho
    · exact ih2 phase hp o ho

/-- The levels' parts in their queries, levels `i, i + 1, …`, `m` of them. -/
def pcsLevelsM (cW n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, i => phaseM cW n i + pcsLevelsM cW n m (i + 1)

/-- **The phases of the levels `i, i + 1, …` of an opening**, `m` of them. -/
theorem pcsLevelsR_le (hpow : PowSqLe) (hP : Pcs.PathOwed) (hF : Pcs.FullOwed)
    (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) {n : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (ow : Array E) (tabs : E) : ∀ (m i : ℕ), i + m ≤ levelCount n →
      Auto.LeanVM.Guest.DecodeR.pcsLevelsR.c0.price T d L n ow tabs m i ≤
        pcsLevelsM cW n m i + m * (10 * cW + 1200500) + 200
  | 0, i, hm => by
    have hc := (LeanPcs.levelCount_bounds h16 h32).2
    rw [Auto.LeanVM.Guest.DecodeR.pcsLevelsR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero, pcsLevelsM]
    link_norm
    link_omega
  | m + 1, i, hm => by
    have hc := (LeanPcs.levelCount_bounds h16 h32).2
    have ih := pcsLevelsR_le hpow hP hF h hT h16 h32 ow tabs m (i + 1) (by omega)
    have e1 := pcsLevelR_le hpow hP hF h hT h16 h32 (show i < levelCount n by omega) ow tabs
    rw [Auto.LeanVM.Guest.DecodeR.pcsLevelsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, pcsLevelsM]
    rw [Nat.succ_mul]
    bound_ops
    link_norm
    link_omega

/-- A query's part of an opening's price: a walked path, the cap's siblings at the deepest cap,
an opening rebuilt, a mark. -/
def perQM (cW : ℕ) : ℕ :=
  Pcs.walkedM cW + (pcsCapMin + Guest.B1.Pcs.pcsCaps) * Pcs.capNodeM cW + 3000 + Pcs.fullStepM +
    Pcs.markM cW

/-- A level's part in its queries: `perQM` a query and `fullAccM` a pair of queries. -/
theorem phaseM_le {n i : ℕ} (hf : LevelFit n i) (cW : ℕ) :
    phaseM cW n i ≤ levelQueries n i * perQM cW +
      Pcs.fullAccM * (levelQueries n i * levelQueries n i) := by
  have h1 : levelCapDepth n i * Pcs.capNodeM cW ≤
      (pcsCapMin + Guest.B1.Pcs.pcsCaps) * Pcs.capNodeM cW :=
    Nat.mul_le_mul_right _ hf.capDepth.le
  have h2 := Nat.mul_le_mul_left (levelQueries n i) (Nat.add_le_add_right h1 3000)
  have e : levelQueries n i * (Pcs.fullStepM + Pcs.fullAccM * levelQueries n i) =
      levelQueries n i * Pcs.fullStepM + Pcs.fullAccM * (levelQueries n i * levelQueries n i) := by
    ring
  have e2 : levelQueries n i * perQM cW = levelQueries n i * Pcs.walkedM cW +
      levelQueries n i * ((pcsCapMin + Guest.B1.Pcs.pcsCaps) * Pcs.capNodeM cW + 3000) +
      levelQueries n i * Pcs.fullStepM + levelQueries n i * Pcs.markM cW := by
    unfold perQM
    ring
  unfold phaseM
  rw [e, e2]
  omega

/-- The levels' parts: `perQM` a query and `fullAccM` a pair of queries of a level. -/
theorem pcsLevelsM_le {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (cW : ℕ) : ∀ (m i : ℕ),
    i + m ≤ levelCount n →
      pcsLevelsM cW n m i ≤ ((List.range' i m).map (levelQueries n)).sum * perQM cW +
        Pcs.fullAccM * ((List.range' i m).map fun j ↦ levelQueries n j * levelQueries n j).sum
  | 0, i, _ => by simp [pcsLevelsM]
  | m + 1, i, hm => by
    have ih := pcsLevelsM_le h16 h32 cW m (i + 1) (by omega)
    have e1 := phaseM_le (levelFit h16 h32 (show i < levelCount n by omega)) cW
    simp only [pcsLevelsM, List.range'_succ, List.map_cons, List.sum_cons]
    rw [Nat.add_mul, Nat.mul_add]
    omega

/-- The squares of the levels' numbers of queries, at most `100000`. -/
theorem openSquareCountCheck_all :
    (List.range' 16 17).all (fun n ↦ decide (Pcs.openSquareCount n ≤ 100000)) = true := by
  decide +kernel

theorem openSquareCount_le {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    Pcs.openSquareCount n ≤ 100000 :=
  of_decide_eq_true
    (List.all_eq_true.mp openSquareCountCheck_all n (List.mem_range'_1.mpr ⟨h16, by omega⟩))

/-! ## The scalars' count, a commitment's root, a claim's bytes -/

theorem skScalars_le_length : ∀ sk : List Protocol.EndToEnd.Sound.Op,
    LeanPcs.skScalars sk ≤ 2 * sk.length
  | [] => by simp [LeanPcs.skScalars]
  | op :: sk => by
    have := skScalars_le_length sk
    cases op <;> simp only [LeanPcs.skScalars, List.length_cons] <;> omega

/-- The scalars a skeleton's walk takes, counted: one pass. -/
theorem skScalars_price_le : ∀ sk : List Protocol.EndToEnd.Sound.Op, sk.length < 2 ^ 32 →
    Auto.LeanPcs.skScalars.c0.price sk ≤ sk.length * 300 + 100
  | [], _ => by
    rw [Auto.LeanPcs.skScalars.c0.price_eq]
    link_norm
    link_omega
  | op :: sk, hl => by
    have hl' : sk.length < 2 ^ 32 := by
      rw [List.length_cons] at hl
      omega
    have ih := skScalars_price_le sk hl'
    have hs := skScalars_le_length sk
    rw [Auto.LeanPcs.skScalars.c0.price_eq]
    cases op <;>
      (simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]; bound_ops; link_norm; link_omega)

/-- A commitment's root off its five words. -/
theorem digestAtLanesR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (p : E) :
    Auto.LeanVM.Guest.DecodeR.digestAtLanesR.c0.price d L p ≤ 5 * cW + 26000 := by
  have c0 := cellPow_le (c := 0) (k := 3) (by omega) (by omega)
  have c1 := cellPow_le (c := 1) (k := 3) (by omega) (by omega)
  have c2 := cellPow_le (c := 2) (k := 3) (by omega) (by omega)
  have c3 := cellPow_le (c := 3) (k := 3) (by omega) (by omega)
  have c4 := cellPow_le (c := 4) (k := 3) (by omega) (by omega)
  have w0 := h.word (p.limb 0 * addressOfIndex 0)
  have w1 := h.word (p.limb 0 * addressOfIndex 1)
  have w2 := h.word (p.limb 0 * addressOfIndex 2)
  have w3 := h.word (p.limb 0 * addressOfIndex 3)
  have w4 := h.word (p.limb 0 * addressOfIndex 4)
  rw [Auto.LeanVM.Guest.DecodeR.digestAtLanesR.c0.price_eq]
  link_norm
  link_omega

private theorem length_flatMap_elementBytes (xs : List E) :
    (xs.flatMap LeanPcs.elementBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, LeanPcs.elementBytes_length, List.length_cons]
    omega

/-- **A claim's bytes**: the commitment's `64`, then `24` a coordinate of the point and the
value's. -/
theorem claimBytesL_le {n : ℕ} (hn : n < 2 ^ 64) (root : LeanPcs.Digest320) (ood : E)
    (point : List E) (value : E) :
    claimBytesLC.price n root ood point value ≤ point.length * 37000 + 200000 := by
  have hv : LeanPcs.version < 2 ^ 64 := by decide
  have m1 := map_le Protocol.KeccakHash.wordBytes
    (fun w ↦ claimBytesLC.lam0.price w + capture 0) (c := 7900) root.toList fun w _ ↦ by
      have := wordBytes_price_le w
      rw [claimBytesLC.lam0.price_eq]
      link_norm
      omega
  have f1 := flatten_le (root.toList.map Protocol.KeccakHash.wordBytes)
  have r1 := reverseAux_le ood.toBytes []
  have a1 := append_le (LeanPcs.elementBytes ood) (LeanPcs.digestBytes root)
  have a2 := append_le (LeanPcs.digestBytes root ++ LeanPcs.elementBytes ood)
    [LeanPcs.version.toUInt8, n.toUInt8]
  have m2 := map_le LeanPcs.elementBytes
    (fun x ↦ claimBytesLC.lam1.price x + capture 0) (c := 14000) point fun x _ ↦ by
      have hr := reverseAux_le x.toBytes []
      rw [Guest.DecodeR.length_toBytes] at hr
      rw [claimBytesLC.lam1.price_eq]
      simp only [wordBytesOnto_price]
      link_norm
      omega
  have f2 := flatten_le (point.map LeanPcs.elementBytes)
  have a3 := append_le (point.flatMap LeanPcs.elementBytes)
    ([LeanPcs.version.toUInt8, n.toUInt8] ++ (LeanPcs.digestBytes root ++ LeanPcs.elementBytes ood))
  have r2 := reverseAux_le value.toBytes []
  have a4 := append_le (LeanPcs.elementBytes value)
    ([LeanPcs.version.toUInt8, n.toUInt8] ++ (LeanPcs.digestBytes root ++ LeanPcs.elementBytes ood) ++
      point.flatMap LeanPcs.elementBytes)
  have l1 : (root.toList.map Protocol.KeccakHash.wordBytes).flatten.length = 40 := by
    rw [← List.flatMap_def]
    exact LeanPcs.digestBytes_length root
  have l2 : (point.map LeanPcs.elementBytes).flatten.length = 24 * point.length := by
    rw [← List.flatMap_def]
    exact length_flatMap_elementBytes point
  rw [l1, List.length_map, Vector.length_toList] at f1
  rw [l2, List.length_map] at f2
  rw [Vector.length_toList] at m1
  rw [Guest.DecodeR.length_toBytes] at r1 r2
  rw [LeanPcs.digestBytes_length] at a1
  simp only [List.length_append, List.length_cons, List.length_nil, LeanPcs.digestBytes_length,
    LeanPcs.elementBytes_length, length_flatMap_elementBytes] at a2 a3 a4
  rw [claimBytesLC.price_eq]
  simp only [wordBytesOnto_price]
  bound_ops
  link_norm
  link_omega

/-! ## A claim and its opening -/

/-- **The bound on a claim with its opening**: `perQM` a query of at most `492`, `fullAccM` a pair
of queries of a level, the walk of the proof, and the frames, words and bytes around them. -/
def openingM (cW : ℕ) : ℕ :=
  492 * perQM cW + Pcs.fullAccM * 100000 + 348000000 + 250 * cW + 16500000

/-- **A claim with its opening** off its `pcs_claim_opening` call: the claim's and `pcs_open`'s
frames and words, the commitment and the claim's bytes, the scalars, the levels' phases, the walk
of the proof. -/
theorem pcsOpeningR_le (hpow : PowSqLe) (hP : Pcs.PathOwed) (hF : Pcs.FullOwed)
    (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) (hl tabs : E) :
    pcsOpeningRC.price T d L hl tabs ≤ openingM cW := by
  have hs : Pcs.siteWordM = 2800 := rfl
  rw [pcsOpeningRC.price_eq]
  -- the claim's call: its frame and four words
  generalize hA : frRC.price d _ [hl, tabs] [] = A
  have eA : A ≤ 20 * (2 * 2) + 4000 * 2 + 5000 := by
    rw [← hA]
    exact fr_le h _ _ _ (by rfl) (by omega)
  generalize frR d _ [hl, tabs] [] = fc
  generalize hS1 : siteWordsC.price d L fc T.pcsWords 3 4 = S1
  have eS1 : S1 ≤ 4 * (cW + Pcs.siteWordM) + 1500 := by
    rw [← hS1]
    exact hP.siteWords h _ hT.pcsWords (by omega)
  generalize siteWords d L fc T.pcsWords 3 4 = cw
  -- the size
  have hlg := logGTR_lt d (cw.getD 0 0) (b := Guest.B1.Pcs.pcsNSizes) (by decide)
  have eL := logGTR_le h (cw.getD 0 0) (b := Guest.B1.Pcs.pcsNSizes) (by decide)
  have hmin : Guest.B1.Pcs.pcsMinVars = 16 := rfl
  have hsz : Guest.B1.Pcs.pcsNSizes = 17 := rfl
  generalize hn : Guest.B1.Pcs.pcsMinVars +
    logGTR d (cw.getD 0 0) Guest.B1.Pcs.pcsNSizes = n
  have h16 : 16 ≤ n := by omega
  have h32 : n ≤ 32 := by omega
  have hc := (LeanPcs.levelCount_bounds h16 h32).2
  -- `pcs_open`'s call: its frame and six words
  generalize hB : frRC.price d _ [cw.getD 0 0, cw.getD 2 0, cw.getD 1 0, cw.getD 3 0, tabs] [] = B
  have eB : B ≤ 20 * (5 * 5) + 4000 * 5 + 5000 := by
    rw [← hB]
    exact fr_le h _ _ _ (by rfl) (by omega)
  generalize frR d _ [cw.getD 0 0, cw.getD 2 0, cw.getD 1 0, cw.getD 3 0, tabs] [] = fo
  generalize hS2 : siteWordsC.price d L fo T.pcsWords 7 6 = S2
  have eS2 : S2 ≤ 6 * (cW + Pcs.siteWordM) + 1500 := by
    rw [← hS2]
    exact hP.siteWords h _ hT.pcsWords (by omega)
  generalize siteWords d L fo T.pcsWords 7 6 = ow
  -- the commitment, the point, the value, the claim's bytes
  have e1 := digestAtLanesR_le h (cw.getD 2 0)
  have c5 := cellPow_le (c := 5) (k := 3) (by omega) (by omega)
  have c6 := cellPow_le (c := 6) (k := 3) (by omega) (by omega)
  have w5 := h.word ((cw.getD 2 0).limb 0 * addressOfIndex 5)
  have w6 := h.word ((cw.getD 2 0).limb 0 * addressOfIndex 6)
  have e2 := (wordsFromR_le h n ((cw.getD 1 0).limb 0) (by omega)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right (cW + 600) h32) 100)
  have e3 := claimBytesL_le (n := n) (by omega) (digestAtLanesR d L (cw.getD 2 0))
    (wordR d L ((cw.getD 2 0).limb 0 * addressOfIndex 5))
    (wordsFromR d L ((cw.getD 1 0).limb 0) n)
    (wordR d L ((cw.getD 2 0).limb 0 * addressOfIndex 6))
  rw [length_wordsFromR] at e3
  -- the scalars
  have e4 := Pcs.skOpen_price_le h16 h32
  have hlen := (Pcs.skOpen_fit h16 h32).len
  have e5 := skScalars_price_le (LeanPcs.skOpen n) (by omega)
  have hsc := LeanPcs.openScalars_le h16 h32
  have e6 := (wordsFromR_le h (LeanPcs.openScalars n) ((ow.getD 3 0).limb 0) (by omega)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right (cW + 600) hsc) 100)
  have e7 := Pcs.levelCount_price_le (n := n) (by omega)
  -- the levels' phases
  have e8 := pcsLevelsR_le hpow hP hF h hT h16 h32 ow tabs (levelCount n) 0 (by omega)
  have e9 := pcsLevelsM_le h16 h32 cW (levelCount n) 0 (by omega)
  have hsum1 : ((List.range' 0 (levelCount n)).map (levelQueries n)).sum =
      LeanPcs.openQueryCount n := by
    rw [← List.range_eq_range']
    rfl
  have hsum2 : ((List.range' 0 (levelCount n)).map fun j ↦
      levelQueries n j * levelQueries n j).sum = Pcs.openSquareCount n := by
    rw [← List.range_eq_range']
    rfl
  rw [hsum1, hsum2] at e9
  have hq := Nat.mul_le_mul_right (perQM cW) (LeanPcs.openQueryCount_le h16 h32)
  have hsq := Nat.mul_le_mul_left Pcs.fullAccM (openSquareCount_le h16 h32)
  have hlv := Nat.mul_le_mul_right (10 * cW + 1200500) hc
  -- the walk of the proof
  obtain ⟨hlens, hofit⟩ := pcsLevelsR_fit hP hF h16 h32 T d L ow tabs (levelCount n) 0 (by omega)
  generalize pcsLevelsR T d L n ow tabs (levelCount n) 0 = os at *
  have hos : Pcs.OpeningsFit os := fun phase hp ↦ by
    refine ⟨?_, fun o ho ↦ hofit phase hp o ho⟩
    have hm : phase.length ∈ os.map List.length := List.mem_map.2 ⟨phase, hp, rfl⟩
    rw [hlens] at hm
    obtain ⟨j, hj, hj'⟩ := List.mem_map.1 hm
    have := (levelFit h16 h32 (show j < levelCount n by
      have := (List.mem_range'_1.1 hj).2
      omega)).queries
    omega
  have e10 := Pcs.proofOfReadK_price_le h16 h32 (digestAtLanesR d L (cw.getD 2 0))
    (wordsFromR d L ((ow.getD 3 0).limb 0) (LeanPcs.openScalars n)) os hos
  have hcount : Pcs.openCount os = LeanPcs.openQueryCount n := by
    unfold Pcs.openCount
    rw [hlens, hsum1]
  have hsquares : Pcs.openSquares os = Pcs.openSquareCount n := by
    have hm : (os.map fun phase ↦ phase.length * phase.length) =
        (os.map List.length).map fun x ↦ x * x := by
      rw [List.map_map]
      rfl
    unfold Pcs.openSquares
    rw [hm, hlens, List.map_map]
    exact hsum2
  rw [hcount, hsquares] at e10
  have hwalk := Pcs.openWalkBound_le h16 h32
  unfold Pcs.openWalkBound at hwalk
  unfold openingM
  bound_ops
  link_norm
  link_omega

/-! ## A statement's claims -/

/-- As many claims as asked. -/
theorem length_pcsOpeningsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (hl tabs : E) :
    ∀ (m c : ℕ), (pcsOpeningsR T d L hl tabs m c).length = m
  | 0, _ => rfl
  | m + 1, c => by rw [pcsOpeningsR, List.length_cons, length_pcsOpeningsR T d L hl tabs m (c + 1)]

/-- **The claims `c, c + 1, …` of a statement with their openings**, `m` of them, each within
`openingM`. -/
theorem pcsOpeningsR_le (hpow : PowSqLe) (hP : Pcs.PathOwed) (hF : Pcs.FullOwed)
    (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) (hl tabs : E) :
    ∀ (m c : ℕ), c + m ≤ 16 →
      Auto.LeanVM.Guest.DecodeR.pcsOpeningsR.c0.price T d L hl tabs m c ≤
        m * (openingM cW + 108000) + 200
  | 0, c, hm => by
    rw [Auto.LeanVM.Guest.DecodeR.pcsOpeningsR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | m + 1, c, hm => by
    have ih := pcsOpeningsR_le hpow hP hF h hT hl tabs m (c + 1) (by omega)
    have e1 := hashPtr_price_le hpow hl (c := c) (by omega)
    have e2 := pcsOpeningR_le hpow hP hF h hT (Guest.B1.Pcs.hashPtr hl c) tabs
    rw [Auto.LeanVM.Guest.DecodeR.pcsOpeningsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    rw [Nat.succ_mul]
    bound_ops
    link_norm
    link_omega

/-- **The claims and openings a `verify_lean_pcs_statement` call checked**, off its frame: its
three words, then each of its `k ≤ 16` claims within `openingM`. -/
theorem pcsWitR_le (hpow : PowSqLe) (hP : Pcs.PathOwed) (hF : Pcs.FullOwed)
    (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) (fo : Option K) :
    pcsWitRC.price T d L fo ≤
      (pcsWitR T d L fo).length * (openingM cW + 108000) + 3 * cW + 12000 := by
  have hs : Pcs.siteWordM = 2800 := rfl
  have e1 := hP.siteWords h fo hT.pcsWords (k := 0) (n := 3) (by omega)
  have hmax : Guest.B1.Pcs.pcsMaxClaims = 16 := rfl
  rw [pcsWitRC.price_eq]
  have hlen : (pcsWitR T d L fo).length =
      logGTR d ((siteWords d L fo T.pcsWords 0 3).getD 2 0) Guest.B1.Pcs.pcsMaxClaims + 1 := by
    unfold pcsWitR
    exact length_pcsOpeningsR T d L _ _ _ 0
  rw [hlen]
  generalize siteWords d L fo T.pcsWords 0 3 = vw
  have hlg := logGTR_lt d (vw.getD 2 0) (b := Guest.B1.Pcs.pcsMaxClaims) (by decide)
  have eL := logGTR_le h (vw.getD 2 0) (b := Guest.B1.Pcs.pcsMaxClaims) (by decide)
  have e2 := pcsOpeningsR_le hpow hP hF h hT (vw.getD 0 0) (vw.getD 1 0)
    (logGTR d (vw.getD 2 0) Guest.B1.Pcs.pcsMaxClaims + 1) 0 (by omega)
  bound_ops
  link_norm
  link_omega

/-! ## The raw statements -/

/-- **A raw leanPCS statement** off `main`'s frame: its slot, its statement's cells, its call's
frame and what the call checked (`pcsWitR_le`). The slot's search (`cS`, a slot below `2^40`), the
statement off its cells (`cA`), the window table (`cT`) and the logarithm of a chain cell up to
`m` (`cD`) are bounded by hypothesis. -/
theorem rawPcsR_le (hpow : PowSqLe) (hP : Pcs.PathOwed) (hF : Pcs.FullOwed)
    (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) {tp : Array ℕ × Array ℕ}
    {cS cA cT cD : ℕ}
    (hslot : ∀ e, e < 2 ^ 64 → Auto.LeanVM.Guest.Fast.slotIn.c0.price tp.1 tp.2 e ≤ cS)
    (hslotv : ∀ e, Guest.Fast.slotIn tp.1 tp.2 e < 2 ^ 40)
    (hat : ∀ (a : K) (s : ℕ), s < 2 ^ 40 →
      Auto.LeanVM.Guest.DecodeR.pcsAtR.c0.price d L a s ≤ cA)
    (htab : Auto.LeanVM.Guest.DecodeR.tabsR.c0.price T d L ≤ cT)
    {m : ℕ} (hdl : ∀ i ≤ m, gLogRC.price d dl₀ pdl₀ (wordR d L
      ((mw T d L (val% «main» "pcs_opened")).limb 0 * addressOfIndex i)) ≤ cD)
    {base j : ℕ} (hb : base + j < 2 ^ 64) (hj : j < 2 ^ 34) (hjm : j < m) :
    rawPcsRC.price T d L dl₀ pdl₀ tp base j ≤
      (rawPcsR T d L dl₀ tp base j).2.length * (openingM cW + 108000) +
        (4 * cS + cA + cT + 2 * cD + 7 * cW + 1000000) := by
  have m1 := mw_le h hT.main (k := val% «main» "pc_table") (by omega)
  have m2 := mw_le h hT.main (k := val% «main» "pcs_opened") (by omega)
  have es := hslot (base + j) hb
  have hsv := hslotv (base + j)
  have hpc : Guest.B1.Digest.pcsCells ≤ 4 := by decide
  have hmul : Guest.B1.Digest.pcsCells * Guest.Fast.slotIn tp.1 tp.2 (base + j) < 2 ^ 42 := by
    have := Nat.mul_le_mul hpc (show Guest.Fast.slotIn tp.1 tp.2 (base + j) ≤ 2 ^ 40 - 1 by omega)
    omega
  have ea := hat ((mw T d L (val% «main» "pc_table")).limb 0) _ hsv
  have p1 := hpow Protocol.Verifier.gen 42
    (Guest.B1.Digest.pcsCells * Guest.Fast.slotIn tp.1 tp.2 (base + j)) hmul (by omega)
  have c1 := cellPow_le (c := j + 1) (k := 35) (by omega) (by omega)
  have c2 := cellPow_le (c := j) (k := 35) (by omega) (by omega)
  have w1 := h.word ((mw T d L (val% «main» "pcs_opened")).limb 0 * addressOfIndex (j + 1))
  have w2 := h.word ((mw T d L (val% «main» "pcs_opened")).limb 0 * addressOfIndex j)
  have g1 := hdl (j + 1) (by omega)
  have g2 := hdl j (by omega)
  have l1 := gLogR_lt d dl₀
    (wordR d L ((mw T d L (val% «main» "pcs_opened")).limb 0 * addressOfIndex (j + 1)))
  have l2 := gLogR_lt d dl₀
    (wordR d L ((mw T d L (val% «main» "pcs_opened")).limb 0 * addressOfIndex j))
  have p2 := hpow Protocol.Verifier.gen 34
    (gLogR d dl₀ (wordR d L
        ((mw T d L (val% «main» "pcs_opened")).limb 0 * addressOfIndex (j + 1))) -
      gLogR d dl₀ (wordR d L ((mw T d L (val% «main» "pcs_opened")).limb 0 * addressOfIndex j)))
    (by omega) (by omega)
  unfold rawPcsR
  dsimp only
  rw [rawPcsRC.price_eq]
  generalize hA : frRC.price d _ _ _ = A
  have eA : A ≤ 20 * (3 * 3) + 4000 * 3 + 5000 := by
    rw [← hA]
    exact fr_le h _ _ _ (by rfl) (by omega)
  generalize frR d _ _ _ = fo
  have ew := pcsWitR_le hpow hP hF h hT fo
  bound_ops
  link_norm
  link_omega

/-- **The raw leanPCS statements `j, j + 1, …`**, `n` of them: `openingM` for each of their
claims, and a raw statement's own readers each. -/
theorem rawPcsListR_le (hpow : PowSqLe) (hP : Pcs.PathOwed) (hF : Pcs.FullOwed)
    (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) {tp : Array ℕ × Array ℕ}
    {cS cA cT cD : ℕ}
    (hslot : ∀ e, e < 2 ^ 64 → Auto.LeanVM.Guest.Fast.slotIn.c0.price tp.1 tp.2 e ≤ cS)
    (hslotv : ∀ e, Guest.Fast.slotIn tp.1 tp.2 e < 2 ^ 40)
    (hat : ∀ (a : K) (s : ℕ), s < 2 ^ 40 →
      Auto.LeanVM.Guest.DecodeR.pcsAtR.c0.price d L a s ≤ cA)
    (htab : Auto.LeanVM.Guest.DecodeR.tabsR.c0.price T d L ≤ cT)
    {m : ℕ} (hdl : ∀ i ≤ m, gLogRC.price d dl₀ pdl₀ (wordR d L
      ((mw T d L (val% «main» "pcs_opened")).limb 0 * addressOfIndex i)) ≤ cD)
    {base : ℕ} (hb : base < 2 ^ 63) : ∀ (n j : ℕ), j + n < 2 ^ 34 → j + n ≤ m →
      Auto.LeanVM.Guest.DecodeR.rawPcsListR.c0.price T d L dl₀ pdl₀ tp base n j ≤
        ((rawPcsListR T d L dl₀ tp base n j).map (·.2.length)).sum * (openingM cW + 108000) +
          n * (4 * cS + cA + cT + 2 * cD + 7 * cW + 1000500) + 200
  | 0, j, hn, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.rawPcsListR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | n + 1, j, hn, hm => by
    have ih := rawPcsListR_le hpow hP hF h hT hslot hslotv hat htab hdl hb n (j + 1) (by omega)
      (by omega)
    have e1 := rawPcsR_le hpow hP hF h hT hslot hslotv hat htab hdl (base := base) (j := j)
      (by omega) (by omega) (by omega)
    rw [Auto.LeanVM.Guest.DecodeR.rawPcsListR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, rawPcsListR, List.map_cons, List.sum_cons]
    rw [Nat.add_mul, Nat.succ_mul]
    bound_ops
    link_norm
    link_omega

/-- A statement holds at least one claim. -/
theorem length_pcsWitR_pos (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    1 ≤ (pcsWitR T d L fo).length := by
  have h : (pcsWitR T d L fo).length =
      logGTR d ((siteWords d L fo T.pcsWords 0 3).getD 2 0) Guest.B1.Pcs.pcsMaxClaims + 1 := by
    unfold pcsWitR
    exact length_pcsOpeningsR T d L _ _ _ 0
  omega

/-- **The raw statements are at most their claims**: each holds at least one. -/
theorem rawPcsListR_count_le (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    (tp : Array ℕ × Array ℕ) (base : ℕ) : ∀ n j,
      n ≤ ((rawPcsListR T d L dl₀ tp base n j).map (·.2.length)).sum
  | 0, _ => Nat.zero_le _
  | n + 1, j => by
    have ih := rawPcsListR_count_le T d L dl₀ tp base n (j + 1)
    have h1 : 1 ≤ (rawPcsR T d L dl₀ tp base j).2.length := length_pcsWitR_pos T d L _
    rw [rawPcsListR, List.map_cons, List.sum_cons]
    omega

end

end LeanVM.Ram.Price.Dec
