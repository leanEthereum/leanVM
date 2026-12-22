module

public import LeanVM.Ram.Price.Decoder.LinkRead
public import LeanVM.Ram.Price.Decoder.PcsOwed
public import LeanVM.Ram.Price.Decoder.PcsWalk
public import LeanVM.Guest.B1.Pcs.Shape
import LeanVM.Ram.Price.Decoder.LinkKit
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

end

end LeanVM.Ram.Price.Dec
