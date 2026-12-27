module

public import LeanVM.Ram.Price.Decoder.LinkRead
public import LeanVM.Ram.Price.Decoder.LeanPcsOwed
public import LeanVM.Ram.Price.Decoder.LeanPcsWalk
import LeanVM.Ram.Price.Decoder.LinkLeanPcsPath
import LeanVM.Ram.Price.Decoder.LinkLeanPcsFull
public import LeanVM.Guest.B1.LeanPcs.Shape
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Decoder.LinkWalkOpen
import LeanVM.Ram.Price.Extractor.LinkKeys
import LeanVM.Guest.DecodeR.BytesLength
import LeanVM.Protocol.LeanPcs.Claim
import LeanVM.Protocol.LeanPcs.OpenPruned
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# The decoder's readers within their bounds: a raw leanPCS statement

The readers of a raw leanPCS statement's claims and opening proofs (`Guest/DecodeR/LeanPcs.lean`)
compiled, under `ReadOK`, on the two lower layers `LinkLeanPcsPath.lean` and `LinkLeanPcsFull.lean`:

* `LevelFit n i`: what the prices take of a level's shape, from the ladder's tables
  (`levelFit`);
* the shape's small functions (`levelCapDepth_price_le`, `levelWindows_price_le`,
  `treeShapeArgs_price_le`, the pointers into the records);
* **`leanPcsWalkR_le`**: a level's walked paths, `walkedM` a query;
* **`leanPcsOpeningProofR_le`**, **`leanPcsWitR_le`**: a claim with its opening proof within `openingProofM`, and a
  statement's claims, `openingProofM` each;
* **`rawLeanPcsClaimsR_le`**: the raw statement's claims off `main`'s frame, the slot's search, the
  window table and the count's logarithm each within a bound given as a hypothesis;
* **`leanPcsPhaseR_le`**: a level's phase of openings: its walked paths, the cap's siblings, the
  openings rebuilt, one a sampled query; `leanPcsPhaseR_fit`: as many openings as queries, each a row
  of at most `96` words at a position below `2^64`.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanVM.Guest.B1.LeanPcs (levelWindows levelCapDepth qw leanPcsCapMin)
open _root_.LeanPcs (levelQueries levelDepth levelCount levelVars levelRate)
open LeanVM.CostMachine (Op limbs)

@[expose] public section

/-! ## A level's shape -/

/-- **What the prices take of level `i` of `2^n` words**: at most `292` queries, one to four
windows, a tree of at most `27` levels, the cap above the windows and one of `LEAN_PCS_CAPS` depths
from `LEAN_PCS_CAP_MIN`. -/
structure LevelFit (n i : ℕ) : Prop where
  queries : levelQueries n i ≤ 292
  windows1 : 1 ≤ levelWindows n i
  windows4 : levelWindows n i ≤ 4
  depth : levelDepth n i ≤ 27
  cap : levelCapDepth n i + qw * levelWindows n i = levelDepth n i
  capDepth : levelCapDepth n i < leanPcsCapMin + Guest.B1.LeanPcs.leanPcsCaps

/-- **Every level of an opening proof of `2^n` words fits**, for `16 ≤ n ≤ 32`. -/
theorem levelFit {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    LevelFit n i := by
  obtain ⟨-, hq, -, -, hd⟩ := LeanPcs.level_bounds h16 h32 hi
  have ht := Guest.B1.LeanPcs.levelTables h16 h32 hi
  have hcd := ht.capDepth_lt
  have hw1 := ht.windows_pos
  have hw4 := ht.windows_le
  have hcap := ht.depth_eq
  have h4 : Guest.B1.LeanPcs.leanPcsWindows = 4 := rfl
  exact ⟨hq, hw1, by omega, hd, hcap, hcd⟩

/-! ## The shape's small functions -/

theorem treeFn_price_le {i : ℕ} (hi : i < 2 ^ 64) :
    Auto.LeanVM.Guest.B1.LeanPcs.treeFn.c0.price i ≤ 300 := by
  rw [Auto.LeanVM.Guest.B1.LeanPcs.treeFn.c0.price_eq]
  simp only [ite_self]
  bound_ops
  link_norm
  link_omega

theorem levelFn_price_le {i : ℕ} (hi : i < 2 ^ 64) :
    Auto.LeanVM.Guest.B1.LeanPcs.levelFn.c0.price i ≤ 300 := by
  rw [Auto.LeanVM.Guest.B1.LeanPcs.levelFn.c0.price_eq]
  simp only [ite_self]
  bound_ops
  link_norm
  link_omega

theorem queriesFn_price_le {i w : ℕ} (hi : i < 2 ^ 64) (hw : w < 2 ^ 64) :
    Auto.LeanVM.Guest.B1.LeanPcs.queriesFn.c0.price i w ≤ 400 := by
  rw [Auto.LeanVM.Guest.B1.LeanPcs.queriesFn.c0.price_eq]
  simp only [ite_self]
  split_ifs <;> (bound_ops; link_norm; link_omega)

/-- A level's cap's depth, from the ladder. -/
theorem levelCapDepth_price_le {n i : ℕ} (hn : n ≤ 32) (hi : i ≤ 8)
    (hd : levelDepth n i ≤ 27) :
    Auto.LeanVM.Guest.B1.LeanPcs.levelCapDepth.c0.price n i ≤ 600 := by
  have e1 := LeanPcs.levelVars_price_le (n := n) (i := i) (by omega) (by omega)
  have e2 := LeanPcs.levelRate_price_le (i := i) (by omega)
  have hsum : levelDepth n i = levelVars n i + levelRate i := rfl
  have hq : qw < 2 ^ 64 := by decide
  have hc : leanPcsCapMin < 2 ^ 64 := by decide
  have hmod := Nat.mod_lt (levelDepth n i - leanPcsCapMin) (show 0 < qw by decide)
  rw [Auto.LeanVM.Guest.B1.LeanPcs.levelCapDepth.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- A level's windows, from the ladder. -/
theorem levelWindows_price_le {n i : ℕ} (hn : n ≤ 32) (hi : i ≤ 8) (hf : LevelFit n i) :
    Auto.LeanVM.Guest.B1.LeanPcs.levelWindows.c0.price n i ≤ 1400 := by
  have hd := hf.depth
  have hcap := hf.cap
  have e1 := LeanPcs.levelVars_price_le (n := n) (i := i) (by omega) (by omega)
  have e2 := LeanPcs.levelRate_price_le (i := i) (by omega)
  have e3 := levelCapDepth_price_le hn hi hd
  have hsum : levelDepth n i = levelVars n i + levelRate i := rfl
  have hq : qw < 2 ^ 64 := by decide
  rw [Auto.LeanVM.Guest.B1.LeanPcs.levelWindows.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- The shape arguments of a level's `lean_pcs_tree` call: three powers of `g`. -/
theorem treeShapeArgs_price_le {n i : ℕ} (hn : n ≤ 32) (hi : i ≤ 8)
    (hf : LevelFit n i) :
    Auto.LeanVM.Guest.B1.LeanPcs.treeShapeArgs.c0.price n i ≤ 128000 := by
  have hd := hf.depth
  have hcap := hf.cap
  have hq := hf.queries
  have hw := hf.windows4
  have e1 := LeanPcs.levelQueries_price_le (n := n) (i := i) hn hi
  have e2 := levelCapDepth_price_le hn hi hd
  have e3 := levelWindows_price_le hn hi hf
  have p1 := powSqE_le Protocol.Verifier.gen 10 (levelQueries n i) (by omega) (by omega)
  have p2 := powSqE_le Protocol.Verifier.gen 5 (levelCapDepth n i - leanPcsCapMin) (by omega)
    (by omega)
  have p3 := powSqE_le Protocol.Verifier.gen 3 (levelWindows n i - 1) (by omega) (by omega)
  have hc : leanPcsCapMin < 2 ^ 64 := by decide
  rw [Auto.LeanVM.Guest.B1.LeanPcs.treeShapeArgs.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- A level's record in the opening proof's chain. -/
theorem levelRecPtr_price_le (chain : E) {i : ℕ} (hi : i ≤ 8) :
    Auto.LeanVM.Guest.B1.LeanPcs.levelRecPtr.c0.price chain i ≤ 152000 := by
  have hlv : Guest.B1.LeanPcs.leanPcsLv ≤ 16 := by decide
  have hl : Guest.B1.LeanPcs.leanPcsLv * i < 2 ^ 10 := by
    have := Nat.mul_le_mul hlv hi
    omega
  have p1 := powSqE_le Protocol.Verifier.gen 10 (Guest.B1.LeanPcs.leanPcsLv * i) hl (by omega)
  rw [Auto.LeanVM.Guest.B1.LeanPcs.levelRecPtr.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- A level's cells in the shape record. -/
theorem levelShapePtr_price_le (shape : E) {i : ℕ} (hi : i ≤ 8) :
    Auto.LeanVM.Guest.B1.LeanPcs.levelShapePtr.c0.price shape i ≤ 152000 := by
  have hls : Guest.B1.LeanPcs.leanPcsLs ≤ 16 := by decide
  have hh : Guest.B1.LeanPcs.leanPcsHead ≤ 16 := by decide
  have hl : Guest.B1.LeanPcs.leanPcsHead + Guest.B1.LeanPcs.leanPcsLs * i < 2 ^ 10 := by
    have := Nat.mul_le_mul hls hi
    omega
  have p1 := powSqE_le Protocol.Verifier.gen 10 (Guest.B1.LeanPcs.leanPcsHead + Guest.B1.LeanPcs.leanPcsLs * i)
    hl (by omega)
  rw [Auto.LeanVM.Guest.B1.LeanPcs.levelShapePtr.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- A claim's hash in a statement's list. -/
theorem hashPtr_price_le (hl : E) {c : ℕ} (hc : c ≤ 16) :
    Auto.LeanVM.Guest.B1.LeanPcs.hashPtr.c0.price hl c ≤ 107000 := by
  have p1 := powSqE_le Protocol.Verifier.gen 7 (5 * c) (by omega) (by omega)
  rw [Auto.LeanVM.Guest.B1.LeanPcs.hashPtr.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-! ## A level's walked paths -/

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-- As many walked paths as the level has queries. -/
theorem length_leanPcsWalkR (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (n i : ℕ) (tw : Array E) (queries tabs : E) :
    (leanPcsWalkR T d L n i tw queries tabs).length = levelQueries n i := by
  unfold leanPcsWalkR
  exact LeanPcs.length_walkedsR _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Each walked path of a level fits. -/
theorem leanPcsWalkR_fit {n i : ℕ} (hf : LevelFit n i) (T : CellTabs) (d : Dict)
    (L : MemoryImage κ) (tw : Array E) (queries tabs : E) :
    ∀ x ∈ leanPcsWalkR T d L n i tw queries tabs, LeanPcs.WalkedFit x := by
  unfold leanPcsWalkR
  exact LeanPcs.walkedsR_fit _ _ _ _ hf.windows4 _ _ _ _ _ _ _ _

/-- **A level's walked paths** off `lean_pcs_tree`'s words: `lean_pcs_queries`' frame, its two words, then
`walkedM` a query. -/
theorem leanPcsWalkR_le (h : ReadOK d L dl₀ pdl₀ cW cL)
    {T : CellTabs} (hT : TabsSmall T) {n i : ℕ} (hn : n ≤ 32) (hi : i ≤ 8) (hf : LevelFit n i)
    (tw : Array E) (queries tabs : E) :
    leanPcsWalkRC.price T d L n i tw queries tabs ≤
      levelQueries n i * LeanPcs.walkedM cW + 2 * cW + 426000 := by
  have hq := hf.queries
  have hw1 := hf.windows1
  have hw4 := hf.windows4
  have hk := lvKind_lt i
  have hfo : Guest.B1.LeanPcs.levelFolds i ≤ 8 := by
    unfold Guest.B1.LeanPcs.levelFolds
    split <;> decide
  have h2 : 2 ^ Guest.B1.LeanPcs.levelFolds i ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hfo
  have e1 := levelWindows_price_le hn hi hf
  have e2 := LeanPcs.levelQueries_price_le (n := n) (i := i) hn hi
  have p1 := powSqE_le Protocol.Verifier.gen 10 (levelQueries n i) (by omega) (by omega)
  have p2 := powSqE_le Protocol.Verifier.gen 8 (2 ^ Guest.B1.LeanPcs.levelFolds i - 2) (by omega)
    (by omega)
  have e3 := queriesFn_price_le (i := i) (w := levelWindows n i) (by omega) (by omega)
  have e4 := LeanPcs.lvKind_price_le (i := i) (by omega)
  have hs : LeanPcs.siteWordM = 2800 := rfl
  rw [leanPcsWalkRC.price_eq]
  simp only [ite_self]
  generalize hX : Auto.LeanVM.Guest.DecodeR.walkedsR.c0.price T d L i (levelWindows n i) _ _ tabs
    _ _ _ (levelQueries n i) 0 = X
  have hwt : LeanPcs.walkTopM = 136000 := rfl
  have e7 : X ≤ levelQueries n i * LeanPcs.walkedM cW + LeanPcs.walkTopM := by
    rw [← hX]
    exact LeanPcs.walkedsR_le h hT i (by omega) hw1 hw4 _ _ _ _ _ (by rfl) _ _ (by omega)
  generalize hS : siteWordsC.price d L _ T.leanPcsQueriesWords _ 2 = S
  have e6 : S ≤ 2 * (cW + LeanPcs.siteWordM) + 1500 := by
    rw [← hS]
    exact LeanPcs.siteWords_le h _ hT.leanPcsQueriesWords (by omega)
  generalize hF5 : frRC.price d (Guest.B1.LeanPcs.queriesFn i (levelWindows n i)) _ _ = F5
  have e5 : F5 ≤ 20 * (7 * 7) + 4000 * 7 + 5000 := by
    rw [← hF5]
    exact fr_le h _ _ _ (by rfl) (by omega)
  bound_ops
  split_ifs <;> (link_norm; link_omega)

/-! ## A level's phase -/

/-- **The bound on a level's phase, its part in the queries**: for each of the level's queries a
walked path, the cap's siblings at the cap's depth and above it, an opening rebuilt (and
`fullAccM` for each opening before it), a mark. -/
def phaseM (cW n i : ℕ) : ℕ :=
  levelQueries n i * LeanPcs.walkedM cW +
    levelQueries n i * (levelCapDepth n i * LeanPcs.capNodeM cW + LeanPcs.capTopM) +
    levelQueries n i * (LeanPcs.fullStepM + LeanPcs.fullAccM * levelQueries n i) +
    levelQueries n i * LeanPcs.markM cW

/-- **A level's phase has its queries' openings, each fitting the walk of the proof.** -/
theorem leanPcsPhaseR_fit {n i : ℕ} (hf : LevelFit n i)
    (T : CellTabs) (d : Dict) (L : MemoryImage κ) (ft : Option K) (queries tabs : E) :
    (leanPcsPhaseR T d L n i ft queries tabs).length = levelQueries n i ∧
      ∀ o ∈ leanPcsPhaseR T d L n i ft queries tabs, LeanPcs.OpeningFit o := by
  unfold leanPcsPhaseR
  dsimp only
  generalize siteWords d L ft T.leanPcsTreeWords (lvKind i * 4) 4 = tw
  have hfit := leanPcsWalkR_fit hf T d L tw queries tabs
  generalize leanPcsWalkR T d L n i tw queries tabs = ws at *
  have hcf := LeanPcs.withCapR_fit d L (tw.getD 0 0) (qw * levelWindows n i) (levelCapDepth n i) hfit
  generalize withCapR d L (tw.getD 0 0) (qw * levelWindows n i) (levelCapDepth n i) ws = ps at *
  have hff := LeanPcs.fullFromP_fit (depth := qw * levelWindows n i) (ws := ws) ps []
    (fun p hp ↦ (hcf p hp).1) (by simp)
  generalize fullFromP (qw * levelWindows n i) ws ps [] = full at *
  exact ⟨LeanPcs.queryMarksR_length d L _ queries _ 0,
    LeanPcs.queryMarksR_fit d L (full := full.toArray) (by simpa using hff) queries _ 0⟩

/-- **A level's phase of openings** off `lean_pcs_tree`'s frame: its four words, its walked paths, the
cap's siblings of each, the openings rebuilt, one a sampled query. -/
theorem leanPcsPhaseR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) {n i : ℕ}
    (hn : n ≤ 32)
    (hi : i ≤ 8) (hf : LevelFit n i) (ft : Option K) (queries tabs : E) :
    leanPcsPhaseRC.price T d L n i ft queries tabs ≤
      phaseM cW n i + 6 * cW + 496000 := by
  unfold phaseM
  have hq := hf.queries
  have hw4 := hf.windows4
  have hcap := hf.cap
  have hd := hf.depth
  have hk := lvKind_lt i
  have hqw : qw = 6 := rfl
  have e0 := LeanPcs.lvKind_price_le (i := i) (by omega)
  have e1 := levelWindows_price_le hn hi hf
  have e2 := levelCapDepth_price_le hn hi hf.depth
  have e3 := LeanPcs.levelQueries_price_le (n := n) (i := i) hn hi
  have hs : LeanPcs.siteWordM = 2800 := rfl
  have e4 := LeanPcs.siteWords_le h ft hT.leanPcsTreeWords (k := lvKind i * 4) (n := 4) (by omega)
  rw [leanPcsPhaseRC.price_eq]
  generalize siteWords d L ft T.leanPcsTreeWords (lvKind i * 4) 4 = tw
  have e5 := leanPcsWalkR_le h hT hn hi hf tw queries tabs
  have hl := length_leanPcsWalkR T d L n i tw queries tabs
  have hfit := leanPcsWalkR_fit hf T d L tw queries tabs
  generalize leanPcsWalkR T d L n i tw queries tabs = ws at *
  have hpd : qw * levelWindows n i + levelCapDepth n i ≤ 27 := by omega
  have hdep : qw * levelWindows n i ≤ 24 := by rw [hqw]; omega
  have e6 := LeanPcs.withCapR_le h (tw.getD 0 0) hpd ws hfit
  have hcl := LeanPcs.withCapR_length d L (tw.getD 0 0) (qw * levelWindows n i)
    (levelCapDepth n i) ws
  have hcf := LeanPcs.withCapR_fit d L (tw.getD 0 0) (qw * levelWindows n i) (levelCapDepth n i) hfit
  generalize withCapR d L (tw.getD 0 0) (qw * levelWindows n i) (levelCapDepth n i) ws = ps at *
  have e7 := LeanPcs.fullFromP_le hdep (ws := ws) (by omega) ps [] fun p hp ↦ (hcf p hp).1
  have hfl : (fullFromP (qw * levelWindows n i) ws ps []).length = ps.length := by
    rw [LeanPcs.fullFromP_length, List.length_nil, Nat.zero_add]
  generalize fullFromP (qw * levelWindows n i) ws ps [] = full at *
  have hm : Guest.B1.qMark + 512 ≤ 2 ^ 14 := by decide
  have e8 := LeanPcs.queryMarksR_le h full.toArray queries (levelQueries n i) 0 (by omega)
  rw [hl] at e6
  rw [List.length_nil, Nat.zero_add, hcl, hl] at e7
  rw [hfl, hcl, hl]
  bound_ops
  link_norm
  link_omega

/-! ## A level off `lean_pcs_open`'s words -/

theorem residualVars_price_le {n : ℕ} (hn : n ≤ 32) :
    Auto.LeanPcs.residualVars.c0.price n ≤ 300 := by
  rw [Auto.LeanPcs.residualVars.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- **The phase of a level of an opening proof** off `lean_pcs_open`'s words: the level's record and
shape cells, its `lean_pcs_level` call's frame (`lean_pcs_final`'s at the last level) and four words, its
`lean_pcs_tree` call's frame, then the phase. -/
theorem leanPcsLevelR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) {n i : ℕ}
    (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (hi : i < levelCount n) (ow : Array E) (tabs : E) :
    leanPcsLevelRC.price T d L n ow tabs i ≤ phaseM cW n i + 10 * cW + 1336000 := by
  have hf := levelFit h16 h32 hi
  have hc := (LeanPcs.levelCount_bounds h16 h32).2
  have hi8 : i ≤ 8 := by omega
  have hk := lvKind_lt i
  have hpf : Guest.B1.LeanPcs.leanPcsFold ≤ 8 := by decide
  have hpi : Guest.B1.LeanPcs.leanPcsFold * i ≤ 8 * 8 := Nat.mul_le_mul hpf hi8
  have hr : LeanPcs.residualVars n ≤ 5 := by unfold LeanPcs.residualVars; omega
  have e1 := levelRecPtr_price_le (ow.getD 0 0) hi8
  have e2 := levelShapePtr_price_le (ow.getD 1 0) hi8
  have e3 := LeanPcs.levelCount_price_le (n := n) (by omega)
  have e4 := levelFn_price_le (i := i) (by omega)
  have e5 := treeFn_price_le (i := i) (by omega)
  have e6 := LeanPcs.lvKind_price_le (i := i) (by omega)
  have e7 := treeShapeArgs_price_le h32 hi8 hf
  have e8 := residualVars_price_le h32
  have p1 := powSqE_le Protocol.Verifier.gen 10 (1 + Guest.B1.LeanPcs.leanPcsFold * i) (by omega) (by omega)
  have p2 := powSqE_le Protocol.Verifier.gen 3 (LeanPcs.residualVars n - 1) (by omega) (by omega)
  have hs : LeanPcs.siteWordM = 2800 := rfl
  rw [leanPcsLevelRC.price_eq]
  by_cases hlast : i + 1 < levelCount n
  · simp only [hlast, ↓reduceIte]
    generalize hA : frRC.price d (Guest.B1.LeanPcs.levelFn i) _ _ = A
    have eA : A ≤ 20 * (4 * 4) + 4000 * 4 + 5000 := by
      rw [← hA]
      exact fr_le h _ _ _ (by rfl) (by omega)
    generalize frR d (Guest.B1.LeanPcs.levelFn i) _ _ = fl
    generalize hS : siteWordsC.price d L fl T.leanPcsLevelWords _ 4 = S
    have eS : S ≤ 4 * (cW + LeanPcs.siteWordM) + 1500 := by
      rw [← hS]
      exact LeanPcs.siteWords_le h _ hT.leanPcsLevelWords (by omega)
    generalize siteWords d L fl T.leanPcsLevelWords (lvKind i * 4) 4 = lw
    generalize hB : frRC.price d (Guest.B1.LeanPcs.treeFn i) _ _ = B
    have eB : B ≤ 20 * (9 * 9) + 4000 * 9 + 5000 := by
      rw [← hB]
      exact fr_le h _ _ _ (by rfl) (by omega)
    generalize hC : leanPcsPhaseRC.price T d L n i _ _ tabs = C
    have eC : C ≤ phaseM cW n i + 6 * cW + 496000 := by
      rw [← hC]
      exact leanPcsPhaseR_le h hT h32 hi8 hf _ _ _
    split_ifs <;> (bound_ops; link_norm; link_omega)
  · simp only [hlast, ↓reduceIte]
    generalize hB : frRC.price d (Guest.B1.LeanPcs.treeFn i) _ _ = B
    have eB : B ≤ 20 * (9 * 9) + 4000 * 9 + 5000 := by
      rw [← hB]
      exact fr_le h _ _ _ (by rfl) (by omega)
    generalize hC : leanPcsPhaseRC.price T d L n i _ _ tabs = C
    have eC : C ≤ phaseM cW n i + 6 * cW + 496000 := by
      rw [← hC]
      exact leanPcsPhaseR_le h hT h32 hi8 hf _ _ _
    generalize hA : frRC.price d _ _ _ = A
    have eA : A ≤ 20 * (7 * 7) + 4000 * 7 + 5000 := by
      rw [← hA]
      exact fr_le h _ _ _ (by rfl) (by omega)
    generalize hS : siteWordsC.price d L _ T.leanPcsWords 13 4 = S
    have eS : S ≤ 4 * (cW + LeanPcs.siteWordM) + 1500 := by
      rw [← hS]
      exact LeanPcs.siteWords_le h _ hT.leanPcsWords (by omega)
    split_ifs <;> (bound_ops; link_norm; link_omega)

/-- A level's phase has its queries' openings, each fitting the walk of the proof. -/
theorem leanPcsLevelR_fit {n i : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (hi : i < levelCount n) (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (ow : Array E) (tabs : E) :
    (leanPcsLevelR T d L n ow tabs i).length = levelQueries n i ∧
      ∀ o ∈ leanPcsLevelR T d L n ow tabs i, LeanPcs.OpeningFit o := by
  have hf := levelFit h16 h32 hi
  unfold leanPcsLevelR
  dsimp only
  split <;> exact leanPcsPhaseR_fit hf T d L _ _ _

/-! ## An opening proof's levels -/

/-- The levels `i, i + 1, …`, `m` of them: each level's queries' openings, each fitting. -/
theorem leanPcsLevelsR_fit {n : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (T : CellTabs) (d : Dict) (L : MemoryImage κ) (ow : Array E) (tabs : E) :
    ∀ (m i : ℕ), i + m ≤ levelCount n →
      (leanPcsLevelsR T d L n ow tabs m i).map List.length = (List.range' i m).map (levelQueries n) ∧
        ∀ phase ∈ leanPcsLevelsR T d L n ow tabs m i, ∀ o ∈ phase, LeanPcs.OpeningFit o
  | 0, i, _ => ⟨rfl, by simp [leanPcsLevelsR]⟩
  | m + 1, i, hm => by
    obtain ⟨h1, h2⟩ := leanPcsLevelR_fit h16 h32 (show i < levelCount n by omega) T d L ow tabs
    obtain ⟨ih1, ih2⟩ := leanPcsLevelsR_fit h16 h32 T d L ow tabs m (i + 1) (by omega)
    rw [leanPcsLevelsR]
    refine ⟨by rw [List.map_cons, h1, ih1, List.range'_succ, List.map_cons], fun phase hp o ho ↦ ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h2 o ho
    · exact ih2 phase hp o ho

/-- The levels' parts in their queries, levels `i, i + 1, …`, `m` of them. -/
def leanPcsLevelsM (cW n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, i => phaseM cW n i + leanPcsLevelsM cW n m (i + 1)

/-- **The phases of the levels `i, i + 1, …` of an opening proof**, `m` of them. -/
theorem leanPcsLevelsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) {n : ℕ}
    (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (ow : Array E) (tabs : E) : ∀ (m i : ℕ), i + m ≤ levelCount n →
      Auto.LeanVM.Guest.DecodeR.leanPcsLevelsR.c0.price T d L n ow tabs m i ≤
        leanPcsLevelsM cW n m i + m * (10 * cW + 1336500) + 200
  | 0, i, hm => by
    have hc := (LeanPcs.levelCount_bounds h16 h32).2
    rw [Auto.LeanVM.Guest.DecodeR.leanPcsLevelsR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero, leanPcsLevelsM]
    link_norm
    link_omega
  | m + 1, i, hm => by
    have hc := (LeanPcs.levelCount_bounds h16 h32).2
    have ih := leanPcsLevelsR_le h hT h16 h32 ow tabs m (i + 1) (by omega)
    have e1 := leanPcsLevelR_le h hT h16 h32 (show i < levelCount n by omega) ow tabs
    rw [Auto.LeanVM.Guest.DecodeR.leanPcsLevelsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, leanPcsLevelsM]
    rw [Nat.succ_mul]
    bound_ops
    link_norm
    link_omega

/-- A query's part of an opening proof's price: a walked path, the cap's siblings at the deepest
cap, an opening rebuilt, a mark. -/
def perQM (cW : ℕ) : ℕ :=
  LeanPcs.walkedM cW + (leanPcsCapMin + Guest.B1.LeanPcs.leanPcsCaps) * LeanPcs.capNodeM cW + LeanPcs.capTopM +
    LeanPcs.fullStepM +
    LeanPcs.markM cW

/-- A level's part in its queries: `perQM` a query and `fullAccM` a pair of queries. -/
theorem phaseM_le {n i : ℕ} (hf : LevelFit n i) (cW : ℕ) :
    phaseM cW n i ≤ levelQueries n i * perQM cW +
      LeanPcs.fullAccM * (levelQueries n i * levelQueries n i) := by
  have h1 : levelCapDepth n i * LeanPcs.capNodeM cW ≤
      (leanPcsCapMin + Guest.B1.LeanPcs.leanPcsCaps) * LeanPcs.capNodeM cW :=
    Nat.mul_le_mul_right _ hf.capDepth.le
  have h2 := Nat.mul_le_mul_left (levelQueries n i) (Nat.add_le_add_right h1 LeanPcs.capTopM)
  have e : levelQueries n i * (LeanPcs.fullStepM + LeanPcs.fullAccM * levelQueries n i) =
      levelQueries n i * LeanPcs.fullStepM + LeanPcs.fullAccM * (levelQueries n i * levelQueries n i) := by
    ring
  have e2 : levelQueries n i * perQM cW = levelQueries n i * LeanPcs.walkedM cW +
      levelQueries n i * ((leanPcsCapMin + Guest.B1.LeanPcs.leanPcsCaps) * LeanPcs.capNodeM cW + LeanPcs.capTopM) +
      levelQueries n i * LeanPcs.fullStepM + levelQueries n i * LeanPcs.markM cW := by
    unfold perQM
    ring
  unfold phaseM
  rw [e, e2]
  omega

/-- The levels' parts: `perQM` a query and `fullAccM` a pair of queries of a level. -/
theorem leanPcsLevelsM_le {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (cW : ℕ) : ∀ (m i : ℕ),
    i + m ≤ levelCount n →
      leanPcsLevelsM cW n m i ≤ ((List.range' i m).map (levelQueries n)).sum * perQM cW +
        LeanPcs.fullAccM * ((List.range' i m).map fun j ↦ levelQueries n j * levelQueries n j).sum
  | 0, i, _ => by simp [leanPcsLevelsM]
  | m + 1, i, hm => by
    have ih := leanPcsLevelsM_le h16 h32 cW m (i + 1) (by omega)
    have e1 := phaseM_le (levelFit h16 h32 (show i < levelCount n by omega)) cW
    simp only [leanPcsLevelsM, List.range'_succ, List.map_cons, List.sum_cons]
    rw [Nat.add_mul, Nat.mul_add]
    omega

/-- The squares of the levels' numbers of queries, at most `100000`. -/
theorem openSquareCountCheck_all :
    LeanPcs.sizes.all (fun n ↦ decide (LeanPcs.openSquareCount n ≤ 100000)) = true := by
  decide +kernel

theorem openSquareCount_le {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    LeanPcs.openSquareCount n ≤ 100000 :=
  of_decide_eq_true (List.all_eq_true.mp openSquareCountCheck_all n (LeanPcs.mem_sizes h16 h32))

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
    ([LeanPcs.version.toUInt8, n.toUInt8] ++
        (LeanPcs.digestBytes root ++ LeanPcs.elementBytes ood) ++
      point.flatMap LeanPcs.elementBytes)
  have l1 : (root.toList.map Protocol.KeccakHash.wordBytes).flatten.length = 40 := by
    rw [← List.flatMap_def]
    exact LeanPcs.digestBytes_length root
  have l2 : (point.map LeanPcs.elementBytes).flatten.length = 24 * point.length := by
    rw [← List.flatMap_def]
    exact LeanPcs.length_flatMap_elementBytes point
  rw [l1, List.length_map, Vector.length_toList] at f1
  rw [l2, List.length_map] at f2
  rw [Vector.length_toList] at m1
  rw [Guest.DecodeR.length_toBytes] at r1 r2
  rw [LeanPcs.digestBytes_length] at a1
  simp only [List.length_append, List.length_cons, List.length_nil, LeanPcs.digestBytes_length,
    LeanPcs.elementBytes_length, LeanPcs.length_flatMap_elementBytes] at a2 a3 a4
  rw [claimBytesLC.price_eq]
  simp only [wordBytesOnto_price]
  bound_ops
  link_norm
  link_omega

/-! ## A claim and its opening proof -/

/-- **The bound on a claim with its opening proof**: `perQM` a query of at most `492`, `fullAccM` a
pair of queries of a level, the walk of the proof, and the frames, words and bytes around them. -/
def openingProofM (cW : ℕ) : ℕ :=
  492 * perQM cW + LeanPcs.fullAccM * 100000 + 348000000 + 250 * cW + 16500000

/-- **A claim with its opening proof** off its `lean_pcs_claim_opening_proof` call: the claim's and
`lean_pcs_open`'s frames and words, the commitment and the claim's bytes, the scalars, the levels'
phases, the walk of the proof. -/
theorem leanPcsOpeningProofR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (hl tabs : E) :
    leanPcsOpeningProofRC.price T d L hl tabs ≤ openingProofM cW := by
  have hs : LeanPcs.siteWordM = 2800 := rfl
  rw [leanPcsOpeningProofRC.price_eq]
  -- the claim's call: its frame and four words
  generalize hA : frRC.price d _ [hl, tabs] [] = A
  have eA : A ≤ 20 * (2 * 2) + 4000 * 2 + 5000 := by
    rw [← hA]
    exact fr_le h _ _ _ (by rfl) (by omega)
  generalize frR d _ [hl, tabs] [] = fc
  generalize hS1 : siteWordsC.price d L fc T.leanPcsWords 3 4 = S1
  have eS1 : S1 ≤ 4 * (cW + LeanPcs.siteWordM) + 1500 := by
    rw [← hS1]
    exact LeanPcs.siteWords_le h _ hT.leanPcsWords (by omega)
  generalize siteWords d L fc T.leanPcsWords 3 4 = cw
  -- the size
  have hlg := logGTR_lt d (cw.getD 0 0) (b := Guest.B1.LeanPcs.leanPcsNSizes) (by decide)
  have eL := logGTR_le h (cw.getD 0 0) (b := Guest.B1.LeanPcs.leanPcsNSizes) (by decide)
  have hmin : Guest.B1.LeanPcs.leanPcsMinVars = 16 := rfl
  have hsz : Guest.B1.LeanPcs.leanPcsNSizes = 17 := rfl
  generalize hn : Guest.B1.LeanPcs.leanPcsMinVars +
    logGTR d (cw.getD 0 0) Guest.B1.LeanPcs.leanPcsNSizes = n
  have h16 : 16 ≤ n := by omega
  have h32 : n ≤ 32 := by omega
  have hc := (LeanPcs.levelCount_bounds h16 h32).2
  -- `lean_pcs_open`'s call: its frame and six words
  generalize hB : frRC.price d _ [cw.getD 0 0, cw.getD 2 0, cw.getD 1 0, cw.getD 3 0, tabs] [] = B
  have eB : B ≤ 20 * (5 * 5) + 4000 * 5 + 5000 := by
    rw [← hB]
    exact fr_le h _ _ _ (by rfl) (by omega)
  generalize frR d _ [cw.getD 0 0, cw.getD 2 0, cw.getD 1 0, cw.getD 3 0, tabs] [] = fo
  generalize hS2 : siteWordsC.price d L fo T.leanPcsWords 7 6 = S2
  have eS2 : S2 ≤ 6 * (cW + LeanPcs.siteWordM) + 1500 := by
    rw [← hS2]
    exact LeanPcs.siteWords_le h _ hT.leanPcsWords (by omega)
  generalize siteWords d L fo T.leanPcsWords 7 6 = ow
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
  have e4 := LeanPcs.skOpen_price_le h16 h32
  have hlen := (LeanPcs.skOpen_fit h16 h32).len
  have e5 := skScalars_price_le (LeanPcs.skOpen n) (by omega)
  have hsc := LeanPcs.openScalars_le h16 h32
  have e6 := (wordsFromR_le h (LeanPcs.openScalars n) ((ow.getD 3 0).limb 0) (by omega)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right (cW + 600) hsc) 100)
  have e7 := LeanPcs.levelCount_price_le (n := n) (by omega)
  -- the levels' phases
  have e8 := leanPcsLevelsR_le h hT h16 h32 ow tabs (levelCount n) 0 (by omega)
  have e9 := leanPcsLevelsM_le h16 h32 cW (levelCount n) 0 (by omega)
  have hsum1 : ((List.range' 0 (levelCount n)).map (levelQueries n)).sum =
      LeanPcs.openQueryCount n := by
    rw [← List.range_eq_range']
    rfl
  have hsum2 : ((List.range' 0 (levelCount n)).map fun j ↦
      levelQueries n j * levelQueries n j).sum = LeanPcs.openSquareCount n := by
    rw [← List.range_eq_range']
    rfl
  rw [hsum1, hsum2] at e9
  have hq := Nat.mul_le_mul_right (perQM cW) (LeanPcs.openQueryCount_le h16 h32)
  have hsq := Nat.mul_le_mul_left LeanPcs.fullAccM (openSquareCount_le h16 h32)
  have hlv := Nat.mul_le_mul_right (10 * cW + 1336500) hc
  -- the walk of the proof
  obtain ⟨hlens, hofit⟩ := leanPcsLevelsR_fit h16 h32 T d L ow tabs (levelCount n) 0 (by omega)
  generalize leanPcsLevelsR T d L n ow tabs (levelCount n) 0 = os at *
  have hos : LeanPcs.OpeningsFit os := fun phase hp ↦ by
    refine ⟨?_, fun o ho ↦ hofit phase hp o ho⟩
    have hm : phase.length ∈ os.map List.length := List.mem_map.2 ⟨phase, hp, rfl⟩
    rw [hlens] at hm
    obtain ⟨j, hj, hj'⟩ := List.mem_map.1 hm
    have := (levelFit h16 h32 (show j < levelCount n by
      have := (List.mem_range'_1.1 hj).2
      omega)).queries
    omega
  have e10 := LeanPcs.proofOfReadK_price_le h16 h32 (digestAtLanesR d L (cw.getD 2 0))
    (wordsFromR d L ((ow.getD 3 0).limb 0) (LeanPcs.openScalars n)) os hos
  have hcount : LeanPcs.openCount os = LeanPcs.openQueryCount n := by
    unfold LeanPcs.openCount
    rw [hlens, hsum1]
  have hsquares : LeanPcs.openSquares os = LeanPcs.openSquareCount n := by
    have hm : (os.map fun phase ↦ phase.length * phase.length) =
        (os.map List.length).map fun x ↦ x * x := by
      rw [List.map_map]
      rfl
    unfold LeanPcs.openSquares
    rw [hm, hlens, List.map_map]
    exact hsum2
  rw [hcount, hsquares] at e10
  have hwalk := LeanPcs.openWalkBound_le h16 h32
  unfold LeanPcs.openWalkBound at hwalk
  unfold openingProofM
  bound_ops
  link_norm
  link_omega

/-! ## A statement's claims -/

/-- As many claims as asked. -/
theorem length_leanPcsOpeningProofsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (hl tabs : E) :
    ∀ (m c : ℕ), (leanPcsOpeningProofsR T d L hl tabs m c).length = m
  | 0, _ => rfl
  | m + 1, c => by rw [leanPcsOpeningProofsR, List.length_cons, length_leanPcsOpeningProofsR T d L hl tabs m (c + 1)]

/-- **The claims `c, c + 1, …` of a statement with their opening proofs**, `m` of them, each within
`openingProofM`. -/
theorem leanPcsOpeningProofsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (hl tabs : E) :
    ∀ (m c : ℕ), c + m ≤ 16 →
      Auto.LeanVM.Guest.DecodeR.leanPcsOpeningProofsR.c0.price T d L hl tabs m c ≤
        m * (openingProofM cW + 108000) + 200
  | 0, c, hm => by
    rw [Auto.LeanVM.Guest.DecodeR.leanPcsOpeningProofsR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | m + 1, c, hm => by
    have ih := leanPcsOpeningProofsR_le h hT hl tabs m (c + 1) (by omega)
    have e1 := hashPtr_price_le hl (c := c) (by omega)
    have e2 := leanPcsOpeningProofR_le h hT (Guest.B1.LeanPcs.hashPtr hl c) tabs
    rw [Auto.LeanVM.Guest.DecodeR.leanPcsOpeningProofsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    rw [Nat.succ_mul]
    bound_ops
    link_norm
    link_omega

/-- **The claims and opening proofs a `verify_lean_pcs_statement` call checked**, off its frame: its
three words, then each of its `k ≤ 16` claims within `openingProofM`. -/
theorem leanPcsWitR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (fo : Option K) :
    leanPcsWitRC.price T d L fo ≤
      (leanPcsWitR T d L fo).length * (openingProofM cW + 108000) + 3 * cW + 12000 := by
  have hs : LeanPcs.siteWordM = 2800 := rfl
  have e1 := LeanPcs.siteWords_le h fo hT.leanPcsWords (k := 0) (n := 3) (by omega)
  have hmax : Guest.B1.LeanPcs.leanPcsMaxClaims = 16 := rfl
  rw [leanPcsWitRC.price_eq]
  have hlen : (leanPcsWitR T d L fo).length =
      logGTR d ((siteWords d L fo T.leanPcsWords 0 3).getD 2 0) Guest.B1.LeanPcs.leanPcsMaxClaims + 1 := by
    unfold leanPcsWitR
    exact length_leanPcsOpeningProofsR T d L _ _ _ 0
  rw [hlen]
  generalize siteWords d L fo T.leanPcsWords 0 3 = vw
  have hlg := logGTR_lt d (vw.getD 2 0) (b := Guest.B1.LeanPcs.leanPcsMaxClaims) (by decide)
  have eL := logGTR_le h (vw.getD 2 0) (b := Guest.B1.LeanPcs.leanPcsMaxClaims) (by decide)
  have e2 := leanPcsOpeningProofsR_le h hT (vw.getD 0 0) (vw.getD 1 0)
    (logGTR d (vw.getD 2 0) Guest.B1.LeanPcs.leanPcsMaxClaims + 1) 0 (by omega)
  bound_ops
  link_norm
  link_omega

/-! ## The raw statement -/

/-- **The raw leanPCS statement's claims** off `main`'s frame, if `main` checks one: its slot, its
call's frame and what the call checked (`leanPcsWitR_le`). The slot's search (`cS`, a slot below
`2^40`), the window table (`cT`) and the count's logarithm (`cD`) are bounded by hypothesis. -/
theorem rawLeanPcsClaimsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    {tp : Array ℕ × Array ℕ}
    {cS cT cD : ℕ}
    (hslot : ∀ e, e < 2 ^ 64 → Auto.LeanVM.Guest.Fast.slotIn.c0.price tp.1 tp.2 e ≤ cS)
    (hslotv : ∀ e, Guest.Fast.slotIn tp.1 tp.2 e < 2 ^ 40)
    (htab : Auto.LeanVM.Guest.DecodeR.tabsR.c0.price T d L ≤ cT)
    (hdl : gLogRC.price d dl₀ pdl₀ (mw T d L (val% «main» "meta[8]")) ≤ cD)
    {base : ℕ} (hb : base < 2 ^ 64) :
    rawLeanPcsClaimsRC.price T d L dl₀ pdl₀ tp base ≤
      (rawLeanPcsClaimsR T d L dl₀ tp base).length * (openingProofM cW + 108000) +
        (3 * cS + cT + cD + 5 * cW + 1000000) := by
  have m1 := mw_le h hT.main (k := val% «main» "pc_table") (by omega)
  have m8 := mw_le h hT.main (k := val% «main» "meta[8]") (by omega)
  have es := hslot base hb
  have hsv := hslotv base
  have hmul : 6 * Guest.Fast.slotIn tp.1 tp.2 base < 2 ^ 43 := by omega
  have p1 := powSqE_le Protocol.Verifier.gen 43 (6 * Guest.Fast.slotIn tp.1 tp.2 base) hmul
    (by omega)
  have l8 := gLogR_lt d dl₀ (mw T d L (val% «main» "meta[8]"))
  have e8 := Ext.op_le_word (o := .equal) (a := gLogR d dl₀ (mw T d L (val% «main» "meta[8]")))
    (b := 1) (by omega) (by omega) (by decide)
  unfold rawLeanPcsClaimsR
  rw [rawLeanPcsClaimsRC.price_eq]
  generalize hA : frRC.price d _ _ _ = A
  have eA : A ≤ 20 * (2 * 2) + 4000 * 2 + 5000 := by
    rw [← hA]
    exact fr_le h _ _ _ (by rfl) (by omega)
  generalize frR d _ _ _ = fo
  have ew := leanPcsWitR_le h hT fo
  bound_ops
  generalize op .equal (gLogR d dl₀ (mw T d L (val% «main» "meta[8]"))) 1 = y at *
  generalize gLogR d dl₀ (mw T d L (val% «main» "meta[8]")) = g8 at *
  by_cases hg : g8 = 1
  · simp only [hg, ↓reduceIte]
    link_norm
    link_omega
  · simp only [hg, ↓reduceIte, List.length_nil]
    link_norm
    link_omega

end

end LeanVM.Ram.Price.Dec
