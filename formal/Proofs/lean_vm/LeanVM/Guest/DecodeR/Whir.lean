module

public import LeanVM.Guest.DecodeR.Cells
import LeanVM.ToMathlib.List
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# `verify_sub`'s child proof, off the sites

`vsPiR T W d L dl₀ fo` reads what `verify_sub` read of the child proof (`Read`: its scalars and each
opening's queries; `DecodeR.decoderBytes` writes the bytes) off its frame `fo`, the dictionary `d`
an argument (`Fast.vsPiOfA`, at the sites' cells): `verify_sub`'s words, the size and rate (their
selectors' exponents), the stream (the cursor's length by `cursorLenR`), then each level's
`level_queries` dispatch (`levelR`): its arguments and returns in `open_stacked`'s frame, its
callee's words, the loop's counts (`lqOdd`, `lqIters` of the level's queries), the `opening_queries` call's
frame, its first path's function's and its loop's (`oqItersR`), as many paths as the level's
queries, each path's record (`queryR`), its row (`rowOfWords`: a level-0 row in the frame of its
row's call, at the arm of its zero lanes; a deeper one in the loop's frame), then one
opening a sampled query: the first path at the query's position, with the cap's siblings off the
memory (`openingsR`).

The dispatches are the table's (`osCallsTab`); `osCalls_fns`: their callees are functions' indices,
so the frame map reads them at their own cells. **`vsPiR_eq`**: the reader is `Fast.vsPiOfN` of
the frame map's frame.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1 LeanVM.Guest.B1.Whir LeanVM.Guest.B1.VerifySub
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Guest.Located

@[expose] public section

variable {κ : ℕ}

/-! ## The reader -/

/-- A row's `K` words off its cells' words (`l0Row`, `oqRow`): both limbs of each. -/
def rowOfWords (row : List E) : List K := row.flatMap fun x ↦ [x.limb 0, x.limb 1]

/-- **A path's witness** (`oqQuery1W`): the position its record at `query` holds, its
row `row`, its path at the cells `sibC` of its frame `fo`. -/
def queryR (d : Dict) (L : MemoryImage κ) (pd : ℕ) (fo : Option K) (query : E) (row : List K)
    (sibC : List ℕ) : QW :=
  let sibs := (fwList d L fo sibC).toArray
  (kToNat ((wordR d L (query.limb 0 * addressOfIndex 0)).limb 0), row,
    (List.range pd).map fun l ↦ digestOfCells (sibs.getD (2 * l) 0) (sibs.getD (2 * l + 1) 0))

/-- The cells of a site's `n` keys from `k`. -/
def siteRun (a : Array ℕ) (k n : ℕ) : List ℕ := (List.range n).map fun j ↦ siteAt a (k + j)

/-- **The first path of level 0** off its function's frame `ff` (`oqFirstA`): its zero lanes,
the frame of its row's call, its record. -/
def oqOddR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (s : Oq) (sh : ℕ) (ff : Option K) : QW :=
  let w := (fwList d L ff (siteRun T.oqFnOdd (sh * 5) 5)).toArray
  let z := logGTR d (w.getD 0 0) 128
  let fr := frR d (level0RowFns.getD z 1) [w.getD 1 0, w.getD 2 0] [w.getD 3 0, w.getD 4 0]
  queryR d L s.pd ff (w.getD 2 0)
    ((rowOfWords (fwList d L fr (siteRun T.l0Row (z * 32) 32))).take (l0Lanes z))
    (siteRun T.oqFnSibs (sh * oqSibMax) (2 * s.pd))

/-- Position `q` of a loop iteration, its row `row` given, off the loop's frame `fl`. -/
def loopQueryR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (s : Oq) (sh q : ℕ)
    (fl : Option K) (row : List K) : QW :=
  queryR d L s.pd fl (fwR d L fl (siteAt T.oqLoopHeads (sh * 2 + q))) row
    (siteRun T.oqLoopSibs ((sh * 2 + q) * oqSibMax) (2 * s.pd))

/-- **A level-0 iteration's two positions** off the loop's frame `fl` (`oqIter1Z`): its zero
lanes, the frame of its rows' call. -/
def oqIter1R (T : CellTabs) (d : Dict) (L : MemoryImage κ) (s : Oq) (sh : ℕ) (fl : Option K) :
    List QW :=
  let w := (fwList d L fl (siteRun T.oqLoopL0 (sh * 8) 8)).toArray
  let z := logGTR d (w.getD 0 0) 128
  let fr := frR d (level0RowsFns.getD z 1) [w.getD 1 0, w.getD 2 0, w.getD 3 0]
    [w.getD 4 0, w.getD 5 0, w.getD 6 0, w.getD 7 0]
  [loopQueryR T d L s sh 0 fl
      ((rowOfWords (fwList d L fr (siteRun T.l0Rows ((z * 2 + 0) * 32) 32))).take (l0Lanes z)),
    loopQueryR T d L s sh 1 fl
      ((rowOfWords (fwList d L fr (siteRun T.l0Rows ((z * 2 + 1) * 32) 32))).take (l0Lanes z))]

/-- **A deeper iteration's position** off the loop's frame `fl`, its row in that frame. -/
def oqIterDR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (s : Oq) (sh : ℕ) (fl : Option K) :
    List QW :=
  [loopQueryR T d L s sh 0 fl
    (rowOfWords (fwList d L fl (siteRun T.oqLoopRows (sh * oqRowMax) s.ncells)))]

/-- **The loop's iterations from the frame at `x`**, `n` of them (`oqItersFrom`): the frame of the
loop's call `x :: la`, its positions, then the next at `x·g`. -/
def oqItersR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (c : OsCall) (s : Oq)
    (la : List E) : ℕ → E → List QW
  | 0, _ => []
  | n + 1, x =>
    (if s.base = 1 then oqIter1R T d L s c.sh (frR d c.loop (x :: la) [])
      else oqIterDR T d L s c.sh (frR d c.loop (x :: la) [])) ++
      oqItersR T d L c s la n (x * gen)

/-- The cap's siblings of its leaf `p`, levels `j, j + 1, …`, `n` of them (`capSibsOf`). -/
def capSibsR (d : Dict) (L : MemoryImage κ) (cap : E) (D p : ℕ) : ℕ → ℕ → List Digest256
  | 0, _ => []
  | n + 1, j =>
    digestOfCells (wordR d L (cap.limb 0 * addressOfIndex (2 * capSib D p j)))
      (wordR d L (cap.limb 0 * addressOfIndex (2 * capSib D p j + 1))) ::
      capSibsR d L cap D p n (j + 1)

/-- A path's opening, the cap's siblings off the memory (`toOpening`). -/
def openingR (d : Dict) (L : MemoryImage κ) (cap : E) (cd depth : ℕ) (w : QW) : Opening :=
  ⟨w.1, w.2.1, w.2.2 ++ capSibsR d L cap cd (w.1 / 2 ^ (depth - cd)) cd 0⟩

/-- **The sampled queries' openings** from query `j` on, `n` of them (`levelOsOf`): each's
position off its cell at `qs·g^j`, the first path of `ws` at it. -/
def openingsR (d : Dict) (L : MemoryImage κ) (cap : E) (cd depth : ℕ) (ws : List QW) (qs : E) :
    ℕ → ℕ → List Opening
  | 0, _ => []
  | n + 1, j =>
    openingR d L cap cd depth
        (osOpenedAt ws (kToNat ((wordR d L (qs.limb 0 * addressOfIndex j)).limb 0))) ::
      openingsR d L cap cd depth ws qs n (j + 1)

/-- **A level's paths** (`oqsOfA`) off `opening_queries`' frame `fq`: the first
position's off its function's frame when `odd = 1`, then the loop's `N` iterations'. -/
def openedR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (c : OsCall) (fq : Option K)
    (odd N : ℕ) : List QW :=
  let s := (oqShapeAt c.sh).oq
  (if odd = 1 then
      [oqOddR T d L s c.sh (frR d c.first (fwList d L fq (siteRun T.oqFnFirst (c.sh * 8) 8)) [])]
    else []) ++
    oqItersR T d L c s (fwList d L fq (siteRun T.oqFnArgs (c.sh * 9) 9)) N 1

/-- **A level's openings** (`levelOsA`), from its dispatch `c`, key `q` of the sites, in
`open_stacked`'s frame `fr`. -/
def levelR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fr : Option K)
    (q : ℕ) (c : OsCall) : List Opening :=
  let A := (fwList d L fr (siteRun T.osCallWords (q * 9) 6)).toArray
  let vq := frR d c.lq A.toList (fwList d L fr (siteRun T.osCallWords (q * 9 + 6) 3))
  let lw := (fwList d L vq (siteRun T.lqWords (q * 10) 10)).toArray
  let fq := frR d c.fn [lw.getD 0 0, lw.getD 1 0, lw.getD 2 0, lw.getD 3 0, lw.getD 4 0,
    lw.getD 5 0, lw.getD 6 0, lw.getD 7 0, lw.getD 8 0] []
  openingsR d L (lw.getD 9 0) c.cd c.depth
    (openedR T d L c fq (lqOdd c.queries c.base) (lqIters c.queries c.base))
    (A.getD 3 0) c.queries 0

/-- The levels' openings, dispatches `ci, ci + 1, …` of entry `j`. -/
def levelsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fr : Option K)
    (j : ℕ) : ℕ → List OsCall → List (List Opening)
  | _, [] => []
  | ci, c :: cs =>
    levelR T d L fr (j * osMaxCalls + ci) c :: levelsR T d L fr j (ci + 1) cs

/-- **What `verify_sub` read of the child proof, off its frame `fo`** (`vsPiOfA`). -/
def vsPiR (T : CellTabs) (W : WhirTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    (fo : Option K) : Read :=
  let vw := (fwList d L fo (siteList T.verifySubWords 18)).toArray
  -- `ligNSizes` and `ligNRates` written out: the decoder is compiled from this body (`vsPiR_eq` ties them)
  let m := logGTR d (vw.getD 0 0) 13
  let j := logGTR d (vw.getD 1 0) 4 * 13 + m
  let fr := frR d (openStackedIdx m) ((List.range 9).map fun t ↦ vw.getD (4 + t) 0)
    ((List.range 5).map fun t ↦ vw.getD (13 + t) 0)
  ⟨wordsFromR d L ((vw.getD 2 0).limb 0) (cursorLenR d dl₀ (vw.getD 2 0) (vw.getD 3 0)) ++
      wordsFromR d L ((fwR d L fr (siteAt T.osWord9 m)).limb 0) (W.words.getD j 0),
    levelsR T d L fr j 0 (W.calls.getD j [])⟩

/-! ## The tables' facts -/

theorem openStacked_canon : ∀ m < ligNSizes, canonIndex (openStackedIdx m) = openStackedIdx m := by
  decide

/-- **The dispatches' callees are functions' indices.** -/
theorem osCalls_fns : (osCallsTab.flatten.all fun c ↦
    isFunctionIndex c.lq && isFunctionIndex c.fn && isFunctionIndex c.loop) = true := by
  decide +kernel

/-- **A dispatch's first path's function is a function's index.** -/
theorem osCalls_firstFn : (osCallsTab.flatten.all fun c ↦ isFunctionIndex c.first) = true := by
  decide +kernel

theorem osCalls_lens : osCallsTab.length = ligNSizes * ligNRates ∧
    (osCallsTab.all fun l ↦ decide (l.length ≤ osMaxCalls)) = true := by
  decide +kernel

theorem canon_of_isFunctionIndex {j : ℕ} (h : isFunctionIndex j = true) : canonIndex j = j := by
  rw [canonIndex, ite_eq_left h]

/-- What the sites need of a dispatch of the table. -/
structure CallOk (c : OsCall) : Prop where
  args : c.args.length = 6
  rets : c.rets.length = 3
  sh : c.sh < nShapes
  fn : c.fn = (oqRep c.sh).fn
  loop : c.loop = (oqRep c.sh).loop
  rows : (oqS c.sh).I ≤ oqRowMax
  cells : (oqS c.sh).ncells ≤ oqRowMax
  sibs : 2 * (oqS c.sh).pd ≤ oqSibMax
  canonLq : canonIndex c.lq = c.lq
  canonFn : canonIndex c.fn = c.fn
  canonLoop : canonIndex c.loop = c.loop
  base : c.base = (oqS c.sh).base
  first : c.first = (oqRep c.sh).first
  canonFirst : canonIndex c.first = c.first

theorem callOk {c : OsCall} (hc : c ∈ osCallsTab.flatten) : CallOk c := by
  have h1 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp osCalls_fit).1 c hc
  have h2 := List.all_eq_true.mp osCalls_fns c hc
  have h3 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp osCalls_fit).2 c.sh
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h1 h2
  obtain ⟨ha, hr, hs, hf, hl⟩ := h1
  have h3 := h3 (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  have h4 := List.all_eq_true.mp osCalls_first c hc
  have h5 := List.all_eq_true.mp osCalls_firstFn c hc
  simp only [Bool.and_eq_true, beq_iff_eq] at h4
  exact ⟨ha, hr, hs, hf, hl, h3.1.1, h3.1.2, h3.2, canon_of_isFunctionIndex h2.1,
    canon_of_isFunctionIndex h2.2.1, canon_of_isFunctionIndex h2.2.2, h4.1, h4.2,
    canon_of_isFunctionIndex h5⟩

/-! ## A path -/

theorem siteRun_map {a : Array ℕ} {k n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, siteAt a (k + j) = f j) :
    siteRun a k n = (List.range n).map f :=
  List.map_congr_left fun j hj ↦ h j (List.mem_range.1 hj)

/-- **A path's witness off the sites is `oqQuery1W`'s**, its path at the function
`f`'s cells. -/
theorem queryR_eq (d : Dict) (L : MemoryImage κ) {σ : Val} {fo : Option K}
    {f : ℕ} (hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf f v)) (s : Oq) (query : E)
    (row : List K) (A : ℕ) {sibC : List ℕ}
    (hs : sibC = (List.range (2 * s.pd)).map fun j ↦ cellOf f (A + oqSibVal j)) :
    queryR d L s.pd fo query row sibC = oqQuery1W s (rdR d L) query row A σ := by
  subst hs
  unfold queryR oqQuery1W
  dsimp only
  rw [fwList_map]
  simp only [← hσ]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  unfold oqSibsOf
  refine List.map_congr_left fun l hl ↦ ?_
  have := List.mem_range.1 hl
  have e1 : A + oqSibVal (2 * l) = oqSib A l := by unfold oqSibVal oqSib; omega
  have e2 : A + oqSibVal (2 * l + 1) = oqSib A l + 1 := by unfold oqSibVal oqSib; omega
  rw [getD_toArray_map_range _ _ (by omega), getD_toArray_map_range _ _ (by omega), e1, e2]

/-- **A level-0 row off the sites is `l0Row`**: the first `64 - z` words of its `32` cells at the
function `f`'s cells, of which the leaf's `l0N z` come first. -/
theorem l0RowOfWords_eq (d : Dict) (L : MemoryImage κ) {σ : Val} {fr : Option K} {f : ℕ}
    (hσ : ∀ v, σ (.n v) = fwR d L fr (cellOf f v)) (z b : ℕ) {rowC : List ℕ}
    (hr : rowC = (List.range 32).map fun j ↦ cellOf f (b + j)) :
    (rowOfWords (fwList d L fr rowC)).take (l0Lanes z) = l0Row z b σ := by
  subst hr
  have hN : l0N z ≤ 32 := by unfold l0N l0Lanes; omega
  have hL : l0Lanes z ≤ 2 * l0N z := by unfold l0N; omega
  have hlen := length_l0Limbs z b σ
  unfold rowOfWords l0Row
  rw [fwList_map, List.flatMap_map]
  simp only [← hσ]
  rw [show (32 : ℕ) = l0N z + (32 - l0N z) by omega, List.range_add, List.flatMap_append]
  unfold l0Limbs at hlen ⊢
  exact List.take_append_of_le_length (by omega)

/-- A deeper level's row off the sites is `oqRow`. -/
theorem rowOfWords_eq (d : Dict) (L : MemoryImage κ) {σ : Val} {fo : Option K} {f : ℕ}
    (hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf f v)) {s : Oq} (b : ℕ)
    {rowC : List ℕ} (hr : rowC = (List.range s.ncells).map fun j ↦ cellOf f (b + j)) :
    rowOfWords (fwList d L fo rowC) = oqRow s b σ := by
  subst hr
  unfold rowOfWords oqRow
  rw [fwList_map, List.flatMap_map]
  simp only [← hσ]

/-! ## The first path -/

theorem l0Row_run {z : ℕ} (hz : z < 128) :
    siteRun cellTabs.l0Row (z * 32) 32 =
      (List.range 32).map fun j ↦ cellOf (level0RowFns.getD z 1) (l0B + j) :=
  siteRun_map fun _ hj ↦ l0Row_at hz hj

theorem l0Rows_run {z : ℕ} (hz : z < 128) {q : ℕ} (hq : q < 2) :
    siteRun cellTabs.l0Rows ((z * 2 + q) * 32) 32 =
      (List.range 32).map fun j ↦ cellOf (level0RowsFns.getD z 1) (l0Base z q + j) :=
  siteRun_map fun _ hj ↦ l0Rows_at hz hq hj

/-- **The first path off the sites is `oqFirstA`'s**, its function's frame read at the
callee's cells. -/
theorem oqOddR_eq (d : Dict) (hl : Lanes256 d) (L : MemoryImage κ) {c : OsCall} (hc : CallOk c)
    (args rets : List E) :
    oqOddR cellTabs d L (oqS c.sh) c.sh (frR d c.first args rets) =
      Fast.oqFirstA (oqS c.sh) gLanes (rdR d L) (framesR d L)
        (framesR d L c.first args rets) := by
  have hσq : ∀ v, framesR d L c.first args rets (.n v) =
      fwR d L (frR d c.first args rets) (cellOf c.first v) :=
    fun v ↦ by rw [framesR_n, hc.canonFirst]
  have hw : ∀ t < 5,
      ((fwList d L (frR d c.first args rets) (siteRun cellTabs.oqFnOdd (c.sh * 5) 5)).toArray).getD
        t 0 = framesR d L c.first args rets (.n (oqOddVals.getD t 0)) := fun t ht ↦ by
    rw [siteRun, fwList_map, getD_toArray_map_range _ _ ht, oqFnOdd_at hc.sh ht, ← hc.first,
      hσq]
  unfold oqOddR Fast.oqFirstA Fast.oqFirstZ
  dsimp only
  rw [hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega), hw 4 (by omega),
    hl.logGTR_eq (b := 128) (by omega)]
  simp only [oqOddVals, List.getD_cons_zero, List.getD_cons_succ]
  generalize hg : logGTWith gLanes _ 128 = z
  have hz : z < 128 := hg ▸ logGTWith_lt gLanes _ (by omega)
  rw [l0RowOfWords_eq d L (σ := framesR d L (level0RowFns.getD z 1) _ _)
    (fun v ↦ by rw [framesR_n, canon_level0Row]) z l0B (l0Row_run hz)]
  exact queryR_eq d L hσq (oqS c.sh) _ _ oqAf (siteRun_map fun j hj ↦ by
    rw [oqFnSibs_at hc.sh (by have := hc.sibs; omega), ← hc.first])

/-! ## The loop -/

theorem loopQueryR_eq (d : Dict) (L : MemoryImage κ) {c : OsCall}
    (hc : CallOk c) (la : List E) (x : E) {q : ℕ} (hq : q < 2) (row : List K) (A : ℕ)
    (hA : (oqQ (oqS c.sh) q).2 = A) :
    loopQueryR cellTabs d L (oqS c.sh) c.sh q (frR d c.loop (x :: la) []) row =
      oqQuery1W (oqS c.sh) (rdR d L)
        (framesR d L c.loop (x :: la) [] (.n (oqQ (oqS c.sh) q).1)) row A
        (framesR d L c.loop (x :: la) []) := by
  have hσ : ∀ v, framesR d L c.loop (x :: la) [] (.n v) =
      fwR d L (frR d c.loop (x :: la) []) (cellOf c.loop v) :=
    fun v ↦ by rw [framesR_n, hc.canonLoop]
  unfold loopQueryR
  rw [oqLoopHeads_at hc.sh hq, ← hc.loop, ← hσ]
  exact queryR_eq d L hσ _ _ _ A (siteRun_map fun j hj ↦ by
    rw [oqLoopSibs_at hc.sh hq (by have := hc.sibs; omega), ← hc.loop, hA])

/-- A level-0 iteration's positions off the sites are `oqIterA`'s. -/
theorem oqIter1R_eq (d : Dict) (hl : Lanes256 d) (L : MemoryImage κ) {c : OsCall}
    (hc : CallOk c) (hb : (oqS c.sh).base = 1) (la : List E) (x : E) :
    oqIter1R cellTabs d L (oqS c.sh) c.sh (frR d c.loop (x :: la) []) =
      oqIterA (oqS c.sh) gLanes (rdR d L) (framesR d L)
        (framesR d L c.loop (x :: la) []) := by
  have hσ : ∀ v, framesR d L c.loop (x :: la) [] (.n v) =
      fwR d L (frR d c.loop (x :: la) []) (cellOf c.loop v) :=
    fun v ↦ by rw [framesR_n, hc.canonLoop]
  have hw : ∀ t < 8,
      ((fwList d L (frR d c.loop (x :: la) []) (siteRun cellTabs.oqLoopL0 (c.sh * 8) 8)).toArray).getD
        t 0 = framesR d L c.loop (x :: la) [] (.n (oqL0Vals.getD t 0)) := fun t ht ↦ by
    rw [siteRun, fwList_map, getD_toArray_map_range _ _ ht, oqLoopL0_at hc.sh ht, ← hc.loop, hσ]
  have hq0 : oqQ (oqS c.sh) 0 = (18, oqAa) := by simp [oqQ, hb]
  have hq1 : oqQ (oqS c.sh) 1 = (24, oqAb (oqS c.sh)) := by simp [oqQ, hb]
  unfold oqIter1R oqIterA oqIter1Z oqIter1At
  dsimp only
  rw [ite_eq_left hb, hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega),
    hw 4 (by omega), hw 5 (by omega), hw 6 (by omega), hw 7 (by omega),
    hl.logGTR_eq (b := 128) (by omega)]
  simp only [oqL0Vals, List.getD_cons_zero, List.getD_cons_succ]
  generalize hg : logGTWith gLanes _ 128 = z
  have hz : z < 128 := hg ▸ logGTWith_lt gLanes _ (by omega)
  have hfr : ∀ a r v, framesR d L (level0RowsFns.getD z 1) a r (.n v) =
      fwR d L (frR d (level0RowsFns.getD z 1) a r) (cellOf (level0RowsFns.getD z 1) v) :=
    fun a r v ↦ by rw [framesR_n, canon_level0Rows]
  rw [l0RowOfWords_eq d L (hfr _ _) z (l0Base z 0) (l0Rows_run hz (by omega)),
    l0RowOfWords_eq d L (hfr _ _) z (l0Base z 1) (l0Rows_run hz (by omega)),
    loopQueryR_eq d L hc la x (by omega) _ oqAa (by rw [hq0]),
    loopQueryR_eq d L hc la x (by omega) _ (oqAb (oqS c.sh)) (by rw [hq1]), hq0, hq1]
  rfl

/-- A deeper iteration's position off the sites is `oqIterA`'s. -/
theorem oqIterDR_eq (d : Dict) (L : MemoryImage κ) {c : OsCall}
    (hc : CallOk c) (hb : ¬(oqS c.sh).base = 1) (la : List E) (x : E) :
    oqIterDR cellTabs d L (oqS c.sh) c.sh (frR d c.loop (x :: la) []) =
      oqIterA (oqS c.sh) gLanes (rdR d L) (framesR d L)
        (framesR d L c.loop (x :: la) []) := by
  have hσ : ∀ v, framesR d L c.loop (x :: la) [] (.n v) =
      fwR d L (frR d c.loop (x :: la) []) (cellOf c.loop v) :=
    fun v ↦ by rw [framesR_n, hc.canonLoop]
  have hq0 : oqQ (oqS c.sh) 0 = (16, oqA0 (oqS c.sh)) := by simp [oqQ, hb]
  unfold oqIterDR oqIterA oqQueryW
  rw [ite_eq_right hb, loopQueryR_eq d L hc la x (by omega) _ (oqA0 (oqS c.sh)) (by rw [hq0]),
    hq0, rowOfWords_eq d L hσ oqB0 (siteRun_map fun j hj ↦ by
      rw [oqLoopRows_at hc.sh (by have := hc.cells; omega), ← hc.loop])]
  rfl

theorem oqItersR_eq (d : Dict) (hl : Lanes256 d) (L : MemoryImage κ) {c : OsCall}
    (hc : CallOk c) (la : List E) :
    ∀ n x, oqItersR cellTabs d L c (oqS c.sh) la n x =
      oqItersFrom (oqS c.sh) gLanes c.loop (rdR d L) (framesR d L) la n x
  | 0, _ => rfl
  | n + 1, x => by
    rw [oqItersR, oqItersFrom, oqItersR_eq d hl L hc la n (x * gen)]
    refine congrArg
      (· ++ oqItersFrom (oqS c.sh) gLanes c.loop (rdR d L) (framesR d L) la n (x * gen)) ?_
    split
    · next hb => exact oqIter1R_eq d hl L hc hb la x
    · next hb => exact oqIterDR_eq d L hc hb la x

/-! ## The cap and the openings -/

theorem capSibsR_eq (d : Dict) (L : MemoryImage κ) (cap : E) (D p : ℕ) :
    ∀ n j, capSibsR d L cap D p n j = (List.range' j n).map fun j ↦
      digestOfCells (memRead (rdR d L) cap (2 * capSib D p j))
        (memRead (rdR d L) cap (2 * capSib D p j + 1))
  | 0, _ => rfl
  | n + 1, j => by
    rw [capSibsR, capSibsR_eq d L cap D p n (j + 1), List.range'_succ, List.map_cons]
    rfl

theorem openingR_eq (d : Dict) (L : MemoryImage κ) (cap : E) (cd depth : ℕ) (w : QW) :
    openingR d L cap cd depth w = toOpening (rdR d L) cap cd depth w := by
  rw [openingR, toOpening, capSibsOf, capSibsR_eq, ← List.range_eq_range']

/-- The sampled queries' openings off the memory are `levelOsOf`'s. -/
theorem openingsR_eq (d : Dict) (L : MemoryImage κ) (cap : E) (cd depth : ℕ) (ws : List QW)
    (qs : E) : ∀ n j, openingsR d L cap cd depth ws qs n j =
      (List.range' j n).map fun j ↦
        toOpening (rdR d L) cap cd depth (osOpenedAt ws (osQPos (rdR d L) qs j))
  | 0, _ => rfl
  | n + 1, j => by
    rw [openingsR, openingsR_eq d L cap cd depth ws qs n (j + 1), List.range'_succ, List.map_cons,
      openingR_eq]
    rfl

/-! ## A level -/

theorem osCallAt_mem {j ci : ℕ} (h : ci < (osCallsTab.getD j []).length) :
    osCallAt j ci ∈ osCallsTab.flatten := by
  have hj : j < osCallsTab.length := by
    by_contra hj
    rw [List.getD_eq_default _ _ (by omega)] at h
    exact absurd h (by simp)
  rw [osCallAt, getN_eq, getN_eq, List.getD_eq_getElem _ _ h]
  refine List.mem_flatten.mpr ⟨_, ?_, List.getElem_mem h⟩
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

theorem osCalls_le {j : ℕ} : (osCallsTab.getD j []).length ≤ osMaxCalls := by
  by_cases hj : j < osCallsTab.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact of_decide_eq_true (List.all_eq_true.mp osCalls_lens.2 _ (List.getElem_mem hj))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

/-- **`opening_queries`' paths off the sites are `oqsOfA`'s**, its frame read at the
callee's cells. -/
theorem openedR_eq (d : Dict) (hl : Lanes256 d) (L : MemoryImage κ) {c : OsCall} (hc : CallOk c)
    (args rets : List E) (odd N : ℕ) :
    openedR cellTabs d L c (frR d c.fn args rets) odd N =
      oqsOfA (oqShapeAt c.sh).oq gLanes odd c.first c.loop N (rdR d L)
        (framesR d L c.fn args rets) (framesR d L) := by
  have hσq : ∀ v, framesR d L c.fn args rets (.n v) =
      fwR d L (frR d c.fn args rets) (cellOf c.fn v) :=
    fun v ↦ by rw [framesR_n, hc.canonFn]
  have hla : fwList d L (frR d c.fn args rets) (siteRun cellTabs.oqFnArgs (c.sh * 9) 9) =
      oqLoopArgs (oqS c.sh) (framesR d L c.fn args rets) := by
    rw [siteRun_map (f := fun t ↦ cellOf c.fn (oqArgVal (oqS c.sh) t))
      fun t ht ↦ by rw [oqFnArgs_at hc.sh ht, ← hc.fn], fwList_map]
    simp only [← hσq, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append]
    rfl
  have hfa : fwList d L (frR d c.fn args rets) (siteRun cellTabs.oqFnFirst (c.sh * 8) 8) =
      oqFirstArgs (framesR d L c.fn args rets) := by
    rw [siteRun_map (f := fun t ↦ cellOf c.fn (oqFirstVals.getD t 0))
      fun t ht ↦ by rw [oqFnFirst_at hc.sh ht, ← hc.fn], fwList_map]
    simp only [← hσq, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append]
    rfl
  unfold openedR oqsOfA
  dsimp only
  rw [show (oqShapeAt c.sh).oq = oqS c.sh from rfl, hla, hfa, oqItersR_eq d hl L hc]
  rw [oqOddR_eq d hl L hc]

section Level

variable (d : Dict) (hl : Lanes256 d) (L : MemoryImage κ) {j ci : ℕ} {fr : Option K} {frV : Val}
include hl

/-- **A level's openings off the sites are `levelOsA`'s**, `open_stacked`'s frame `frV` read at
`open_stacked__L{j % ligNSizes}`'s cells. -/
theorem levelR_eq (hci : ci < (osCallsTab.getD j []).length)
    (hfr : ∀ v, frV (.n v) = fwR d L fr (cellOf (openStackedIdx (j % ligNSizes)) v)) :
    levelR cellTabs d L fr (j * osMaxCalls + ci) (osCallAt j ci) =
      levelOsA gLanes (rdR d L) frV (framesR d L) (osCallAt j ci) := by
  have hc := callOk (osCallAt_mem hci)
  have hj : j < osCallsTab.length := by
    by_contra hj
    rw [List.getD_eq_default _ _ (by omega)] at hci
    exact absurd hci (by simp)
  have hM : ci < osMaxCalls := hci.trans_le osCalls_le
  have hargs : fwList d L fr (siteRun cellTabs.osCallWords ((j * osMaxCalls + ci) * 9) 6) =
      (osCallAt j ci).args.map fun k ↦ frV (.n k) := by
    have hrun : siteRun cellTabs.osCallWords ((j * osMaxCalls + ci) * 9) 6 = (List.range 6).map
        fun t ↦ cellOf (openStackedIdx (j % ligNSizes)) ((osCallAt j ci).args.getD t 0) :=
      siteRun_map fun t ht ↦ by
        rw [osCallWords_at hj hM (by omega), osWord, ite_eq_left ht, getN_eq]
    rw [hrun, fwList_map, ← List.map_range_getD (osCallAt j ci).args 0 (fun k ↦ frV (.n k)),
      hc.args]
    exact List.map_congr_left fun t _ ↦ (hfr _).symm
  have hrets : fwList d L fr (siteRun cellTabs.osCallWords ((j * osMaxCalls + ci) * 9 + 6) 3) =
      (osCallAt j ci).rets.map fun k ↦ frV (.n k) := by
    have hrun : siteRun cellTabs.osCallWords ((j * osMaxCalls + ci) * 9 + 6) 3 = (List.range 3).map
        fun t ↦ cellOf (openStackedIdx (j % ligNSizes)) ((osCallAt j ci).rets.getD t 0) :=
      siteRun_map fun t ht ↦ by
        rw [show (j * osMaxCalls + ci) * 9 + 6 + t = (j * osMaxCalls + ci) * 9 + (6 + t) by omega,
          osCallWords_at hj hM (by omega), osWord, ite_eq_right (by omega),
          show 6 + t - 6 = t by omega, getN_eq]
    rw [hrun, fwList_map, ← List.map_range_getD (osCallAt j ci).rets 0 (fun k ↦ frV (.n k)),
      hc.rets]
    exact List.map_congr_left fun t _ ↦ (hfr _).symm
  generalize hVq' : framesR d L (osCallAt j ci).lq ((osCallAt j ci).args.map fun k ↦ frV (.n k))
    ((osCallAt j ci).rets.map fun k ↦ frV (.n k)) = Vq
  generalize hvq : frR d (osCallAt j ci).lq ((osCallAt j ci).args.map fun k ↦ frV (.n k))
    ((osCallAt j ci).rets.map fun k ↦ frV (.n k)) = vq
  have hVq : ∀ v, Vq (.n v) = fwR d L vq (cellOf (osCallAt j ci).lq v) := fun v ↦ by
    rw [← hVq', ← hvq, framesR_n, hc.canonLq]
  have hlw : ∀ t < 10,
      ((fwList d L vq (siteRun cellTabs.lqWords ((j * osMaxCalls + ci) * 10) 10)).toArray).getD t 0 =
      Vq (.n ((lqVals (osCallAt j ci)).getD t 0)) := fun t ht ↦ by
    rw [siteRun, fwList_map, getD_toArray_map_range _ _ ht, lqWords_at hj hM ht, hVq]
  unfold levelR levelOsA levelOsF levelOsQ levelOsAt levelOsOf OsCall.shape lqArgsOf
  dsimp only
  rw [hargs, hrets, hvq, hlw 0 (by omega), hlw 1 (by omega), hlw 2 (by omega), hlw 3 (by omega),
    hlw 4 (by omega), hlw 5 (by omega), hlw 6 (by omega), hlw 7 (by omega), hlw 8 (by omega),
    hlw 9 (by omega), hVq']
  simp only [List.getD_toArray, lqVals, lqOqArgsV, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
  rw [openedR_eq d hl L hc, openingsR_eq, ← List.range_eq_range']
  rfl

end Level

/-- The levels' openings off the sites are `levelOsA`'s, dispatch by dispatch. -/
theorem levelsR_eq (d : Dict) (hl : Lanes256 d) (L : MemoryImage κ) {j : ℕ} {fr : Option K}
    {frV : Val}
    (hfr : ∀ v, frV (.n v) = fwR d L fr (cellOf (openStackedIdx (j % ligNSizes)) v)) :
    ∀ (ci : ℕ) (cs : List OsCall), cs = (osCallsTab.getD j []).drop ci →
      levelsR cellTabs d L fr j ci cs =
        cs.map (levelOsA gLanes (rdR d L) frV (framesR d L))
  | _, [], _ => rfl
  | ci, c :: cs, h => by
    have hlt : ci < (osCallsTab.getD j []).length := by
      by_contra hn
      rw [List.drop_eq_nil_of_le (by omega)] at h
      exact absurd h (by simp)
    rw [List.drop_eq_getElem_cons hlt] at h
    obtain ⟨rfl, hcs⟩ := List.cons.inj h
    have hc : osCallAt j ci = (osCallsTab.getD j [])[ci] := by
      rw [osCallAt, getN_eq, getN_eq, List.getD_eq_getElem]
    rw [levelsR, List.map_cons, ← hc, levelR_eq d hl L hlt hfr,
      levelsR_eq d hl L hfr (ci + 1) cs hcs]

/-! ## The child proof -/

theorem vsWords_vals : vsWords.getD 0 0 = val% «verify_sub» "size_sel" ∧
    vsWords.getD 1 0 = val% «verify_sub» "rate_sel" ∧
    vsWords.getD 2 0 = val% «verify_sub» "stream" ∧
    vsWords.getD 3 0 = val% «verify_sub» "cursor@3" :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Off the frame map's frame, the reader is `vsPiOfN`.** -/
theorem vsPiR_eq (d : Dict) (hl : Lanes256 d) (dl₀ : K → Option ℕ) (L : MemoryImage κ)
    (args : List E) :
    vsPiR cellTabs whirTabs d L dl₀ (frR d (fn_idx% verify_sub) args []) =
      vsPiOfN (rdR d L) (framesR d L (fn_idx% verify_sub) args []) (framesR d L)
        (cursorLenWith (dlR d dl₀)) := by
  rw [← vsPiOfA_tabs]
  generalize hσ' : framesR d L (fn_idx% verify_sub) args [] = σ
  generalize hfo : frR d (fn_idx% verify_sub) args [] = fo
  have hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf (fn_idx% verify_sub) v) := fun v ↦ by
    rw [← hσ', ← hfo, framesR_n, canon_verify_sub]
  have hvw : ∀ k < 18, ((fwList d L fo (siteList cellTabs.verifySubWords 18)).toArray).getD k 0 =
      σ (.n (vsWords.getD k 0)) := fun k hk ↦ by
    rw [verifySubWords_list, fwList_map, getD_toArray_map_range _ _ hk, hσ]
  have hargs : ((List.range 9).map fun t ↦
      ((fwList d L fo (siteList cellTabs.verifySubWords 18)).toArray).getD (4 + t) 0) =
        vsOsArgs σ := by
    rw [List.map_congr_left fun t ht ↦ hvw (4 + t) (by have := List.mem_range.1 ht; omega)]
    rfl
  have hrets : ((List.range 5).map fun t ↦
      ((fwList d L fo (siteList cellTabs.verifySubWords 18)).toArray).getD (13 + t) 0) =
        vsOsRets σ := by
    rw [List.map_congr_left fun t ht ↦ hvw (13 + t) (by have := List.mem_range.1 ht; omega)]
    rfl
  obtain ⟨h0, h1, h2, h3⟩ := vsWords_vals
  unfold vsPiR vsPiOfA vsPiOfS vsPiOfM vsPiOfAt
  dsimp only
  rw [hargs, hrets, hvw 0 (by omega), hvw 1 (by omega), hvw 2 (by omega), hvw 3 (by omega), h0, h1,
    h2, h3, hl.logGTR_eq (b := ligNSizes) (by decide), hl.logGTR_eq (b := ligNRates) (by decide),
    ← show whirTabs.lanes = gLanes from rfl]
  have hm := logGTWith_lt whirTabs.lanes (σ (.n (val% «verify_sub» "size_sel"))) (b := ligNSizes)
    (by decide)
  have hr := logGTWith_lt whirTabs.lanes (σ (.n (val% «verify_sub» "rate_sel"))) (b := ligNRates)
    (by decide)
  generalize logGTWith whirTabs.lanes (σ (.n (val% «verify_sub» "size_sel"))) ligNSizes = m at hm ⊢
  generalize logGTWith whirTabs.lanes (σ (.n (val% «verify_sub» "rate_sel"))) ligNRates = ri at hr ⊢
  have hmod : (ri * ligNSizes + m) % ligNSizes = m := by simp only [ligNSizes] at hm ⊢; omega
  have hfr : ∀ v, framesR d L (openStackedIdx m) (vsOsArgs σ) (vsOsRets σ) (.n v) =
      fwR d L (frR d (openStackedIdx m) (vsOsArgs σ) (vsOsRets σ)) (cellOf (openStackedIdx m) v) :=
    fun v ↦ by rw [framesR_n, openStacked_canon m hm]
  rw [Read.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [wordsFromR_eq, wordsFromR_eq, cursorLenR_eq, osWord9_at hm,
      ← hfr]
  · have hfr' : ∀ v, framesR d L (openStackedIdx m) (vsOsArgs σ) (vsOsRets σ) (.n v) =
        fwR d L (frR d (openStackedIdx m) (vsOsArgs σ) (vsOsRets σ))
          (cellOf (openStackedIdx ((ri * ligNSizes + m) % ligNSizes)) v) := fun v ↦ by
      rw [hmod]
      exact hfr v
    have hcalls : whirTabs.calls.getD (ri * ligNSizes + m) [] = osCallsTab.getD (ri * ligNSizes + m) [] :=
      List.getD_toArray _ _ _
    have hlanes : whirTabs.lanes = gLanes := rfl
    rw [hcalls, hlanes, levelsR_eq d hl L hfr' 0 _ List.drop_zero.symm]

end

end LeanVM.Guest.DecodeR
