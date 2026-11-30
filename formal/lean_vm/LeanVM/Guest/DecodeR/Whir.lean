module

public import LeanVM.Guest.DecodeR.Cells
import LeanVM.ToMathlib.List
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# `verify_sub`'s child proof, off the sites

`vsPiR T W d L dl₀ fo` reads the child proof `verify_sub` checks off its frame `fo`, the dictionary
`d` an argument (`Fast.vsPiOfA`, at the sites' cells): `verify_sub`'s words, the size and rate
(their selectors' exponents), the stream (the cursor's length by `cursorLenR`), then each level's
`level_queries` dispatch (`levelR`): its arguments and returns in `open_stacked`'s frame, its
callee's words, the `opening_queries` call's frame and its loop's (`oqItersR`), each query's
window pointer, row and path (`oqQueryR`), and the cap's siblings off the memory (`openingsR`).

The dispatches are the table's (`osCallsTab`); `osCalls_fns`: their callees are functions' indices,
so the frame map reads them at their own cells. **`vsPiR_eq`**: the reader is `Fast.vsPiOfN` of
the frame map's frame.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1 LeanVM.Guest.B1.Whir LeanVM.Guest.B1.VerifySub
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Guest.Located

@[expose] public section

variable {κ : ℕ}

/-! ## The reader -/

/-- A row's `K` words off its cells' words (`oqRow`): the low limbs at level 0, both deeper. -/
def rowOfWords (s : Oq) (row : List E) : List K :=
  if s.base = 1 then row.map (·.limb 0) else row.flatMap fun x ↦ [x.limb 0, x.limb 1]

/-- **A query's witness from its frame `fo`** (`oqQueryA`): its window pointer at the cell `hc`,
its row at the cells `rowC`, its path at the cells `sibC`. -/
def oqQueryR (d : Dict) (L : MemoryImage κ) (s : Oq) (cd : ℕ) (fo : Option K)
    (hc : ℕ) (rowC sibC : List ℕ) : QW :=
  let bp := fwR d L fo hc
  let sibs := (fwList d L fo sibC).toArray
  (winPosAt (logGTList d 128 (wordsFromR d L (bp.limb 0) (qwN (s.pd + cd) cd)))
      (s.pd + cd) cd,
    rowOfWords s (fwList d L fo rowC),
    (List.range s.pd).map fun l ↦ digestOfCells (sibs.getD (2 * l) 0) (sibs.getD (2 * l + 1) 0))

/-- The cells of a site's `n` keys from `k`. -/
def siteRun (a : Array ℕ) (k n : ℕ) : List ℕ := (List.range n).map fun j ↦ siteAt a (k + j)

/-- Query `q`'s witness in the frame `fl` of shape `sh`'s loop. -/
def loopQueryR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (s : Oq)
    (sh cd q : ℕ) (fl : Option K) : QW :=
  oqQueryR d L s cd fl (siteAt T.oqLoopHeads (sh * 2 + q))
    (siteRun T.oqLoopRows ((sh * 2 + q) * oqRowMax) s.I)
    (siteRun T.oqLoopSibs ((sh * 2 + q) * oqSibMax) (2 * s.pd))

/-- **The loop's iterations from the frame at `x`**, `n` of them (`oqItersFrom`): the frame of the
loop's call `x :: la`, its queries, then the next at `x·g`. -/
def oqItersR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (c : OsCall) (s : Oq)
    (la : List E) : ℕ → E → List QW
  | 0, _ => []
  | n + 1, x =>
    let fl := frR d c.loop (x :: la) []
    (if s.base = 1 then
        [loopQueryR T d L s c.sh c.cd 0 fl, loopQueryR T d L s c.sh c.cd 1 fl]
      else [loopQueryR T d L s c.sh c.cd 0 fl]) ++ oqItersR T d L c s la n (x * gen)

/-- The cap's siblings of its leaf `p`, levels `j, j + 1, …`, `n` of them (`capSibsOf`). -/
def capSibsR (d : Dict) (L : MemoryImage κ) (cap : E) (D p : ℕ) : ℕ → ℕ → List Digest256
  | 0, _ => []
  | n + 1, j =>
    digestOfCells (wordR d L (cap.limb 0 * addressOfIndex (2 * capSib D p j)))
      (wordR d L (cap.limb 0 * addressOfIndex (2 * capSib D p j + 1))) ::
      capSibsR d L cap D p n (j + 1)

/-- The queries' openings, the cap's siblings off the memory (`toOpening`). -/
def openingsR (d : Dict) (L : MemoryImage κ) (cap : E) (cd depth : ℕ) : List QW → List Opening
  | [] => []
  | w :: ws => ⟨w.1, w.2.1, w.2.2 ++ capSibsR d L cap cd (w.1 / 2 ^ (depth - cd)) cd 0⟩ ::
      openingsR d L cap cd depth ws

/-- **A level's openings** (`levelOsA`), from its dispatch `c`, key `q` of the sites, in
`open_stacked`'s frame `fr`. -/
def levelR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fr : Option K)
    (q : ℕ) (c : OsCall) : List Opening :=
  let A := (fwList d L fr (siteRun T.osCallWords (q * 10) 6)).toArray
  let vq := frR d c.lq A.toList (fwList d L fr (siteRun T.osCallWords (q * 10 + 6) 4))
  let lw := (fwList d L vq (siteRun T.lqWords (q * 4) 4)).toArray
  let fq := frR d c.fn [lw.getD 0 0, lw.getD 1 0, A.getD 1 0, A.getD 2 0, A.getD 3 0, A.getD 4 0,
    A.getD 5 0, ofK (Parameters.g ^ c.N), ofK (Parameters.g ^ c.odd)] [lw.getD 2 0]
  let s := (oqShapeAt c.sh).oq
  let la := fwList d L fq (siteRun T.oqFnArgs (c.sh * 9) 9)
  openingsR d L (lw.getD 3 0) c.cd c.depth
    ((if c.odd = 1 then [oqQueryR d L s c.cd fq (siteAt T.oqFnHeads c.sh)
        (siteRun T.oqFnRows (c.sh * oqRowMax) s.I)
        (siteRun T.oqFnSibs (c.sh * oqSibMax) (2 * s.pd))]
      else []) ++ oqItersR T d L c s la c.N 1)

/-- The levels' openings, dispatches `ci, ci + 1, …` of entry `j`. -/
def levelsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fr : Option K)
    (j : ℕ) : ℕ → List OsCall → List (List Opening)
  | _, [] => []
  | ci, c :: cs =>
    levelR T d L fr (j * osMaxCalls + ci) c :: levelsR T d L fr j (ci + 1) cs

/-- **The child proof `verify_sub` checks, off its frame `fo`** (`vsPiOfA`). -/
def vsPiR (T : CellTabs) (W : WhirTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    (fo : Option K) : Proof :=
  let vw := (fwList d L fo (siteList T.verifySubWords 20)).toArray
  let m := logGTR d (vw.getD 0 0) 11
  let j := logGTR d (vw.getD 1 0) 4 * 11 + m
  let fr := frR d (openStackedIdx m) ((List.range 11).map fun t ↦ vw.getD (4 + t) 0)
    ((List.range 5).map fun t ↦ vw.getD (15 + t) 0)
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

theorem osCalls_lens : osCallsTab.length = ligNSizes * ligNRates ∧
    (osCallsTab.all fun l ↦ decide (l.length ≤ osMaxCalls)) = true := by
  decide +kernel

theorem canon_of_isFunctionIndex {j : ℕ} (h : isFunctionIndex j = true) : canonIndex j = j := by
  rw [canonIndex, ite_eq_left h]

/-- What the sites need of a dispatch of the table. -/
structure CallOk (c : OsCall) : Prop where
  args : c.args.length = 6
  rets : c.rets.length = 4
  sh : c.sh < nShapes
  fn : c.fn = (oqRep c.sh).fn
  loop : c.loop = (oqRep c.sh).loop
  rows : (oqS c.sh).I ≤ oqRowMax
  sibs : 2 * (oqS c.sh).pd ≤ oqSibMax
  canonLq : canonIndex c.lq = c.lq
  canonFn : canonIndex c.fn = c.fn
  canonLoop : canonIndex c.loop = c.loop

theorem callOk {c : OsCall} (hc : c ∈ osCallsTab.flatten) : CallOk c := by
  have h1 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp osCalls_fit).1 c hc
  have h2 := List.all_eq_true.mp osCalls_fns c hc
  have h3 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp osCalls_fit).2 c.sh
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h1 h2
  obtain ⟨ha, hr, hs, hf, hl⟩ := h1
  have h3 := h3 (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  exact ⟨ha, hr, hs, hf, hl, h3.1, h3.2, canon_of_isFunctionIndex h2.1,
    canon_of_isFunctionIndex h2.2.1, canon_of_isFunctionIndex h2.2.2⟩

/-! ## A query -/

theorem map_range_getD {α : Type} (l : List ℕ) (g : ℕ → α) :
    (List.range l.length).map (fun t ↦ g (l.getD t 0)) = l.map g := by
  refine List.ext_getElem (by simp) fun t h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa using h1)]
  rfl

theorem siteRun_map {a : Array ℕ} {k n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, siteAt a (k + j) = f j) :
    siteRun a k n = (List.range n).map f :=
  List.map_congr_left fun j hj ↦ h j (List.mem_range.1 hj)

/-- **A query's witness off the sites is `oqQueryA`'s**, the frame's words at the function `f`'s
cells. -/
theorem oqQueryR_eq (d : Dict) (hl : Lanes256 d) (L : MemoryImage κ) {σ : Val} {fo : Option K}
    {f : ℕ}
    (hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf f v)) (s : Oq) (cd b bpv : ℕ) (emit : Bool)
    {hc : ℕ} (hh : hc = cellOf f bpv) {rowC sibC : List ℕ}
    (hr : rowC = (List.range s.I).map fun j ↦ cellOf f (b + j))
    (hs : sibC = (List.range (2 * s.pd)).map fun j ↦ cellOf f (oqCh s b emit + j)) :
    oqQueryR d L s cd fo hc rowC sibC =
      oqQueryA s gLanes cd (rdR d L) (σ (.n bpv)) b emit σ := by
  subst hh hr hs
  unfold oqQueryR oqQueryA oqQueryAt winPosOfW
  dsimp only
  rw [logGTList_eq,
    show (logGTR d · 128) = (logGTWith gLanes · 128) from funext (hl.logGTR_eq (by omega)),
    ← hσ, wordsFromR_eq, ← winLogsFrom_eq_map, fwList_map, fwList_map]
  simp only [← hσ]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · unfold rowOfWords oqRow
    split
    · rw [List.map_map]
      rfl
    · rw [List.flatMap_map]
  · unfold oqSibsOf
    refine List.map_congr_left fun l hl ↦ ?_
    have := List.mem_range.1 hl
    rw [getD_toArray_map_range _ _ (by omega), getD_toArray_map_range _ _ (by omega), Nat.add_assoc]

/-! ## The loop -/

theorem loopQueryR_eq (d : Dict) (hl : Lanes256 d) (L : MemoryImage κ) {c : OsCall}
    (hc : CallOk c) (la : List E) (x : E) {q : ℕ} (hq : q < 2) :
    loopQueryR cellTabs d L (oqS c.sh) c.sh c.cd q (frR d c.loop (x :: la) []) =
      oqQueryA (oqS c.sh) gLanes c.cd (rdR d L)
        (framesR d L c.loop (x :: la) [] (.n (oqQ (oqS c.sh) q).1)) (oqQ (oqS c.sh) q).2.1
        (oqQ (oqS c.sh) q).2.2 (framesR d L c.loop (x :: la) []) := by
  refine oqQueryR_eq d hl L (f := c.loop) (fun v ↦ by rw [framesR_n, hc.canonLoop]) _ _ _ _ _
    (by rw [oqLoopHeads_at hc.sh hq, ← hc.loop]) (siteRun_map fun j hj ↦ ?_)
    (siteRun_map fun j hj ↦ ?_)
  · rw [oqLoopRows_at hc.sh hq (by have := hc.rows; omega), ← hc.loop]
  · rw [oqLoopSibs_at hc.sh hq (by have := hc.sibs; omega), ← hc.loop]

theorem oqItersR_eq (d : Dict) (hl : Lanes256 d) (L : MemoryImage κ) {c : OsCall}
    (hc : CallOk c) (la : List E) :
    ∀ n x, oqItersR cellTabs d L c (oqS c.sh) la n x =
      oqItersFrom (oqS c.sh) gLanes c.cd c.loop (rdR d L) (framesR d L) la n x
  | 0, _ => rfl
  | n + 1, x => by
    rw [oqItersR, oqItersFrom, oqItersR_eq d hl L hc la n (x * gen)]
    congr 1
    unfold oqIterA
    rw [loopQueryR_eq d hl L hc la x (by omega), loopQueryR_eq d hl L hc la x (by omega)]
    unfold oqQ
    split <;> rfl

/-! ## The cap and the openings -/

theorem capSibsR_eq (d : Dict) (L : MemoryImage κ) (cap : E) (D p : ℕ) :
    ∀ n j, capSibsR d L cap D p n j = (List.range' j n).map fun j ↦
      digestOfCells (memRead (rdR d L) cap (2 * capSib D p j))
        (memRead (rdR d L) cap (2 * capSib D p j + 1))
  | 0, _ => rfl
  | n + 1, j => by
    rw [capSibsR, capSibsR_eq d L cap D p n (j + 1), List.range'_succ, List.map_cons]
    rfl

theorem openingsR_eq (d : Dict) (L : MemoryImage κ) (cap : E) (cd depth : ℕ) :
    ∀ ws, openingsR d L cap cd depth ws = ws.map (toOpening (rdR d L) cap cd depth)
  | [] => rfl
  | w :: ws => by
    rw [openingsR, openingsR_eq d L cap cd depth ws, List.map_cons, toOpening, capSibsOf,
      capSibsR_eq, ← List.range_eq_range']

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

/-- **`opening_queries`' queries off the sites are `oqsOfA`'s**, its frame `σq` read at the
callee's cells. -/
theorem queriesR_eq (d : Dict) (hl : Lanes256 d) (L : MemoryImage κ) {c : OsCall} (hc : CallOk c)
    (args rets : List E) :
    (if c.odd = 1 then [oqQueryR d L (oqShapeAt c.sh).oq c.cd (frR d c.fn args rets)
        (siteAt cellTabs.oqFnHeads c.sh) (siteRun cellTabs.oqFnRows (c.sh * oqRowMax)
          (oqShapeAt c.sh).oq.I)
        (siteRun cellTabs.oqFnSibs (c.sh * oqSibMax) (2 * (oqShapeAt c.sh).oq.pd))] else []) ++
      oqItersR cellTabs d L c (oqShapeAt c.sh).oq
        (fwList d L (frR d c.fn args rets) (siteRun cellTabs.oqFnArgs (c.sh * 9) 9)) c.N 1 =
    oqsOfA (oqShapeAt c.sh).oq gLanes c.cd c.odd c.loop c.N (rdR d L)
      (framesR d L c.fn args rets) (framesR d L) := by
  have hσq : ∀ v, framesR d L c.fn args rets (.n v) =
      fwR d L (frR d c.fn args rets) (cellOf c.fn v) :=
    fun v ↦ by rw [framesR_n, hc.canonFn]
  have hq := oqQueryR_eq d hl L hσq (oqS c.sh) c.cd 17 16 true
    (hc := siteAt cellTabs.oqFnHeads c.sh) (by rw [oqFnHeads_at hc.sh, ← hc.fn])
    (siteRun_map fun j hj ↦ by rw [oqFnRows_at hc.sh (by have := hc.rows; omega), ← hc.fn])
    (siteRun_map fun j hj ↦ by rw [oqFnSibs_at hc.sh (by have := hc.sibs; omega), ← hc.fn])
  have hla : fwList d L (frR d c.fn args rets) (siteRun cellTabs.oqFnArgs (c.sh * 9) 9) =
      oqLoopArgs (oqS c.sh) (framesR d L c.fn args rets) := by
    rw [siteRun_map (f := fun t ↦ cellOf c.fn (oqArgVal (oqS c.sh) t))
      fun t ht ↦ by rw [oqFnArgs_at hc.sh ht, ← hc.fn], fwList_map]
    simp only [← hσq, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append]
    rfl
  unfold oqsOfA
  rw [show (oqShapeAt c.sh).oq = oqS c.sh from rfl, hq, hla, oqItersR_eq d hl L hc]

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
  have hargs : fwList d L fr (siteRun cellTabs.osCallWords ((j * osMaxCalls + ci) * 10) 6) =
      (osCallAt j ci).args.map fun k ↦ frV (.n k) := by
    have hrun : siteRun cellTabs.osCallWords ((j * osMaxCalls + ci) * 10) 6 = (List.range 6).map
        fun t ↦ cellOf (openStackedIdx (j % ligNSizes)) ((osCallAt j ci).args.getD t 0) :=
      siteRun_map fun t ht ↦ by
        rw [osCallWords_at hj hM (by omega), osWord, ite_eq_left ht, getN_eq]
    rw [hrun, fwList_map, ← map_range_getD (osCallAt j ci).args (fun k ↦ frV (.n k)), hc.args]
    exact List.map_congr_left fun t _ ↦ (hfr _).symm
  have hrets : fwList d L fr (siteRun cellTabs.osCallWords ((j * osMaxCalls + ci) * 10 + 6) 4) =
      (osCallAt j ci).rets.map fun k ↦ frV (.n k) := by
    have hrun : siteRun cellTabs.osCallWords ((j * osMaxCalls + ci) * 10 + 6) 4 = (List.range 4).map
        fun t ↦ cellOf (openStackedIdx (j % ligNSizes)) ((osCallAt j ci).rets.getD t 0) :=
      siteRun_map fun t ht ↦ by
        rw [show (j * osMaxCalls + ci) * 10 + 6 + t = (j * osMaxCalls + ci) * 10 + (6 + t) by omega,
          osCallWords_at hj hM (by omega), osWord, ite_eq_right (by omega),
          show 6 + t - 6 = t by omega, getN_eq]
    rw [hrun, fwList_map, ← map_range_getD (osCallAt j ci).rets (fun k ↦ frV (.n k)), hc.rets]
    exact List.map_congr_left fun t _ ↦ (hfr _).symm
  generalize hVq' : framesR d L (osCallAt j ci).lq ((osCallAt j ci).args.map fun k ↦ frV (.n k))
    ((osCallAt j ci).rets.map fun k ↦ frV (.n k)) = Vq
  generalize hvq : frR d (osCallAt j ci).lq ((osCallAt j ci).args.map fun k ↦ frV (.n k))
    ((osCallAt j ci).rets.map fun k ↦ frV (.n k)) = vq
  have hVq : ∀ v, Vq (.n v) = fwR d L vq (cellOf (osCallAt j ci).lq v) := fun v ↦ by
    rw [← hVq', ← hvq, framesR_n, hc.canonLq]
  have hlw : ∀ t < 4,
      ((fwList d L vq (siteRun cellTabs.lqWords ((j * osMaxCalls + ci) * 4) 4)).toArray).getD t 0 =
      Vq (.n ([13, 15, 18, 7].getD t 0)) := fun t ht ↦ by
    rw [siteRun, fwList_map, getD_toArray_map_range _ _ ht, lqWords_at hj hM ht, hVq]
  unfold levelR levelOsA levelOsF levelOsQ levelOsAt oqCallArgs OsCall.shape
  dsimp only
  rw [hargs, hrets, hvq, hlw 0 (by omega), hlw 1 (by omega), hlw 2 (by omega), hlw 3 (by omega),
    hVq', openingsR_eq]
  simp only [List.getD_toArray]
  rw [queriesR_eq d hl L hc]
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
    vsWords.getD 3 0 = val% «verify_sub» "sumcheck_target~2" :=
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
  have hvw : ∀ k < 20, ((fwList d L fo (siteList cellTabs.verifySubWords 20)).toArray).getD k 0 =
      σ (.n (vsWords.getD k 0)) := fun k hk ↦ by
    rw [verifySubWords_list, fwList_map, getD_toArray_map_range _ _ hk, hσ]
  have hargs : ((List.range 11).map fun t ↦
      ((fwList d L fo (siteList cellTabs.verifySubWords 20)).toArray).getD (4 + t) 0) =
        vsOsArgs σ := by
    rw [List.map_congr_left fun t ht ↦ hvw (4 + t) (by have := List.mem_range.1 ht; omega)]
    rfl
  have hrets : ((List.range 5).map fun t ↦
      ((fwList d L fo (siteList cellTabs.verifySubWords 20)).toArray).getD (15 + t) 0) =
        vsOsRets σ := by
    rw [List.map_congr_left fun t ht ↦ hvw (15 + t) (by have := List.mem_range.1 ht; omega)]
    rfl
  obtain ⟨h0, h1, h2, h3⟩ := vsWords_vals
  unfold vsPiR vsPiOfA vsPiOfS vsPiOfM vsPiOfAt
  dsimp only
  rw [hargs, hrets, hvw 0 (by omega), hvw 1 (by omega), hvw 2 (by omega), hvw 3 (by omega), h0, h1,
    h2, h3, hl.logGTR_eq (b := 11) (by omega), hl.logGTR_eq (b := 4) (by omega),
    ← show whirTabs.lanes = gLanes from rfl]
  have hm := logGTWith_lt whirTabs.lanes (σ (.n (val% «verify_sub» "size_sel"))) (b := 11)
    (by omega)
  have hr := logGTWith_lt whirTabs.lanes (σ (.n (val% «verify_sub» "rate_sel"))) (b := 4)
    (by omega)
  generalize logGTWith whirTabs.lanes (σ (.n (val% «verify_sub» "size_sel"))) 11 = m at hm ⊢
  generalize logGTWith whirTabs.lanes (σ (.n (val% «verify_sub» "rate_sel"))) 4 = ri at hr ⊢
  have hmod : (ri * 11 + m) % ligNSizes = m := by unfold ligNSizes; omega
  have hfr : ∀ v, framesR d L (openStackedIdx m) (vsOsArgs σ) (vsOsRets σ) (.n v) =
      fwR d L (frR d (openStackedIdx m) (vsOsArgs σ) (vsOsRets σ)) (cellOf (openStackedIdx m) v) :=
    fun v ↦ by rw [framesR_n, openStacked_canon m (by unfold ligNSizes; omega)]
  rw [Proof.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [wordsFromR_eq, wordsFromR_eq, cursorLenR_eq, osWord9_at (by unfold ligNSizes; omega),
      ← hfr]
  · have hfr' : ∀ v, framesR d L (openStackedIdx m) (vsOsArgs σ) (vsOsRets σ) (.n v) =
        fwR d L (frR d (openStackedIdx m) (vsOsArgs σ) (vsOsRets σ))
          (cellOf (openStackedIdx ((ri * 11 + m) % ligNSizes)) v) := fun v ↦ by
      rw [hmod]
      exact hfr v
    have hcalls : whirTabs.calls.getD (ri * 11 + m) [] = osCallsTab.getD (ri * 11 + m) [] :=
      List.getD_toArray _ _ _
    have hlanes : whirTabs.lanes = gLanes := rfl
    rw [hcalls, hlanes, levelsR_eq d hl L hfr' 0 _ List.drop_zero.symm]

end

end LeanVM.Guest.DecodeR
