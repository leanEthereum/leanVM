/-
  LeanVM.Guest.B1.Opening.QueriesPlacedD1

  The honest data of a call of `opening_queries`, the entries it pops, its tree's words, and the
  statement of its placed completeness.
-/

module

public import LeanVM.Guest.B1.Opening.Interface
public import LeanVM.Guest.B1.Opening.QueriesLoops
public import LeanVM.Guest.B1.Opening.Level0Placed
public import LeanVM.Guest.B1.Place.HelperAtP
public import LeanVM.Guest.B1.Place.HelperAtPE
public import LeanVM.Guest.Memory.LiftPure

/-!
# A call's honest data

The honest data of a call at a level of `n` queries and cap depth `cd`, by opened position
`j < D` (`D = oqCount odd base N`, in increasing order): the query it opens `slot j`, its tie
class `tie j` (`walk_link`: `0` the first, `1` a larger cap leaf than the path before it, `2 + t`
parting from it at level `t`), its position `qs j`, row `rows j`, siblings below the cap `sibs j`
(`oqQW`), and the address `eb j` of its windows' run. The caller's buffers are at `g^ecap` (the
cap, offset to its leaves), `g^eflags` (the flags, offset likewise), `g^ecoefs` (the rounds'
challenges), `g^equeries` (the records) and `g^etabs` (the window tables).

* `OqStatic`: the opening's facts: each position's slot, range and lengths, and its tie to the
  position before it;
* `OqLinMem`: what every memory holding the caller's words holds: the challenges, the split
  tables, each opened record (position, windows, mark `1`, fold), and the cap leaf and flag of a
  path that reads them (tie class below `2`);
* `OqLinReg`: those words lie in the caller's region;
* `oqPops`: the entries popped, a position's slot (`oqSlotE`), row (`oqRowE`, level 0's
  `l0RowPop`) and siblings (`oqSibsE`); at level 0 an iteration's two slots and two rows come
  before its siblings;
* `oqBound`, `oqRowsB`: the words of the tree: the frame, the links, the loop's frames; at level 0
  the odd first position's and the rows' frames;
* `RunsInj`: the certificates' fact that two frame runs of a function share no cell;
* `OqCompleteDEP`: the statement, `CompleteAtEP` by exactly those words popping `oqPops`; `OqCompleteDEPE`: by a
  tree every node of which satisfies a node predicate.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- A position's witness from the call's data: its position, its row, its siblings below the
cap. -/
def oqQW (qs : ℕ → ℕ) (rows : ℕ → List K) (sibs : ℕ → List Digest256) (k : ℕ) : QW :=
  (qs k, rows k, sibs k)

/-- **The opening's static facts** of the positions `j < D`: the slot a query's, the position
below `2^(pd + cd)`, the row's and the siblings' lengths; the first tied to nothing, each later
one at a larger cap leaf than the one before it or parting from it below the cap (`TiedAt`). -/
def OqStatic (s : Oq) (cd n : ℕ) (slot tie qs : ℕ → ℕ) (rows : ℕ → List K)
    (sibs : ℕ → List Digest256) (D : ℕ) : Prop :=
  (∀ j < D, slot j < n ∧ qs j < 2 ^ (s.pd + cd) ∧ (rows j).length = rowLen s.base s.folds ∧
    (sibs j).length = s.pd) ∧
  (0 < D → tie 0 = 0) ∧
  ∀ j, j + 1 < D → (tie (j + 1) = 1 ∧ qs j / 2 ^ s.pd < qs (j + 1) / 2 ^ s.pd) ∨
    ∃ t < s.pd, tie (j + 1) = 2 + t ∧
      TiedAt s.pd t (oqQW qs rows sibs j) (oqQW qs rows sibs (j + 1))

/-- **What the memory holds of the caller's words**: the rounds' challenges at `coefs`, the split
tables at `tabs`, and for each position `j < D` its record: the position, the windows' pointer
`g^(eb j)` and the windows there, the mark `1` and the row's fold; its cap leaf and flag (at
`cap` and `flags`, offset to the cap's leaves) when its tie reads them. -/
def OqLinMem (rd : Reader) (s : Oq) (cd : ℕ) (cap flags coefs queries tabs : E)
    (rounds : List FoldRound) (slot tie qs : ℕ → ℕ) (rows : ℕ → List K)
    (sibs : ℕ → List Digest256) (eb : ℕ → ℕ) (D : ℕ) : Prop :=
  RoundsAt rd coefs rounds ∧ SplitTabs rd tabs ∧
    ∀ j < D, LoadHolds rd queries (slot j) (eOfNat (qs j)) ∧
      LoadHolds rd queries (qWins + slot j) (ofK (Parameters.addressOfIndex (eb j))) ∧
      (∀ i < qwN (s.pd + cd) cd, LoadHolds rd (ofK (Parameters.addressOfIndex (eb j))) i
        (gen ^ qwVal (s.pd + cd) cd (qs j) i)) ∧
      LoadHolds rd queries (qMark + slot j) 1 ∧
      LoadHolds rd queries (qFold + slot j) (qwFold s.base rounds (oqQW qs rows sibs j)) ∧
      (tie j < 2 → CapPinned rd s.pd cap flags (oqQW qs rows sibs j))

/-- **Where those words lie**: in the region `R`. -/
def OqLinReg (R : ℕ → Prop) (s : Oq) (cd : ℕ) (ecap eflags ecoefs equeries etabs : ℕ)
    (slot tie qs eb : ℕ → ℕ) (D : ℕ) : Prop :=
  (∀ l < 2 * s.folds, R (ecoefs + l)) ∧ (∀ e < 2 * splitTabLen, R (etabs + splitTab + e)) ∧
    ∀ j < D, R (equeries + slot j) ∧ R (equeries + (qWins + slot j)) ∧
      R (equeries + (qMark + slot j)) ∧ R (equeries + (qFold + slot j)) ∧
      (∀ i < qwN (s.pd + cd) cd, R (eb j + i)) ∧
      (tie j < 2 → R (eflags + qs j / 2 ^ s.pd) ∧ ∀ e < 2, R (ecap + (2 * (qs j / 2 ^ s.pd) + e)))

/-! ## The entries -/

/-- **A position's slot**: `g^slot` and `g^tie`, one `merkle_slots` entry. -/
def oqSlotE (slot tie : ℕ → ℕ) (j : ℕ) : Pop := ("merkle_slots", [gen ^ slot j, gen ^ tie j])

/-- **A path's siblings** below the cap: a `merkle_children` entry of two cells a level. -/
def oqSibsE (pd : ℕ) (sibs : List Digest256) : List Pop :=
  (List.range pd).map fun l ↦
    ("merkle_children", [(digestHalves (sibs.getD l default)).1, (digestHalves (sibs.getD l default)).2])

/-- **A deeper row**: its `2^folds` cells, two words of `K` each, one `merkle_leaf_rows` entry. -/
def oqRowE (s : Oq) (row : List K) : Pop :=
  ("merkle_leaf_rows", (List.range s.I).map fun c ↦
    E.ofLimbs (row.getD (2 * c) 0) (row.getD (2 * c + 1) 0))

/-- A deeper position's entries: its slot, its row, its siblings. -/
def oqPosE (s : Oq) (slot tie : ℕ → ℕ) (W : ℕ → QW) (j : ℕ) : List Pop :=
  [oqSlotE slot tie j, oqRowE s (W j).2.1] ++ oqSibsE s.pd (W j).2.2

/-- Level 0's odd first position's entries: its slot, its row past its `z` zeros, its siblings. -/
def oqFirstE (s : Oq) (z : ℕ) (slot tie : ℕ → ℕ) (W : ℕ → QW) : List Pop :=
  [oqSlotE slot tie 0, l0RowPop z (W 0).2.1] ++ oqSibsE s.pd (W 0).2.2

/-- A level-0 iteration's entries, its positions `a` and `a + 1`: the two slots, the two rows,
then each path's siblings. -/
def oqPairE (s : Oq) (z : ℕ) (slot tie : ℕ → ℕ) (W : ℕ → QW) (a : ℕ) : List Pop :=
  [oqSlotE slot tie a, oqSlotE slot tie (a + 1), l0RowPop z (W a).2.1, l0RowPop z (W (a + 1)).2.1] ++
    oqSibsE s.pd (W a).2.2 ++ oqSibsE s.pd (W (a + 1)).2.2

/-- **The call's entries**: deeper its `N` positions' in order; at level 0 the odd first
position's, then its `N` iterations', iteration `i` opening the positions `odd + 2i` and
`odd + 2i + 1`. -/
def oqPops (s : Oq) (z : ℕ) (slot tie : ℕ → ℕ) (W : ℕ → QW) (odd N : ℕ) : List Pop :=
  if s.base = 1 then
    (if odd = 1 then oqFirstE s z slot tie W else []) ++
      (List.range N).flatMap fun i ↦ oqPairE s z slot tie W (odd + 2 * i)
  else (List.range N).flatMap (oqPosE s slot tie W)

/-! ## The tree's words -/

/-- The words of `opening_queries`' tree but level 0's first position and rows: its frame, its
links, its `N` iterations' frames and its last call's tail frame. -/
def oqBound (fs : FnId → ℕ) (name loop : FnId) (base N : ℕ) : ℕ :=
  fs name + (if base = 1 then 2 * N + 2 else N + 2) + (N * fs loop + fs (tailKey loop))

/-- Level 0's other frames, its rows leading with `z` zeros: `opening_first`'s and its row's when
the count is odd, and a pair of rows' an iteration. -/
def oqRowsB (fs : FnId → ℕ) (first : FnId) (base z odd N : ℕ) : ℕ :=
  if base = 1 then
    odd * (fs first + fs (level0RowFns.getD z 1)) + N * fs (level0RowsFns.getD z 1)
  else 0

/-! ## The frame runs -/

/-- **One value per cell on the frame runs**: two values of a function's `frameAddr` runs in one
cell, the cells counted from each run's first, are one value. The certificates' fact, as
`Lift.RunsFit` is: two runs of disjoint values are apart. -/
def RunsInj (cert : FnId → V → ℕ) : Prop :=
  ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs',
    Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body →
    Atom.frameAddr p' (r' :: rs') ∈ Lift.blockAtoms fn.body →
    ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length),
      cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k']

/-! ## The statement -/

/-- **`opening_queries`, the specialization `name` of the shape `s`, is `CompleteAtEP`** by a
tree of exactly `oqBound` words and level 0's other frames (`oqRowsB`), popping `oqPops`: on the
honest data of a level of `n` queries, at level 0 its rows leading with `z` zeros and
`zeros = g^z`. -/
def OqCompleteDEP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (name loop first : FnId) (s : Oq) : Prop :=
  ∀ (κ : ℕ) (Lin : Main.Layout) (N cd n odd z : ℕ) (ecap eflags ecoefs equeries etabs : ℕ)
    (zeros : E) (rounds : List FoldRound) (slot tie qs eb : ℕ → ℕ) (rows : ℕ → List K)
    (sibs : ℕ → List Digest256), 8 ≤ κ → 1 ≤ n → n ≤ 2 ^ κ → cd ≤ 8 → odd ≤ s.base →
    2 * N + 2 < ordG → rounds.length = s.folds →
    (s.base = 1 → z < l0Zeros ∧ zeros = gen ^ z ∧
      ∀ k < oqCount odd s.base N, (rows k).take z = List.replicate z 0) →
    OqStatic s cd n slot tie qs rows sibs (oqCount odd s.base N) →
    OqLinReg (RegionL Lin) s cd ecap eflags ecoefs equeries etabs slot tie qs eb
      (oqCount odd s.base N) →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      OqLinMem rd s cd (ofK (Parameters.addressOfIndex ecap))
        (ofK (Parameters.addressOfIndex eflags)) (ofK (Parameters.addressOfIndex ecoefs))
        (ofK (Parameters.addressOfIndex equeries)) (ofK (Parameters.addressOfIndex etabs)) rounds
        slot tie qs rows sibs eb (oqCount odd s.base N)) →
    CompleteAtEP fs cert κ name Lin
      [ofK (Parameters.addressOfIndex ecap), ofK (Parameters.addressOfIndex eflags),
        ofK (Parameters.addressOfIndex ecoefs), ofK (Parameters.addressOfIndex equeries),
        ofK (Parameters.addressOfIndex etabs), gen ^ N, gen ^ odd, gen ^ (n - 1), zeros]
      (Returns []) (oqBound fs name loop s.base N + oqRowsB fs first s.base z odd N)
      (fun _ => oqPops s z slot tie (oqQW qs rows sibs) odd N)

/-- **`OqCompleteDEP` by a tree every node of which satisfies `Qn`.** -/
def OqCompleteDEPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (name loop first : FnId) (s : Oq)
    (Qn : FnId → Val → Prop) : Prop :=
  ∀ (κ : ℕ) (Lin : Main.Layout) (N cd n odd z : ℕ) (ecap eflags ecoefs equeries etabs : ℕ)
    (zeros : E) (rounds : List FoldRound) (slot tie qs eb : ℕ → ℕ) (rows : ℕ → List K)
    (sibs : ℕ → List Digest256), 8 ≤ κ → 1 ≤ n → n ≤ 2 ^ κ → cd ≤ 8 → odd ≤ s.base →
    2 * N + 2 < ordG → rounds.length = s.folds →
    (s.base = 1 → z < l0Zeros ∧ zeros = gen ^ z ∧
      ∀ k < oqCount odd s.base N, (rows k).take z = List.replicate z 0) →
    OqStatic s cd n slot tie qs rows sibs (oqCount odd s.base N) →
    OqLinReg (RegionL Lin) s cd ecap eflags ecoefs equeries etabs slot tie qs eb
      (oqCount odd s.base N) →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      OqLinMem rd s cd (ofK (Parameters.addressOfIndex ecap))
        (ofK (Parameters.addressOfIndex eflags)) (ofK (Parameters.addressOfIndex ecoefs))
        (ofK (Parameters.addressOfIndex equeries)) (ofK (Parameters.addressOfIndex etabs)) rounds
        slot tie qs rows sibs eb (oqCount odd s.base N)) →
    CompleteAtEPE fs cert κ name Lin
      [ofK (Parameters.addressOfIndex ecap), ofK (Parameters.addressOfIndex eflags),
        ofK (Parameters.addressOfIndex ecoefs), ofK (Parameters.addressOfIndex equeries),
        ofK (Parameters.addressOfIndex etabs), gen ^ N, gen ^ odd, gen ^ (n - 1), zeros]
      (Returns []) (oqBound fs name loop s.base N + oqRowsB fs first s.base z odd N)
      (fun _ => oqPops s z slot tie (oqQW qs rows sibs) odd N) Qn

theorem OqCompleteDEPE.toDEP {fs : FnId → ℕ} {cert : FnId → V → ℕ} {name loop first : FnId} {s : Oq}
    {Qn : FnId → Val → Prop} (h : OqCompleteDEPE fs cert name loop first s Qn) :
    OqCompleteDEP fs cert name loop first s :=
  fun κ Lin N cd n odd z ecap eflags ecoefs equeries etabs zeros rounds slot tie qs eb rows sibs h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11 ↦
  (h κ Lin N cd n odd z ecap eflags ecoefs equeries etabs zeros rounds slot tie qs eb rows sibs h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11).toEP

theorem OqCompleteDEP.toDEPE {fs : FnId → ℕ} {cert : FnId → V → ℕ} {name loop first : FnId} {s : Oq}
    (h : OqCompleteDEP fs cert name loop first s) : OqCompleteDEPE fs cert name loop first s fun _ _ ↦ True :=
  fun κ Lin N cd n odd z ecap eflags ecoefs equeries etabs zeros rounds slot tie qs eb rows sibs h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11 ↦
  (h κ Lin N cd n odd z ecap eflags ecoefs equeries etabs zeros rounds slot tie qs eb rows sibs h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11).withEvery fun _ _ _ t _ _ _ _ _ ↦ Tree.every_true t

end
end LeanVM.Guest.B1
