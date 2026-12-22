/-
  LeanVM.Guest.B1.Pcs.QueriesPlacedDefs

  What the placed lemmas of `pcs_queries` and its loop are stated on: the words an iteration reads,
  the boundaries they take, and the tools to compose them.
-/

module

public import LeanVM.Guest.B1.Pcs.QueriesHonest
public import LeanVM.Guest.B1.Pcs.Loads
public import LeanVM.Guest.B1.Pcs.PathT
public import LeanVM.Guest.B1.Pcs.Witness
public import LeanVM.Guest.B1.Common.Demands
public import LeanVM.Guest.B1.KeccakGkr.FlatGBE
public import LeanVM.Guest.B1.Tables.FlatAt

/-!
# `pcs_queries`' loop, placed: the statements' vocabulary

* `WalkIn L X A P ews j`: the layout holds what the iterations from `j` on read of their callers
  and of the paths before `j`.
* `loopArgs`, `LoopOut`: the loop's arguments and results at an iteration: nothing returned, no
  layout, its demand the records from its own on (they hold addresses inside its block).
* `iterLoads`: the words an iteration's own statements load.
* The boundaries, as named hypotheses: `LeafPlacedHyp` (the leaves' placed lemma, P14b's text),
  `PathPlacedHyp` (`pcs_path`'s), `IterHonest` (the iteration's honest valuation, on the relation).
* `CompleteAtDem.monoN`, `CompleteAtLRDem.monoN`: a weaker predicate on the valid trees of the
  function.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanPcs

@[expose] public noncomputable section

/-! ## Predicates on the function's valid trees -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- `CompleteAtDem` for a predicate weaker on the function's valid trees, within a larger bound. -/
theorem CompleteAtDem.monoN {κ : ℕ} {f : FnId} {Lin : ℕ → Main.Layout} {args : List E}
    {Out : ℕ → List E → Main.Layout → Main.Layout → Prop} {T T' : Reader → Tree → Prop} {B B' : ℕ}
    (h : CompleteAtDem fs cert κ f Lin args Out T B) (hB : B ≤ B')
    (hT : ∀ rd t rets, t.name = f → t.Valid coreProgram rd args rets → T rd t → T' rd t) :
    CompleteAtDem fs cert κ f Lin args Out T' B' := fun fp ↦
  let ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, Ldem, hn.trans hB, ho, hw, hd, fun rd hl hm ↦
    let ⟨t, ht, hTt⟩ := hr rd hl hm
    ⟨t, ht, hT rd t rets ht.1 ht.2.1 hTt⟩⟩

/-- `CompleteAtLRDem` for a predicate weaker on the function's valid trees. -/
theorem CompleteAtLRDem.monoN {κ : ℕ} {f : FnId} {Lin : ℕ → Main.Layout} {args : List E}
    {Out : ℕ → List E → Main.Layout → Main.Layout → Prop} {T T' : Reader → Tree → Prop} {B : ℕ}
    {Bd : ℕ → Prop} (h : CompleteAtLRDem fs cert κ f Lin args Out T B Bd)
    (hT : ∀ rd t rets, t.name = f → t.Valid coreProgram rd args rets → T rd t → T' rd t) :
    CompleteAtLRDem fs cert κ f Lin args Out T' B Bd := fun fp c hc ↦
  let ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp c hc
  ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, fun rd hl hm ↦
    let ⟨t, ht, hTt⟩ := hr rd hl hm
    ⟨t, ht, hT rd t rets ht.1 ht.2.1 hTt⟩⟩

/-! ## What the iterations read -/

/-- **The layout holds what the iterations from `j` on read**: the tables and the eq table's row;
the windows pointer `0` of the record before the first; of every query its windows pointer, its
mark (the path's place in the walk) and its fold; every path's windows; the cap leaf and flag of
every path whose tie reaches the cap; and of the paths before `j` their leaf's node, their record's
cells from `REC_WINS`, their run pointers and their runs. -/
structure WalkIn (L : Main.Layout) (X : Lvl) (A : Adr) (P : Pos) (ews : List E) (j : ℕ) : Prop where
  tabs : (A.sqE, expTabAllWords) ∈ L
  eqw : (A.eqwE, ews) ∈ L
  first : SubRun L (A.linksE + recWins) [0]
  qwins : ∀ k < X.ws.length, SubRun L (A.queriesE + X.slots.getD k 0 + qWins) [ptr (A.winsE k)]
  qmark : ∀ k < X.ws.length, SubRun L (A.queriesE + X.slots.getD k 0 + qMark) [gen ^ k]
  qfold : ∀ k < X.ws.length, SubRun L (A.queriesE + X.slots.getD k 0 + qFold) [X.folds.getD k 0]
  wins : ∀ k < X.ws.length, SubRun L (A.winsE k) (winsWords X.w X.cd (X.path k).leafIndex)
  cap : ∀ k < X.ws.length, tieReaches (X.path k).tie →
    SubRun L (A.capE + 3 * capIdx X.w (X.path k).leafIndex)
      (digestOdd ((X.path k).nodes.getD (qw * X.w) default)) ∧
    SubRun L (A.flagsE + capIdx X.w (X.path k).leafIndex) [1]
  leaf : ∀ k < j, SubRun L (P.leafE k) (digestOdd ((X.path k).nodes.getD 0 default))
  tail : ∀ k < j, SubRun L (A.recE k + recWins) (X.recTail A P k)
  ptrs : ∀ k < j, ∀ v < X.runs k, SubRun L (A.recE k + v) [ptr (P.runE k v)]
  runs : ∀ k < j, ∀ v < X.runs k, SubRun L (P.runE k v) (X.runW k v)

theorem WalkIn.mono {L L' : Main.Layout} {X : Lvl} {A : Adr} {P : Pos} {ews : List E} {j : ℕ}
    (h : WalkIn L X A P ews j) (hL : ∀ q ∈ L, q ∈ L') : WalkIn L' X A P ews j :=
  ⟨hL _ h.tabs, hL _ h.eqw, h.first.mono hL, fun k hk ↦ (h.qwins k hk).mono hL,
    fun k hk ↦ (h.qmark k hk).mono hL, fun k hk ↦ (h.qfold k hk).mono hL,
    fun k hk ↦ (h.wins k hk).mono hL,
    fun k hk hr ↦ ⟨((h.cap k hk hr).1).mono hL, ((h.cap k hk hr).2).mono hL⟩,
    fun k hk ↦ (h.leaf k hk).mono hL, fun k hk ↦ (h.tail k hk).mono hL,
    fun k hk v hv ↦ (h.ptrs k hk v hv).mono hL, fun k hk v hv ↦ (h.runs k hk v hv).mono hL⟩

/-- **The loop's arguments** at iteration `j` of `n`. -/
def loopArgs (A : Adr) (n j : ℕ) : List E :=
  [gen ^ j, gen ^ n, ptr A.linksE, ptr A.queriesE, gen ^ (n - 1), ptr A.eqwE,
    ptr A.sqE * gen ^ winTabAt, ptr A.capE, ptr A.flagsE]

/-- **The loop's results from iteration `j` of `n`**: nothing returned, no layout; its demand the
`PCS_REC · (n - j)` cells of the records from path `j`'s on. -/
def LoopOut (A : Adr) (n j : ℕ) : ℕ → List E → Main.Layout → Main.Layout → Prop :=
  fun _ rets Lout Ldem ↦ rets = [] ∧ Lout = [] ∧
    ∃ W : List E, W.length = pcsRec * (n - j) ∧ Ldem = [(A.recE j, W)]

/-- **The words iteration `j`'s own statements load**: the query's mark, windows pointer and fold,
and the record's windows pointer, fold and leaf pointer, which it writes. -/
def iterLoads (X : Lvl) (A : Adr) (P : Pos) (j : ℕ) : Loads :=
  [(ptr (A.queriesE + X.slots.getD j 0), qMark, gen ^ j),
    (ptr (A.queriesE + X.slots.getD j 0), qWins, ptr (A.winsE j)),
    (ptr (A.linksE + pcsRec * j), pcsRec + recWins, ptr (A.winsE j)),
    (ptr (A.queriesE + X.slots.getD j 0), qFold, X.folds.getD j 0),
    (ptr (A.linksE + pcsRec * j), pcsRec + recFold, X.folds.getD j 0),
    (ptr (A.linksE + pcsRec * j), pcsRec + recLeaf, ptr (P.leafE j))]

/-! ## The boundaries -/

/-- **The leaves' placed lemma** (the leaves' package's, in its text): on the eq table's row and
the query's fold cell, which it writes, `pcs_leaf` returns the address `fp + off` of the run of its
frame that holds the leaf's node, `leafRun row`, by a tree that pops the row's cells and is exact,
within its frame. -/
def LeafPlacedHyp (X : Lvl) (ews : List E) (leafRun : List K → List E) (off : ℕ) : Prop :=
  ∀ (j : ℕ) (eqwE queryE : ℕ) (Lin : Main.Layout), j < X.ws.length → (eqwE, ews) ∈ Lin →
    (queryE + qFold, [X.folds.getD j 0]) ∈ Lin →
    CompleteAtFBT LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 (leafFn X.i) (fun _ ↦ Lin)
      [ptr eqwE, ptr queryE]
      (fun fp rets Lout ↦ rets = [ptr (fp + off)] ∧ Lout = [(fp + off, leafRun (X.path j).leaf)])
      (PopsExact [("pcs_rows", Prover.leafCells (decide (X.i = 0)) (X.path j).leaf)])
      (LeanVM.Guest.B2C.fs (leafFn X.i))

/-- **`pcs_path`'s placed lemma**: on a layout that holds what path `j` reads, at the path's tie,
it returns `0` and its shake calls' runs, demands the record's run pointers, pops the path's
entries and is exact, within `B j` words. -/
def PathPlacedHyp (X : Lvl) (B : ℕ → ℕ) : Prop :=
  ∀ (j : ℕ) (A : Adr) (P : Pos) (L : Main.Layout), j < X.ws.length → PathIn L X A P j →
    CompleteAtDem LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16
      (pcsPathName (X.path j).tie.code X.w) (fun _ ↦ L) (pathArgs A P j) (PathOut X A j)
      (PopsExact (pathPops (X.path j))) (B j)

/-- **The iteration's honest valuation** (the relation level's): on a memory that holds the
iteration's loads there is a valuation of the loop's parameters at which its statements before the
next call hold, their loads among `iterLoads`, and whose words at the slot, the tie, the calls and
the guard are the honest ones. -/
def IterHonest (X : Lvl) (n : ℕ) : Prop :=
  ∀ (j : ℕ) (A : Adr) (P : Pos) (rd : Reader), j < n → LowDef 16 rd →
    ∃ σ : Val, pqLoopParams.map σ = loopArgs A n j ∧
      BlockIn (fun _ _ _ ↦ True) rd σ (iterLoads X A P j) (pqLoopA (levelBase X.i) X.w) ∧
      (LoadsHeld rd (iterLoads X A P j) → ∀ loop : FnId,
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (pqLoopT (levelBase X.i) X.w loop) False
          (fun r ↦ r = [])) ∧
      (∀ s ∈ pqLoopA (levelBase X.i) X.w, DispOk σ s) ∧
      σ (.n pqSlot) = gen ^ X.slots.getD j 0 ∧ σ pqTie = gen ^ (X.path j).tie.code ∧
      [pqEqw, pqQuery].map σ = [ptr A.eqwE, ptr (A.queriesE + X.slots.getD j 0)] ∧
      σ pqLeaf = ptr (P.leafE j) ∧ pqPathArgs.map σ = pathArgs A P j ∧ σ pqTied = 0 ∧
      (σ (.n (pqW + 11)) ≠ 0 ↔ j + 1 < n) ∧
      (pqNextArgs (pqW + 9)).map σ = loopArgs A n (j + 1)

end
end LeanVM.Guest.B1.Pcs
