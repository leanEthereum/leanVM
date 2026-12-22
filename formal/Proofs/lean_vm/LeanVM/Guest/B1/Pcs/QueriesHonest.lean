/-
  LeanVM.Guest.B1.Pcs.QueriesHonest

  The honest data of a leanPCS level's walk, as layouts: the words `pcs_queries` and `pcs_path`
  read and write, where they lie, and the entries they pop.
-/

module

public import LeanVM.Guest.B1.Pcs.ShakePlaced
public import LeanVM.Guest.B1.Pcs.RecChain
public import LeanVM.Guest.B1.Pcs.QueriesT
public import LeanVM.Guest.B1.KeccakGkr.WinTab
public import LeanVM.Guest.Pcs.Ties

/-!
# A level's walk, as layouts

`pcs_queries` walks a level's opened queries in the order of their positions. Path `j` has a
record in the function's `links` buffer, a leaf whose node lies in a run of `pcs_leaf`'s frame, and
a run of a `shake_window` or `shake_part` frame for each window it hashes. The placed lemmas give
these as layouts, addresses and words.

* `SubRun L e ws`: the words `ws` lie in the layout `L` from the address `e`, inside one entry;
  `SubRun.reads`, `SubRun.region`: a memory that holds `L` holds them, in `L`'s region.
* `Lvl`: a level's walk: its window count, cap depth, walked paths, queries and folds.
  `Adr`: where its callers' words lie; `Pos`: where its own runs lie.
* `winsWords`, `recTail`, `recWords`, `Lvl.runs`, `Lvl.runW`: a position's windows, a record's
  cells, the runs a path's tie hashes.
* `PathIn L X A P j`: the layout holds what path `j` reads and what it writes outside its own
  block; `pathArgs`, `PathOut`: `pcs_path`'s arguments and results.
* `pathPops`, `iterPops`, `Lvl.popsFrom`: the entries a path, an iteration and the walk pop.
* `placeOf`, `queriesLq`: the level's words `pcs_queries` reads and writes, the layout `Lq` of
  `QueriesPlacedW`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanPcs

@[expose] public noncomputable section

/-! ## Words inside a layout's entry -/

/-- **The words `ws` lie in the layout `L` from the address `e`**, inside one entry. -/
def SubRun (L : Main.Layout) (e : ℕ) (ws : List E) : Prop :=
  ∃ q ∈ L, ∃ k, e = q.1 + k ∧ ws <+: q.2.drop k

theorem SubRun.of_mem {L : Main.Layout} {e : ℕ} {ws : List E} (h : (e, ws) ∈ L) : SubRun L e ws :=
  ⟨(e, ws), h, 0, rfl, List.prefix_rfl⟩

theorem SubRun.mono {L L' : Main.Layout} {e : ℕ} {ws : List E} (h : SubRun L e ws)
    (hL : ∀ q ∈ L, q ∈ L') : SubRun L' e ws :=
  let ⟨q, hq, k, he, hp⟩ := h
  ⟨q, hL q hq, k, he, hp⟩

/-- A part of words that lie in a layout lies in it. -/
theorem SubRun.sub {L : Main.Layout} {e : ℕ} {ws ws' : List E} (h : SubRun L e ws) {k : ℕ}
    (hs : ws' <+: ws.drop k) : SubRun L (e + k) ws' := by
  obtain ⟨q, hq, k0, rfl, t, ht⟩ := h
  refine ⟨q, hq, k0 + k, by omega, hs.trans ?_⟩
  rw [← List.drop_drop, ← ht, List.drop_append]
  exact List.prefix_append _ _

/-- **A memory that holds the layout holds the words.** -/
theorem SubRun.reads {L : Main.Layout} {e : ℕ} {ws : List E} (h : SubRun L e ws) {rd : Reader}
    (hm : MemL rd L) : ReadsAt rd (ptr e) ws := by
  obtain ⟨q, hq, k, rfl, t, ht⟩ := h
  intro i hi
  have hlen : k + i < q.2.length := by
    have := congrArg List.length ht
    rw [List.length_append, List.length_drop] at this
    omega
  have e1 : ws[i] = q.2[k + i] := by
    have h1 : (ws ++ t)[i]? = (q.2.drop k)[i]? := by rw [ht]
    rw [List.getElem?_append_left hi, List.getElem?_drop, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hlen] at h1
    exact Option.some.inj h1
  rw [e1, VerifySub.ptr_add, loadHolds_mul_gen_pow]
  exact hm q hq (k + i) hlen

/-- **The words lie in the layout's region.** -/
theorem SubRun.region {L : Main.Layout} {e : ℕ} {ws : List E} (h : SubRun L e ws) {i : ℕ}
    (hi : i < ws.length) : RegionL L (e + i) := by
  obtain ⟨q, hq, k, rfl, t, ht⟩ := h
  have := congrArg List.length ht
  rw [List.length_append, List.length_drop] at this
  exact ⟨q, hq, by omega, by omega⟩

/-- A load of word `k` of words that lie in a layout. -/
theorem SubRun.load {L : Main.Layout} {e : ℕ} {ws : List E} (h : SubRun L e ws) {rd : Reader}
    (hm : MemL rd L) {k : ℕ} (hk : k < ws.length) : LoadHolds rd (ptr e) k ws[k] :=
  h.reads hm k hk

/-! ## A level's walk and where it lies -/

/-- **A level's walk**, as `pcs_queries` runs it: the level, its count of windows below a cap of
depth `cd`, the walked paths in the order of their positions, each one's query and its row's
fold. -/
structure Lvl where
  /-- The level: `0` hashes rows of `K` words (`pcs_leaf0`). -/
  i : ℕ
  /-- The windows below the cap. -/
  w : ℕ
  /-- The cap's depth. -/
  cd : ℕ
  /-- The walked paths. -/
  ws : List Walked
  /-- Each path's query. -/
  slots : List ℕ
  /-- Each path's row's fold. -/
  folds : List E

/-- The path walked `k`-th. -/
def Lvl.path (X : Lvl) (k : ℕ) : Walked := X.ws.getD k default

/-- The levels path `k` hashes. -/
def Lvl.hashed (X : Lvl) (k : ℕ) : ℕ := (X.path k).tie.hashed (qw * X.w)

/-- **Where the words a level's walk reads of its callers lie**: the exponent tables, the `links`
buffer, the cap's leaves and their flags, the eq table's row, the query records, and each path's
windows' run. -/
structure Adr where
  sqE : ℕ
  linksE : ℕ
  capE : ℕ
  flagsE : ℕ
  eqwE : ℕ
  queriesE : ℕ
  winsE : ℕ → ℕ

/-- Path `k`'s record. -/
def Adr.recE (A : Adr) (k : ℕ) : ℕ := A.linksE + pcsRec * (k + 1)

/-- **Where the walk's own runs lie**, by path: its leaf's run, and the runs of the windows it
hashes. They lie in the frames of the path's callees. -/
structure Pos where
  leafE : ℕ → ℕ
  runE : ℕ → ℕ → ℕ

/-- The placement with path `j`'s runs at `leafA` and `r`. -/
def Pos.set (P : Pos) (j leafA : ℕ) (r : ℕ → ℕ) : Pos :=
  ⟨Function.update P.leafE j leafA, Function.update P.runE j r⟩

/-! ## The words -/

/-- **A position's windows' words**: the `w` windows below a cap of depth `cd`, then the cap
leaf's index, each in the exponent. -/
def winsWords (w cd q : ℕ) : List E :=
  (List.range (w + 1)).map fun k ↦ gen ^ qwVal (qw * w + cd) cd q k

/-- The runs a path that hashes `h` levels keeps: a run a whole window, and one for a part. -/
def runsOfHashed (h : ℕ) : ℕ := (h + (qw - 1)) / qw

/-- The runs path `k` keeps. -/
def Lvl.runs (X : Lvl) (k : ℕ) : ℕ := runsOfHashed (X.hashed k)

/-- **The words of run `v` of a path** that hashes `h` levels at the position `q`, its nodes
`nodes` and siblings `sibs`: a whole window's (`shake_window`), or the part's below the level where
the path stops (`shake_part`). -/
def pathRunW (h q : ℕ) (nodes sibs : List Digest320) (v : ℕ) : List E :=
  if qw * (v + 1) ≤ h then
    shakeRunW (pathWindow q v) qw (nodes.getD (qw * v) default) ((sibs.drop (qw * v)).take qw)
  else
    shakeRunW (pathWindow q v % 2 ^ (h % qw)) (h % qw) (nodes.getD (qw * v) default)
      (sibs.drop (qw * v))

/-- Run `v` of path `k`. -/
def Lvl.runW (X : Lvl) (k v : ℕ) : List E :=
  pathRunW (X.hashed k) (X.path k).leafIndex (X.path k).nodes (X.path k).siblings v

/-- **A record's cells from `REC_WINS`**: the windows pointer, the fold, the leaf pointer and
`g^(the levels not hashed)`. -/
def Lvl.recTail (X : Lvl) (A : Adr) (P : Pos) (k : ℕ) : List E :=
  [ptr (A.winsE k), X.folds.getD k 0, ptr (P.leafE k), gen ^ (qw * X.w - X.hashed k)]

/-- A record's run pointers, the cells past the last run zero. -/
def recHead (runs : List ℕ) : List E :=
  runs.map ptr ++ List.replicate (recWins - runs.length) 0

/-- **A record's `PCS_REC` cells.** -/
def Lvl.recWords (X : Lvl) (A : Adr) (P : Pos) (k : ℕ) : List E :=
  recHead ((List.range (X.runs k)).map (P.runE k)) ++ X.recTail A P k

/-! ## What a path reads -/

/-- The cap leaf a path at position `q` reaches, `w` windows up. -/
def capIdx (w q : ℕ) : ℕ := q / 2 ^ (qw * w)

/-- A tie that hashes the path whole, into the cap. -/
def tieReaches : Tie → Prop
  | .first => True
  | .cap => True
  | _ => False

/-- **The layout holds what path `j` reads, and what it writes outside its own block**: the
tables; the windows, the leaf's node and the record's cells from `REC_WINS` of every path up to
it; the windows pointer `0` of the record before the first; the run pointers and the runs of the
paths before it; under a tie that reaches the cap, the cap leaf's node and its flag. -/
structure PathIn (L : Main.Layout) (X : Lvl) (A : Adr) (P : Pos) (j : ℕ) : Prop where
  tabs : (A.sqE, expTabAllWords) ∈ L
  wins : ∀ k ≤ j, SubRun L (A.winsE k) (winsWords X.w X.cd (X.path k).leafIndex)
  leaf : ∀ k ≤ j, SubRun L (P.leafE k) (digestOdd ((X.path k).nodes.getD 0 default))
  tail : ∀ k ≤ j, SubRun L (A.recE k + recWins) (X.recTail A P k)
  first : SubRun L (A.linksE + recWins) [0]
  ptrs : ∀ k < j, ∀ v < X.runs k, SubRun L (A.recE k + v) [ptr (P.runE k v)]
  runs : ∀ k < j, ∀ v < X.runs k, SubRun L (P.runE k v) (X.runW k v)
  cap : tieReaches (X.path j).tie →
    SubRun L (A.capE + 3 * capIdx X.w (X.path j).leafIndex)
      (digestOdd ((X.path j).nodes.getD (qw * X.w) default)) ∧
    SubRun L (A.flagsE + capIdx X.w (X.path j).leafIndex) [1]

theorem PathIn.mono {L L' : Main.Layout} {X : Lvl} {A : Adr} {P : Pos} {j : ℕ}
    (h : PathIn L X A P j) (hL : ∀ q ∈ L, q ∈ L') : PathIn L' X A P j :=
  ⟨hL _ h.tabs, fun k hk ↦ (h.wins k hk).mono hL, fun k hk ↦ (h.leaf k hk).mono hL,
    fun k hk ↦ (h.tail k hk).mono hL, h.first.mono hL, fun k hk v hv ↦ (h.ptrs k hk v hv).mono hL,
    fun k hk v hv ↦ (h.runs k hk v hv).mono hL,
    fun hr ↦ ⟨((h.cap hr).1).mono hL, ((h.cap hr).2).mono hL⟩⟩

/-- **`pcs_path`'s arguments** at path `j`. -/
def pathArgs (A : Adr) (P : Pos) (j : ℕ) : List E :=
  [ptr (P.leafE j), ptr (A.recE j), ptr (A.linksE + pcsRec * j), ptr A.linksE, gen ^ j,
    ptr A.sqE * gen ^ winTabAt, ptr A.capE, ptr A.flagsE]

/-- **`pcs_path`'s results** at path `j`: `0` returned; its layout the runs of the windows it
hashes, at addresses `r` inside its callees' frames; its demand the record's cells that hold those
addresses. -/
def PathOut (X : Lvl) (A : Adr) (j : ℕ) : ℕ → List E → Main.Layout → Main.Layout → Prop :=
  fun _ rets Lout Ldem ↦ rets = [0] ∧ ∃ r : ℕ → ℕ,
    Lout = (List.range (X.runs j)).map (fun v ↦ (r v, X.runW j v)) ∧
    Ldem = [(A.recE j, (List.range (X.runs j)).map fun v ↦ ptr (r v))]

/-! ## The pops -/

/-- **A path's pops**: under a tie `level`, its owner; then the siblings of the levels it hashes,
from its leaf up. -/
def pathPops (p : Walked) : List Pop :=
  (match p.tie with
    | .level _ => [("pcs_owners", [gen ^ p.owner])]
    | _ => []) ++ shakePops p.siblings

/-- **An iteration's pops**: the query and the tie's number, the row's cells, then the path's. -/
def iterPops (first : Bool) (slot : ℕ) (p : Walked) : List Pop :=
  [("merkle_slots", [gen ^ slot, gen ^ p.tie.code]), ("pcs_rows", Prover.leafCells first p.leaf)] ++
    pathPops p

/-- **The walk's pops from path `j` on.** -/
def Lvl.popsFrom (X : Lvl) (j : ℕ) : List Pop :=
  (List.range' j (X.ws.length - j)).flatMap fun k ↦
    iterPops (decide (X.i = 0)) (X.slots.getD k 0) (X.path k)

theorem Lvl.popsFrom_succ (X : Lvl) {j : ℕ} (hj : j < X.ws.length) :
    X.popsFrom j = iterPops (decide (X.i = 0)) (X.slots.getD j 0) (X.path j) ++
        X.popsFrom (j + 1) := by
  unfold Lvl.popsFrom
  rw [show X.ws.length - j = (X.ws.length - (j + 1)) + 1 by omega, List.range'_succ,
    List.flatMap_cons]

theorem Lvl.popsFrom_end (X : Lvl) : X.popsFrom X.ws.length = [] := by
  unfold Lvl.popsFrom
  rw [Nat.sub_self]
  rfl

/-! ## The level's words -/

/-- **The place of query `s` in the walk**: its index among the queries sorted by position. -/
def placeOf (openings : List Opening) (s : ℕ) : ℕ :=
  ((Prover.pcsOpenedQueries openings).map (·.2)).idxOf s

/-- **What `pcs_queries` reads and writes of the level's memory**: the exponent tables; in the
query records the windows pointers, the marks it writes (each query's place in the walk) and the
folds its leaves write; and each query's windows. -/
def queriesLq (i w cd : ℕ) (openings : List Opening) (alphas : List E) (sqE queriesE : ℕ)
    (winsE : ℕ → ℕ) : Main.Layout :=
  [(sqE, expTabAllWords),
    (queriesE + qWins, (List.range openings.length).map fun s ↦ ptr (winsE s)),
    (queriesE + qMark, (List.range openings.length).map fun s ↦ gen ^ placeOf openings s),
    (queriesE + qFold, openings.map fun o ↦ foldRow (lanesOf (levelBase i) o.leaf) alphas)] ++
  (List.range openings.length).map fun s ↦
    (winsE s, winsWords w cd (openings.getD s default).leafIndex)

end
end LeanVM.Guest.B1.Pcs
