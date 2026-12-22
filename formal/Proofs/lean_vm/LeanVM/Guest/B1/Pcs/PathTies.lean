/-
  LeanVM.Guest.B1.Pcs.PathTies

  What `pcs_path` establishes of one walked path of a leanPCS level, by its tie, and the level's
  walk from its paths one at a time.
-/

module

public import LeanVM.Guest.B1.Pcs.Paths
public import LeanVM.Guest.B1.Pcs.Frames
public import LeanVM.Protocol.Pcs.AgreeOwnedHonest
public import LeanVM.Guest.B1.Opening.WalkPath

/-!
# A walked path of a leanPCS level, by its tie

`pcs_queries` walks a level's queries one at a time. For the `j`-th it has the leaf's node, the
position's windows and the row's fold in the path's record, then calls
`pcs_path(leaf, rec, prev, links, xi, tabs, cap, flags)` at the tie `c` the prover hints.

* `PathRecOf`: a walked path's record as later paths read it, on `PathRecAt`, `WinsRun`, `NodeIf`
  and `RunIf`; `WalkRecs`: the records of the paths walked so far;
* `MeaningPcsSameDigest`: `pcs_same_digest`, a node's cells and a sibling's are one digest;
* `PathPre`, `PathAt`: what `pcs_path` starts from at the `j`-th path, and what it establishes of
  a walked path; `pathOf`: the walked path of the guest's cells; `WalkedIf`: the window walk at
  given siblings;
* **`MeaningPcsPath c w cd`**: from `PathPre` there is a walked path of tie `c` of which `PathAt`
  holds: it passes the guest's checks among the paths before it (`Walked.Ok`) and its record is
  the one at `rec`;
* `partsAt_of_windows`: two positions whose windows part at bit `b` of window `i` part at level
  `qw · i + b`; `tieLevel`: the level of a tie `d` levels below the cap's leaves;
* **`meaningPcsQueries_of_paths`**: the level's walk from its paths one at a time.
-/

@[expose] public section

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

/-! ## A walked path's record -/

/-- A position's windows as `decode_query_windows` leaves them at `wins`, `w` below a cap of depth
`cd` then the cap leaf's index: every word read there is the window's, in the exponent
(`QueryRecsOk`). -/
def WinsRun (rd : Reader) (wins : E) (q w cd : ℕ) : Prop :=
  FrameRun rd wins (w + 1) fun i ↦ gen ^ qwVal (qw * w + cd) cd q i

/-- **The record of the walked path `p` lies at `rec`**, of a level of `w` windows below a cap of
depth `cd`, its row's fold `fold`: the windows of its position, its fold, its leaf's node, the
levels it does not hash, and for each window it hashes a run from its node there along its
siblings of that window. The leaf's node and the runs are what loads through their pointers read
(`NodeIf`, `RunIf`): the pointers are addresses of frame runs. The runs cover exactly the levels
the path hashes, and the path holds one sibling for each of them, so a level its `rest` says it
hashed has its sibling in the window's run. -/
def PathRecOf (rd : Reader) (w cd : ℕ) (rec : E) (p : Walked) (fold : E) : Prop :=
  ∃ r : PathRec, PathRecAt rd rec r ∧ r.fold = fold ∧
    r.rest = qw * w - p.tie.hashed (qw * w) ∧ WinsRun rd r.wins p.leafIndex w cd ∧
    NodeIf rd r.leaf (p.nodes.getD 0 default) ∧
    r.runs.length * qw < p.tie.hashed (qw * w) + qw ∧ p.tie.hashed (qw * w) ≤ r.runs.length * qw ∧
    (∀ i (hi : i < r.runs.length), RunIf rd r.runs[i] (p.nodes.getD (qw * i) default)
      (pathWindow p.leafIndex i) ((p.siblings.drop (qw * i)).take qw)) ∧
    p.siblings.length = p.tie.hashed (qw * w)

/-- The records of the paths walked so far lie in `links`, each with its row's fold. -/
def WalkRecs (rd : Reader) (w cd : ℕ) (links : E) (ws : List Walked) (folds : List E) : Prop :=
  ∀ k (hk : k < ws.length), PathRecOf rd w cd (pathRecPtr links k) ws[k] (folds.getD k 0)

/-! ## The roles -/

/-- **`pcs_same_digest(n0, n1, n2, s0, s1, s2)`**: a node's three cells (`digestOdd`) and a
sibling's, its even cells `0`, `1` and `2`, are one digest. -/
def MeaningPcsSameDigest : List E → List E → Prop
  | [n0, n1, n2, s0, s1, s2], rets => rets = [] ∧
      ∀ d d' : Digest320, [n0, n1, n2] = digestOdd d → [s0, s1, s2] = digestEven d' → d = d'
  | _, _ => False

/-- **What `pcs_path` starts from**, at the `j`-th path of a level of `w` windows below a cap of
depth `cd`: `xi = g^j`, the records of the `j` paths `ws` before it lie in `links` after a record
whose windows pointer is `0`, and the path's record at `rec` holds its position's windows, its
row's fold and its leaf's node. The record with the windows pointer `0` is what makes a path
before exist under every tie but the first: each of them loads through the previous record's
windows. -/
structure PathPre (w cd : ℕ) (rd : Reader) (leaf rec prev links xi tabs : E) (j : ℕ)
    (ws : List Walked) (folds : List E) (q : ℕ) (row : List K) (wins fold : E) : Prop where
  len : ws.length = j
  hxi : xi = gen ^ j
  lt : j < ordG
  hrec : rec = pathRecPtr links j
  hprev : prev = links * gen ^ (pcsRec * j)
  first : LoadHolds rd links recWins 0
  recs : WalkRecs rd w cd links ws folds
  inTree : ∀ p ∈ ws, p.leafIndex < 2 ^ (qw * w + cd)
  pos : q < 2 ^ (qw * w + cd)
  split : SplitTabs rd tabs
  node : NodeIf rd leaf (leafDigest row)
  winsAt : LoadHolds rd rec recWins wins
  winsRun : WinsRun rd wins q w cd
  foldAt : LoadHolds rd rec recFold fold
  leafAt : LoadHolds rd rec recLeaf leaf

/-- **What `pcs_path` establishes of the walked path `p`**, the `j`-th among `ws`: it passes the
guest's checks among `ws` and itself (`Walked.Ok`), its record is the one at `rec`, and under the
tie at one position its fold is that of the path before. -/
def PathAt (w cd : ℕ) (rd : Reader) (rec cap flags : E) (j : ℕ) (ws : List Walked)
    (folds : List E) (fold : E) (p : Walked) : Prop :=
  p.Ok treeHash (capLeafAt rd cap) (capLeafFlag rd flags) (qw * w) (qw * w + cd) (ws ++ [p]) j ∧
    PathRecOf rd w cd rec p fold ∧ (p.tie = .same → ∃ k, j = k + 1 ∧ fold = folds.getD k 0)

/-- **The walked path of the guest's cells**: the position `q`, the row `row`, the tie of number
`c`, the owner `o` and the siblings `sibs` of the levels it hashes, of `w` windows below the
cap. -/
def pathOf (w c o q : ℕ) (row : List K) (sibs : List Digest320) : Walked :=
  walkedBy treeHash (qw * w) (Tie.ofCode c) o ⟨q, row, sibs⟩

/-- **The window walk at the siblings `sibs`** (what `MeaningPcsWalkIf` gives of the siblings it
names): `w` windows of them, the node above read through `top`, each window's run in `rec`. -/
def WalkedIf (rd : Reader) (w : ℕ) (d : Digest320) (q : ℕ) (rec top : E)
    (sibs : List Digest320) : Prop :=
  sibs.length = qw * w ∧ NodeIf rd top (climbNode d q sibs (qw * w)) ∧
    ∀ i < w, ∃ run : E, LoadHolds rd rec i run ∧
      RunIf rd run (climbNode d q sibs (qw * i)) (pathWindow q i) ((sibs.drop (qw * i)).take qw)

/-- **`pcs_path(leaf, rec, prev, links, xi, tabs, cap, flags)`** at the tie `c`, of a level of `w`
windows below a cap of depth `cd`. From `PathPre`, there is a walked path at that position, of that
row and of tie `c`, of which `PathAt` holds. -/
def MeaningPcsPath (c w cd : ℕ) (rd : Reader) : List E → List E → Prop
  | [leaf, rec, prev, links, xi, tabs, cap, flags], rets => rets = [0] ∧
      ∀ (j : ℕ) (ws : List Walked) (folds : List E) (q : ℕ) (row : List K) (wins fold : E),
        PathPre w cd rd leaf rec prev links xi tabs j ws folds q row wins fold →
        ∃ p : Walked, p.leafIndex = q ∧ p.leaf = row ∧ p.tie = Tie.ofCode c ∧
          PathAt w cd rd rec cap flags j ws folds fold p
  | _, _ => False

/-! ## Positions and windows -/

theorem qw_eq : qw = 6 := by decide

/-- **The level of a tie**: `d` levels below the cap's leaves of a path of `w` windows is bit
`qw - 1 - d % qw` of window `w - 1 - d / qw`. -/
theorem tieLevel {w d : ℕ} (hd : d < qw * w) :
    qw * (w - 1 - d / qw) + (qw - 1 - d % qw) = qw * w - 1 - d ∧ w - 1 - d / qw < w ∧
      qw - 1 - d % qw < qw := by
  rw [qw_eq] at hd ⊢
  omega

/-- **Two positions whose windows part at bit `b` of window `i` part at level `qw · i + b`**: the
same windows above window `i` and the same cap leaf, the same bits of window `i` above `b`, which
is `0` in the first and `1` in the second. -/
theorem partsAt_of_windows {q q' w i b : ℕ} (hi : i < w) (hb : b < qw)
    (habove : ∀ j, i < j → j < w → pathWindow q' j = pathWindow q j)
    (hcap : q' / 2 ^ (qw * w) = q / 2 ^ (qw * w))
    (h1 : pathWindow q' i / 2 ^ b % 2 = 1) (h0 : pathWindow q i / 2 ^ b % 2 = 0)
    (he : pathWindow q' i / 2 ^ (b + 1) = pathWindow q i / 2 ^ (b + 1)) :
    PartsAt (qw * i + b) q q' := by
  have e64 : ∀ k : ℕ, (2 : ℕ) ^ (6 * k) = 64 ^ k := fun k ↦ by rw [pow_mul]; norm_num
  have hw : ∀ x k : ℕ, pathWindow x k = x / 64 ^ k % 64 := fun x k ↦ by
    rw [pathWindow, qw_eq, e64, show (2 : ℕ) ^ 6 = 64 from rfl]
  simp only [hw] at habove h1 h0 he
  rw [qw_eq] at hb hcap ⊢
  rw [e64] at hcap
  exact tiedAt_of_windows hi hb habove hcap h1 h0 he

/-! ## The walk, a path at a time -/

/-- **The level's walk from its paths one at a time**: each path passes the guest's checks among
the paths up to it and opens a query, and a path at the position of the one before has its
fold. -/
theorem meaningPcsQueries_of_paths {base folds w cd n : ℕ} {rd : Reader} {ws : List Walked}
    {leaves reached eqw queries tabs : E} (hlen : ws.length = n) {slots : List ℕ}
    (hsl : slots.length = n)
    (hok : ∀ j (hj : j < ws.length), ws[j].Ok treeHash (capLeafAt rd leaves)
      (capLeafFlag rd reached) (qw * w) (qw * w + cd) (ws.take (j + 1)) j)
    (hopens : ∀ j < n, PcsPathOpens base folds n rd queries eqw j (slots.getD j 0)
      (ws.getD j default))
    (hsame : ∀ j, j + 1 < n → (ws.getD (j + 1) default).tie = .same →
      ∀ alphas : List E, alphas.length = folds → EqwAt rd eqw alphas →
        foldRow (lanesOf base (ws.getD (j + 1) default).leaf) alphas =
          foldRow (lanesOf base (ws.getD j default).leaf) alphas) :
    MeaningPcsQueries base folds w cd n rd ws [leaves, reached, eqw, queries, tabs, gen ^ n]
      [0] :=
  ⟨rfl, rfl, hlen, fun j p hp ↦ by
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hp
      exact (hok j hj).of_take treeHash,
    slots, hsl, hopens, hsame⟩

end LeanVM.Guest.B1.Pcs

end
