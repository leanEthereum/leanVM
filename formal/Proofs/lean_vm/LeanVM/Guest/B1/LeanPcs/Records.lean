/-
  LeanVM.Guest.B1.LeanPcs.Records

  The records the in-guest leanPCS verifier keeps in memory: their cells, in one place, and what it
  is for a record to lie at a pointer.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Shape
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.LeanPcs.Hashes
public import LeanVM.Protocol.LeanPcs.RunWithHash
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# The records of the leanPCS verifier

`verify_lean_pcs_statement` and the functions under it (`LeanVM/Guest/Program/`) pass their state
through records in memory. Each record is here a structure of what it holds, with a predicate that
reads it at a pointer. Every offset is the guest's constant (`guest_const%`), and every cell layout
is one definition of this module, so a change of layout in the guest is a change here alone.

* **A digest's cells.** A SHAKE256-320 digest `(d0 … d4)` lies in three cells in the odd layout,
  `(0, d0) (d1, d2) (d3, d4)` (`digestOdd`: what a `KECCAK` writing its state in that layout leaves,
  `NodeAt`), in the even layout `(d0, d1) (d2, d3) (d4, 0)` (`digestEven`), as a hinted sibling in a
  window's run, its even cells `0`, `2`, `1` (`digestSib`), or as five words of `K`
  (`digestLanes`).
* **The claim record** (`ClaimRec`, `ClaimRecAt`, `LEAN_PCS_CLAIM_REC` cells, `lean_pcs_claim`): the root's
  five lanes, the out-of-domain value, the value, the transcript seed (the SHAKE256-320 hash of the
  claim's bytes, even layout) and the claim's `40`-byte hash's five lanes. `claimRecOf` is the
  record of a claim on a commitment.
* **The shape record** (`ShapeAt`, `lean_pcs_shape`): `LEAN_PCS_HEAD` head cells (`ShapeHeadAt`), then a
  level's `LEAN_PCS_LS` cells (`LevelShapeAt`), each a count in the exponent, in the numbers of
  `LeanPcs/Shape.lean`.
* **The level record** (`LEAN_PCS_LV` cells, `lean_pcs_level`, `lean_pcs_final`, `lean_pcs_glued`): what a level starts
  from (`LevelStart`, `LevelStartAt`: the sponge's pointer, the stream's cursor, the claim and its
  tree's root as the two scalars the transcript carries) and what the terminal check reads of it
  (`LevelGlue`, `LevelGlueAt`: its queries' pointer, its batching challenge, that challenge's
  inverse, the scale and its out-of-domain point's pointer).
* **The query record** is the stacked opening's (`LeanVM.Guest.QueryRecord`: `qWins`, `qFold`),
  one a query in the level's `queries` buffer.
* **The path record** (`PathRec`, `PathRecAt`, `LEAN_PCS_REC` cells, `lean_pcs_queries`): the runs of the
  windows the path hashes, its position's windows, its row's fold, its leaf's node and the levels
  below the cap it does not hash.
* **A window's run** (`RunAt`, `shake_levels`): a block of `LEAN_PCS_BLK` cells a level, block `r` the
  node entering level `r` then, from `LEAN_PCS_SIB`, the level's sibling; the block after the last
  level's is the node above (`climbNode`).
-/

@[expose] public section

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes climbWithHash)
open _root_.LeanPcs

/-! ## The offsets -/

/-- `LEAN_PCS_CLAIM_REC`: the cells of a claim's record. -/
abbrev leanPcsClaimRec : ℕ := guest_const% LEAN_PCS_CLAIM_REC

/-- `LEAN_PCS_HEAD`: the head cells of the shape record. -/
abbrev leanPcsHead : ℕ := guest_const% LEAN_PCS_HEAD

/-- `SH_MID`, `SH_YR`, `SH_REST`: the shape record's head. -/
abbrev shMid : ℕ := guest_const% SH_MID
abbrev shYr : ℕ := guest_const% SH_YR
abbrev shRest : ℕ := guest_const% SH_REST

/-- `LEAN_PCS_LS`: a level's cells in the shape record. -/
abbrev leanPcsLs : ℕ := guest_const% LEAN_PCS_LS

/-- `LS_*`: a level's cells in the shape record. -/
abbrev lsQ : ℕ := guest_const% LS_Q
abbrev lsQb : ℕ := guest_const% LS_QB
abbrev lsQr : ℕ := guest_const% LS_QR
abbrev lsSqz : ℕ := guest_const% LS_SQZ
abbrev lsGrind : ℕ := guest_const% LS_GRIND
abbrev lsPair : ℕ := guest_const% LS_PAIR
abbrev lsW : ℕ := guest_const% LS_W
abbrev lsMusel : ℕ := guest_const% LS_MUSEL
abbrev lsMu : ℕ := guest_const% LS_MU
abbrev lsCap : ℕ := guest_const% LS_CAP

/-- `LEAN_PCS_LV`: a level's cells in the opening's chain. -/
abbrev leanPcsLv : ℕ := guest_const% LEAN_PCS_LV

/-- `LV_*`: a level's cells in the opening's chain. -/
abbrev lvFs : ℕ := guest_const% LV_FS
abbrev lvCursor : ℕ := guest_const% LV_CURSOR
abbrev lvClaim : ℕ := guest_const% LV_CLAIM
abbrev lvRootLo : ℕ := guest_const% LV_ROOT_LO
abbrev lvRootHi : ℕ := guest_const% LV_ROOT_HI
abbrev lvQueries : ℕ := guest_const% LV_QUERIES
abbrev lvLam : ℕ := guest_const% LV_LAM
abbrev lvLamInv : ℕ := guest_const% LV_LAM_INV
abbrev lvScale : ℕ := guest_const% LV_SCALE
abbrev lvOod : ℕ := guest_const% LV_OOD

/-- `LEAN_PCS_BLK`: a level's cells in a window's run. -/
abbrev leanPcsBlk : ℕ := guest_const% LEAN_PCS_BLK

/-- `LEAN_PCS_SIB`: where a level's sibling starts in its block. -/
abbrev leanPcsSib : ℕ := guest_const% LEAN_PCS_SIB

/-- `LEAN_PCS_TOP`: where the node above a whole window starts in its run. -/
abbrev leanPcsTop : ℕ := guest_const% LEAN_PCS_TOP

/-- `LEAN_PCS_REC`: the cells of a path's record. -/
abbrev leanPcsRec : ℕ := guest_const% LEAN_PCS_REC

/-- `REC_*`: a path's record past its windows' runs. -/
abbrev recWins : ℕ := guest_const% REC_WINS
abbrev recFold : ℕ := guest_const% REC_FOLD
abbrev recLeaf : ℕ := guest_const% REC_LEAF
abbrev recRest : ℕ := guest_const% REC_REST

/-! ## A digest's cells -/

/-- A digest in the odd layout, `(0, d0) (d1, d2) (d3, d4)`: a node as a `KECCAK` leaves it. -/
def digestOdd (d : Digest320) : List E :=
  [E.ofLimbs 0 (K.ofLane d[0]) 0, E.ofLimbs (K.ofLane d[1]) (K.ofLane d[2]) 0,
    E.ofLimbs (K.ofLane d[3]) (K.ofLane d[4]) 0]

/-- A digest in the even layout, `(d0, d1) (d2, d3) (d4, 0)`. -/
def digestEven (d : Digest320) : List E :=
  [E.ofLimbs (K.ofLane d[0]) (K.ofLane d[1]) 0, E.ofLimbs (K.ofLane d[2]) (K.ofLane d[3]) 0,
    E.ofLimbs (K.ofLane d[4]) 0 0]

/-- A hinted sibling in a window's run: its even cells `0`, `2` and `1`. -/
def digestSib (d : Digest320) : List E :=
  [E.ofLimbs (K.ofLane d[0]) (K.ofLane d[1]) 0, E.ofLimbs (K.ofLane d[4]) 0 0,
    E.ofLimbs (K.ofLane d[2]) (K.ofLane d[3]) 0]

/-- A digest as five words of `K`. -/
def digestLanes (d : Digest320) : List E := d.toList.map fun w ↦ ofK (K.ofLane w)

/-- **The node `d` lies at `p`**, in the odd layout. -/
def NodeAt (rd : Reader) (p : E) (d : Digest320) : Prop := ReadsAt rd p (digestOdd d)

/-- A leaf's digest: SHAKE256-320 of its words' bytes. -/
def leafDigest (leaf : List K) : Digest320 := shake256_320 (leaf.flatMap K.toBytes)

/-- The node a path reaches after its first `l` levels, from `node` at the position `q`. -/
def climbNode (node : Digest320) (q : ℕ) (sibs : List Digest320) (l : ℕ) : Digest320 :=
  Id.run (climbWithHash (m := Id) (shake256_320With (M := Id) keccakF1600) node q (sibs.take l))

/-! ## The claim record -/

/-- **A claim's record** (`lean_pcs_claim`'s `out`). -/
structure ClaimRec where
  /-- The commitment's root. -/
  root : Digest320
  /-- The commitment's out-of-domain value. -/
  oodValue : E
  /-- The claimed value. -/
  value : E
  /-- The transcript seed: the SHAKE256-320 hash of the claim's bytes. -/
  seed : Digest320
  /-- The claim's `40`-byte hash, tagged `leanPCS-claim`, as five words. -/
  hash : Digest320

/-- A claim record's `LEAN_PCS_CLAIM_REC` cells: the root's five lanes, the out-of-domain value, the
value, the seed in the even layout, the hash's five lanes. -/
def ClaimRec.cells (c : ClaimRec) : List E :=
  digestLanes c.root ++ [c.oodValue, c.value] ++ digestEven c.seed ++ digestLanes c.hash

theorem ClaimRec.length_cells (c : ClaimRec) : c.cells.length = leanPcsClaimRec := by
  simp [ClaimRec.cells, digestLanes, digestEven]

/-- **The claim record `c` lies at `p`.** -/
def ClaimRecAt (rd : Reader) (p : E) (c : ClaimRec) : Prop := ReadsAt rd p c.cells

/-- Where a claim record's hash starts: the five cells `lean_pcs_claim_opening_proof` copies out. -/
def claimHashAt : ℕ := 10

/-- **The record of the claim `claim`.** -/
def claimRecOf (claim : LeanPcs.Claim) : ClaimRec where
  root := claim.commitment.root
  oodValue := claim.commitment.ood
  value := claim.value
  seed := shake256_320 claim.encode
  hash := digestOfBytes (h40 "leanPCS-claim".toUTF8.toList claim.encode)

/-! ## The shape record -/

/-- **The shape record's head** for `2^n` words: `g^(levels - 2)`, `g^(the final polynomial's
variables - 1)` and `g^(n - LEAN_PCS_FOLD_0)`. -/
def ShapeHeadAt (rd : Reader) (shape : E) (n : ℕ) : Prop :=
  LoadHolds rd shape shMid (gen ^ (levelCount n - 2)) ∧
    LoadHolds rd shape shYr (gen ^ (residualVars n - 1)) ∧
    LoadHolds rd shape shRest (gen ^ (n - leanPcsFold0))

/-- **Level `i`'s cells of the shape record** for `2^n` words, at `ls`: its queries, whole and by
batches of `RES_BATCH`, its squeezes less two, its fold grind, its pair, its windows less one, its
cap's depth from `LEAN_PCS_CAP_MIN`, and, before the final level, the variables it leaves, from
`LEAN_PCS_LEVEL_MU_MIN` and whole. -/
def LevelShapeAt (rd : Reader) (ls : E) (n i : ℕ) : Prop :=
  LoadHolds rd ls lsQ (gen ^ levelQueries n i) ∧
    LoadHolds rd ls lsQb (gen ^ (levelQueries n i / leanPcsResBatch)) ∧
    LoadHolds rd ls lsQr (gen ^ (levelQueries n i % leanPcsResBatch)) ∧
    LoadHolds rd ls lsSqz (gen ^ (levelSqueezes n i - 2)) ∧
    LoadHolds rd ls lsGrind (gen ^ levelFoldGrind n i) ∧
    LoadHolds rd ls lsPair (gen ^ levelPair n i) ∧
    LoadHolds rd ls lsW (gen ^ (levelWindows n i - 1)) ∧
    LoadHolds rd ls lsCap (gen ^ (levelCapDepth n i - leanPcsCapMin)) ∧
    (i + 1 < levelCount n →
      LoadHolds rd ls lsMusel (gen ^ (levelVars n i - leanPcsMuMin)) ∧
        LoadHolds rd ls lsMu (gen ^ levelVars n i))

/-- Where level `i`'s cells start in the shape record at `shape`. -/
def levelShapePtr (shape : E) (i : ℕ) : E := shape * gen ^ (leanPcsHead + leanPcsLs * i)

/-- **The shape record of `2^n` words lies at `shape`**: its head and each of its levels'. -/
def ShapeAt (rd : Reader) (shape : E) (n : ℕ) : Prop :=
  ShapeHeadAt rd shape n ∧ ∀ i < levelCount n, LevelShapeAt rd (levelShapePtr shape i) n i

/-! ## The level record -/

/-- **What a level starts from**: the first cells of its record. -/
structure LevelStart where
  /-- A pointer naming the sponge. -/
  fs : E
  /-- The stream's cursor. -/
  cursor : E
  /-- The running claim. -/
  claim : E
  /-- The root of the tree the level opens. -/
  root : Digest320

/-- **A level's start lies at `lv`**: its root as the two scalars the transcript carries it as
(`rootScalars`). -/
def LevelStartAt (rd : Reader) (lv : E) (s : LevelStart) : Prop :=
  LoadHolds rd lv lvFs s.fs ∧ LoadHolds rd lv lvCursor s.cursor ∧ LoadHolds rd lv lvClaim s.claim ∧
    LoadHolds rd lv lvRootLo (rootScalars s.root).1 ∧
    LoadHolds rd lv lvRootHi (rootScalars s.root).2

/-- **What the terminal check reads of a level before the final one**: the last cells of its
record. -/
structure LevelGlue where
  /-- A pointer to the level's query records. -/
  queries : E
  /-- The level's batching challenge `λ`. -/
  lam : E
  /-- Its inverse, any value at `λ = 0`. -/
  lamInv : E
  /-- `λ² · λ^queries`. -/
  scale : E
  /-- A pointer to the level's out-of-domain point. -/
  ood : E

/-- **A level's glued part lies at `lv`.** -/
def LevelGlueAt (rd : Reader) (lv : E) (g : LevelGlue) : Prop :=
  LoadHolds rd lv lvQueries g.queries ∧ LoadHolds rd lv lvLam g.lam ∧
    LoadHolds rd lv lvLamInv g.lamInv ∧ LoadHolds rd lv lvScale g.scale ∧
    LoadHolds rd lv lvOod g.ood

/-- Where level `i`'s record starts in the opening's chain at `chain`. -/
def levelRecPtr (chain : E) (i : ℕ) : E := chain * gen ^ (leanPcsLv * i)

/-! ## A window's run and the path record -/

/-- **A window's run lies at `run`**, of the levels whose siblings are `sibs`, from the node `node`
at the position `q`: block `r` holds the node entering level `r`, the path's node after `r` levels
(`climbNode`), and for a level `r` its sibling from `LEAN_PCS_SIB` (`digestSib`); the block after the
last level's holds the node above. -/
def RunAt (rd : Reader) (run : E) (node : Digest320) (q : ℕ) (sibs : List Digest320) : Prop :=
  (∀ r ≤ sibs.length, NodeAt rd (run * gen ^ (leanPcsBlk * r)) (climbNode node q sibs r)) ∧
    ∀ r (hr : r < sibs.length), ReadsAt rd (run * gen ^ (leanPcsBlk * r + leanPcsSib)) (digestSib sibs[r])

/-- **A path's record** (`lean_pcs_queries`' `links`, a record a query in the order of the
positions). -/
structure PathRec where
  /-- The runs of the windows the path hashes, from its leaf up: pointers. -/
  runs : List E
  /-- A pointer to its position's windows. -/
  wins : E
  /-- Its row's fold. -/
  fold : E
  /-- A pointer to its leaf's node. -/
  leaf : E
  /-- The levels below the cap it does not hash. -/
  rest : ℕ

/-- **A path's record lies at `rec`**: its windows' runs first, then the cells `REC_WINS`,
`REC_FOLD`, `REC_LEAF`, and `g^rest` at `REC_REST`. -/
def PathRecAt (rd : Reader) (rec : E) (r : PathRec) : Prop :=
  r.runs.length ≤ leanPcsWindows ∧ (∀ i (hi : i < r.runs.length), LoadHolds rd rec i r.runs[i]) ∧
    LoadHolds rd rec recWins r.wins ∧ LoadHolds rd rec recFold r.fold ∧
    LoadHolds rd rec recLeaf r.leaf ∧ LoadHolds rd rec recRest (gen ^ r.rest)

/-- Where path `k`'s record starts in the level's `links` at `links`, after the record before the
first. -/
def pathRecPtr (links : E) (k : ℕ) : E := links * gen ^ (leanPcsRec * (k + 1))

end LeanVM.Guest.B1.LeanPcs

end
