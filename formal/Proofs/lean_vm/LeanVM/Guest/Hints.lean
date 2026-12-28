/-
  LeanVM.Guest.Hints

  The honest hint generator of the aggregation guest: the witness streams and the initial memory
  of a run on a node's statement, as functions of a `NodeRelation` witness.
-/

module

public import Spec.Guest.Prover
public import LeanVM.Protocol.Verifier
public import LeanVM.Core.Word
public import LeanVM.Guest.AcceptableChild
public import LeanVM.Protocol.KeccakHash
public import LeanVM.Guest.Coverage
public import LeanVM.Facts.MerkleLeaf

/-!
# The honest hint generator

`honestStreams bytecode iv s w` is every stream the guest pops with `hint_witness`, each a list
of entries in the order the guest pops them, for a run on the statement `s` under the IV
`iv` held by the witness `w`; `publicInput iv s` is the initial memory, the statement's digest
at cells `g^0` and `g^1`. They are the statement's witness generation
(`Spec/Guest/Prover.lean`, which mirrors `crates/aggregation`'s `aggregate`, `node.rs`,
push for push): most definitions are its own, re-exported here; a child's hints are written
again with the deferring verifier's run as `Coverage.childRead` states it and a level's Merkle
hints split into their parts (`queryPushes`, `capPushes`), which the proofs reason about.
`ProverGuest.honestPushes_eq` ties the two.

Where the Rust reads a child's proof (`verifier::replay_unchecked`), this replays the Spec's
deferring verifier (`verifyDeferredWith` over Keccak-f[1600], from
`keccakF (seedInput iv publicInput)`): the layout is `readAnnouncedSizes`'s
(`Verifier.announcedLayoutAndRate`), and the scalars and the openings are what the run reads of the
proof's bytes (`Coverage.childRead`). The bytecode enters only through its length, as in
`verifyDeferred`.

Choices the witness does not fix, made as the Rust makes them:

* **Coverage slots** (`plan_coverage`, `aggregation/coverage.rs`): the raw signatures
  first, in the witness's order (`NodeWitness.xmssSignatures`, `sphincsSignatures`; the Rust's
  sorted and deduplicated), then every child's claims, child by child; a claim takes its declared
  slot if it is still free, else the next duplicate slot. The leanPCS statements likewise, the
  raw one (`NodeWitness.rawLeanPcs`) first, then the merged one (`NodeWitness.mergedLeanPcs`).
* **A leaf's deferred value** (`leaf_defer`) is the statement's, which the guest does not check.

What the bump allocator hands out is not a hint: the interpreter's allocator chooses it.
-/

namespace LeanVM.Guest.Hints

open LeanVM.Core LeanVM.Guest.Coverage

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

export LeanVM.Guest.Prover (Entry Streams group slotCells claimGroup claimBig digitGroup lxWindow count
  cellOfBytes cellsOfBytes exponentBytes listSplit listPushes digitHints bytesCells
  randomizerHint indexWord treeWord keyStream lxQ claimHint xmssHints lowWord lowBytesWord
  sphincsLayer spTopWindows sphincsHints leanPcsStatementCells leanPcsStreamCap leanPcsCapMin leanPcsRead
  leanPcsClaimHints leanPcsNodeCells leanPcsSiblingCells leanPcsCapDepth leanPcsOpenedQueries LeanPcsTie LeanPcsTie.code
  LeanPcsTie.hashed leanPcsTieOf leanPcsTieAt leanPcsOwnerAt leanPcsQueryPushes leanPcsOwnAt leanPcsCapNode leanPcsCapFlag
  leanPcsCapPushes leanPcsLevelHints leanPcsOpeningProofHints
  leanPcsStatementHints leanPcsPeriod leanPcsPeriods leanPcsMergeHints childEntryOf daHints climbSteps leafCells queryWindowBits capDepthOf
  openedQueries pathTie blockOrder runHeads runGroups blockKey blockGroupOrder
  committedColumns colKey colGroupOrder increasing slotGaps childSlotPushes batchPushes daPick)

@[expose] public section

/-! ## A child (`gen_verify`, `aggregation/child.rs`) -/

/-- One opened query's pushes, the position before it `before`: the query and its path's tie
(`merkle_slots`), its leaf's cells past those of the `zeros` alone (`merkle_leaf_rows`) and its path's siblings
below the cap (`merkle_children`). -/
def queryPushes (zeros pathDepth : ℕ) (before : Option ℕ)
    (p : Opening × ℕ) : List (String × Entry) :=
  [("merkle_slots", [count p.2, count (pathTie pathDepth before p.1.leafIndex)]),
      ("merkle_leaf_rows", (leafCells p.1.leaf).drop (zeros / 2))] ++
    (p.1.path.take pathDepth).map ("merkle_children", digestCells ·)

/-- A level's cap pushes, from its depth, its cap's and its opened queries' openings: the cap's
nodes (`merkle_caps`) and, of those below the root, `1` for each a path climbs through
(`merkle_cap_active`). -/
def capPushes (depth capDepth : ℕ) (opened : List Opening) : List (String × Entry) :=
  let climbs := opened.map fun o ↦
    climbSteps (2 ^ depth + o.leafIndex) (merkleLeafDigest o.leaf) o.path
  let capSteps := climbs.flatMap fun c ↦ c.1.drop (depth - capDepth)
  let nodes := capSteps.foldl (fun (a : Array Digest256) step ↦
      (a.set! step.1 step.2.1).set! (step.1 ^^^ 1) step.2.2)
    (Array.replicate (2 * 2 ^ capDepth) (Vector.replicate 4 0))
  let nodes := climbs.foldl (fun (a : Array Digest256) c ↦ a.set! 1 c.2) nodes
  let active := capSteps.foldl (fun (a : Array E) step ↦ a.set! step.1 1)
    (Array.replicate (2 * 2 ^ capDepth) 0)
  [("merkle_caps", nodes.toList.flatMap digestCells), ("merkle_cap_active", active.toList)]

/-- One level's Merkle hints, from the zero words its leaves lead with,
its commitment's height, its query count and its queries' openings, as the guest walks them
(`merkle_hints`): each query's pushes in position order (`queryPushes`), then the cap's
(`capPushes`). -/
def levelHintsAt (zeros depth count : ℕ) (phase : List Opening) :
    List (String × Entry) :=
  let capDepth := capDepthOf count depth
  let opened := openedQueries phase
  ((none :: opened.map (some ·.1.leafIndex)).zip opened).flatMap (fun p ↦
      queryPushes zeros (depth - capDepth) p.1 p.2) ++
    capPushes depth capDepth (opened.map (·.1))

/-- One level's Merkle hints (`levelHintsAt`), the height its first opening's path length and the
query count its openings'. -/
def levelHints (zeros : ℕ) (openings : List Opening) : List (String × Entry) :=
  levelHintsAt zeros ((openings.head?.map (·.path.length)).getD 0) openings.length openings

/-- Every level's Merkle hints, the first's leaves leading with `zeros` zero words. -/
def merkleHints (zeros : ℕ) : List (List Opening) → List (String × Entry)
  | openings :: rest => levelHints zeros openings ++ merkleHints 0 rest
  | [] => []

/-- A child's hints: the scalars its proof sends, padded; the tables' log heights; the two layout
orders; and every level's Merkle hints (`merkleHints`), level `0`'s leaves past their zero lanes.
Nothing for a proof the deferring verifier rejects. -/
def childHints (bytecode : List K) (iv : Digest256) (c : Child) : List (String × Entry) :=
  match announcedLayoutAndRate bytecode c.proof, childRead bytecode iv c with
  | some (layout, _), some read =>
    let zeros := 2 ^ Whir.initialFold - layout.stackLanes
    let queries := merkleHints zeros read.openings
    let rounds := layout.tableLogHeights.foldl max 0
    [("stream", read.scalars ++ List.replicate (childStreamCap - read.scalars.length) 0),
      ("zc_tau_max", [count rounds]),
      ("table_logs", layout.tableLogHeights.map count),
      ("col_group_order", colGroupOrder layout), ("block_group_order", blockGroupOrder layout)] ++
      queries
  | _, _ => []

/-! ## The node (`aggregate`) -/

/-- **Every push of an honest run**, in the order `aggregate` makes them. -/
def honestPushes (bytecode : List K) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    List (String × Entry) :=
  let rawX := w.xmssSignatures
  let rawS := w.sphincsSignatures
  let rawP := w.rawLeanPcs
  let mergedP := w.mergedLeanPcs.toList
  let xr := coveragePlan s.claims.xmss (rawX.map (·.1)) (w.children.map (·.statement.claims.xmss))
  let sr := coveragePlan s.claims.sphincs (rawS.map (·.1))
    (w.children.map (·.statement.claims.sphincs))
  let pr := coveragePlan s.claims.leanPcs (rawP.map (·.1) ++ mergedP)
    (w.children.map (·.statement.claims.leanPcs))
  let xCells := fun (c : LeanXmssClaim) ↦ cellsOfBytes c.bytes
  let sCells := fun (c : LeanSphincsClaim) ↦ cellsOfBytes c.bytes
  [("meta", [count s.claims.xmss.length, count xr.duplicates.length, count rawX.length,
      count s.claims.sphincs.length, count sr.duplicates.length, count rawS.length,
      count s.claims.leanPcs.length, count pr.duplicates.length, count rawP.length,
      count mergedP.length, count w.children.length, count ((w.daMatrix.map fun _ ↦ 1).getD 0)]),
    ("fiat_shamir_iv", digestCells iv)] ++
  listPushes "claims" (s.claims.xmss.map xCells) ++
  listPushes "claims" (s.claims.sphincs.map sCells) ++
  listPushes "claims" (s.claims.leanPcs.map leanPcsStatementCells) ++
  (xr.duplicates.map xCells ++ sr.duplicates.map sCells ++
    pr.duplicates.map leanPcsStatementCells).map ("dup_claims", ·) ++
  (rawX.zip xr.directSlots).flatMap (fun (c, slot) ↦
    ("raw_index", [count (slotCells * slot)]) :: xmssHints c.1.1 c.1.2 c.2) ++
  (rawS.zip sr.directSlots).flatMap (fun (c, slot) ↦
    ("sp_raw_index", [count (slotCells * slot)]) :: sphincsHints c.1.1 c.1.2 c.2) ++
  (rawP.zip pr.directSlots).flatMap (fun (raw, slot) ↦
    ("lean_pcs_raw_index", [count (slotCells * slot)]) :: leanPcsStatementHints raw.2) ++
  ((pr.directSlots.drop rawP.length).zip w.leanPcsMerge.toList).flatMap
    (fun (slot, first, second) ↦
    let entryOf hashes := childEntryOf ((LeanPcs.statementOfHashes hashes).getD
      (Vector.replicate 40 0)) (w.children.map (·.statement.claims)) pr.childSlots
      (rawX.length + rawS.length + rawP.length + mergedP.length)
    ("lean_pcs_merge_index", [count (slotCells * slot)]) ::
      leanPcsMergeHints first second (entryOf first) (entryOf second)) ++
  (((w.children.zip xr.childSlots).zip sr.childSlots).zip pr.childSlots).flatMap
    (fun (((c, xs), ss), ps) ↦
    ("child_meta", [count c.statement.claims.xmss.length, count c.statement.claims.sphincs.length,
        count c.statement.claims.leanPcs.length]) ::
      childSlotPushes xs ++ childSlotPushes ss ++ childSlotPushes ps ++
      [("child_defer", c.statement.deferredClaim.toWords), ("child_da", digestCells c.statement.claims.daDigest)] ++
      childHints bytecode iv c) ++
  (if w.children = [] then [("leaf_defer", [s.deferredClaim.bytecodeValue])] else batchPushes w.batchingHints) ++
  (w.daMatrix.map (fun c ↦ daHints c.1 c.2)).getD [] ++
  [("da_pick", [count (daPick s w)])]

/-- **The honest streams**: `honestPushes`, by stream. -/
def honestStreams (bytecode : List K) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    Streams :=
  group (honestPushes bytecode iv s w)

/-- **The public input**, the initial memory at `g^0` and `g^1`: the statement's digest. -/
def publicInput (iv : Digest256) (s : NodeStatement) : List E :=
  [(digestHalves (statementDigest iv s)).1, (digestHalves (statementDigest iv s)).2]

end
end LeanVM.Guest.Hints
