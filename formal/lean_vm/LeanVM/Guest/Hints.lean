/-
  LeanVM.Guest.Hints

  The honest hint generator of the aggregation guest: the witness streams and the initial memory
  of a run on a node's statement, as functions of a `NodeRelation` witness.
-/

module

public import Statement.LeanVmGuest
public import LeanVM.Facts.ClaimBytes
import Statement.Fast.Keccak
public import LeanVM.Protocol.Verifier
public import LeanVM.Guest.Word
public import LeanVM.Guest.AcceptableChild
public import LeanVM.Protocol.KeccakHash
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.Coverage
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
public import LeanVM.Facts.MerkleLeaf
public import LeanDa.WithHash

/-!
# The honest hint generator

`honestStreams bytecode iv s w` is every stream the guest pops with `hint_witness`, each a list
of entries in the order the guest pops them, for a run on the statement `s` under the IV
`iv` held by the witness `w`; `publicInput iv s` is the initial memory, the statement's digest
at cells `g^0` and `g^1`. They mirror the Rust producers of
`crates/aggregation/src/` push for push (`honestPushes`,
grouped by stream as `Hints::push` does, `aggregation/hints.rs`): the node's streams
(`aggregate`, `aggregation/node.rs`), a raw signature's (`lean_xmss_hints`,
`aggregation/hints.rs`; `lean_sphincs_hints`, `aggregation/hints.rs`), a child's
(`gen_verify`, `aggregation/child.rs`), the batching's (`aggregate_deferred_claims`,
`aggregation/deferred.rs`) and LeanDA's.

Where the Rust reads a child's proof (`verifier::replay_unchecked`), this replays the Spec's
deferring verifier (`verifyDeferredWith` over Keccak-f[1600], from
`keccakF (seedInput iv publicInput)`): the layout is `readAnnouncedSizes`'s
(`Verifier.announcedLayoutAndRate`), and the scalars and the openings are what the run reads of the
proof's bytes (`Coverage.childRead`). The bytecode enters only through its length, as in
`verifyDeferred`. A signature's hints are its scheme's own definitions, over Keccak-f[1600] (as
`LeanXmss.verifyWithKeccak` and `Sphincs.verifyWithKeccak` take them).

Choices the witness does not fix, made as the Rust makes them:

* **Coverage slots** (`plan`, `take_slot`, `aggregation/coverage.rs`): the raw signatures
  first, in the witness's order (`NodeWitness.xmssSignatures`, `sphincsSignatures`; the Rust's
  sorted and deduplicated, `aggregation/node.rs`), then every child's claims, child by
  child; a claim takes its declared slot if it is still free, else the next duplicate slot. The
  deployed lists are strictly sorted, where the first free match is the slot `binary_search`
  finds.
* **A leaf's deferred value** (`leaf_defer`) is the statement's, which the guest does not check.

What the bump allocator hands out is not a hint: the interpreter's allocator chooses it.
-/

namespace LeanVM.Guest.Hints

open LeanVM.Guest.Coverage

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

/-! ## Streams -/

/-- One `hint_witness` entry. -/
abbrev Entry : Type := List E

/-- Streams by name, each its entries in the order the guest pops them. -/
abbrev Streams : Type := List (String × List Entry)

/-- The pushes grouped by stream, the streams in the order of their first push (`Hints::push`). -/
def group (pushes : List (String × Entry)) : Streams :=
  let names := pushes.foldl (fun ns p ↦ if ns.contains p.1 then ns else ns ++ [p.1]) []
  names.map fun n ↦ (n, (pushes.filter (·.1 == n)).map (·.2))

/-! ## The deployed constants -/

/-- `CLAIM_GROUP` (`aggregation/statement.rs`): the claims a claim list's digest absorbs per
group. -/
def claimGroup : ℕ := 17

/-- `CLAIM_BIG` (`aggregation/statement.rs`): the claims the main list loop absorbs per frame,
`BIG_GROUPS = 8` groups. -/
def claimBig : ℕ := claimGroup * 8

/-- `DIGIT_GROUP` (`aggregation/hints.rs`): the codeword digits the guest dispatches on at a time,
in both schemes. -/
def digitGroup : ℕ := 3

/-- `LX_WINDOW` (`aggregation/hints.rs`): the most levels of a leanXMSS path one dispatch walks. -/
def lxWindow : ℕ := guest_const% LX_WINDOW

/-! ## Encodings -/

/-- `count(n)`: `g^n` (`aggregation/cells.rs`). -/
def count (n : ℕ) : E := gpow n

/-- A bit as a word. -/
def bit (b : Bool) : E := if b then 1 else 0

/-- 16 bytes as a cell, limb `0` the first 8 (`pack_16_bytes`). -/
def cellOfBytes (b : List UInt8) : E := E.ofLimbs (kOfBytes b) (kOfBytes (b.drop 8))

/-- A byte string's 16-byte cells. -/
def cellsOfBytes (b : List UInt8) : List E :=
  (List.range (b.length / 16)).map fun i ↦ cellOfBytes (b.drop (16 * i))

/-- An 18-byte hash value as its two cells (`value_cells`, `aggregation/cells.rs`): its first 16
bytes, then a cell of its last two. -/
def valueCells (v : BitVec 144) : Entry := cellsOfBytes (valueCellBytes v)

/-- A claim's six cells: the key's two values (leanXMSS: parameter, root; leanSPHINCS: `PK.seed`,
`PK.root`), each as its two cells, then the message's value (`claim_cells`,
`aggregation/statement.rs`). -/
def claimCells (a b : BitVec 144) (value : BitVec 256) : Entry :=
  cellsOfBytes (claimBytesOf a b value)

/-- A leanXMSS claim's six cells. -/
def xmssCells (c : LeanXmssClaim) : Entry :=
  claimCells c.1.fields.parameter c.1.fields.root c.2.value

/-- A leanSPHINCS claim's six cells. -/
def sphincsCells (c : LeanSphincsClaim) : Entry :=
  claimCells c.1.fields.publicSeed c.1.fields.root c.2.value

/-- A leanXMSS claim's cells and values: the parameter, then the root. -/
def xmssClaim (c : LeanXmssClaim) : Entry × BitVec 144 × BitVec 144 :=
  (xmssCells c, c.1.fields.parameter, c.1.fields.root)

/-- A leanSPHINCS claim's cells and values: `PK.seed`, then `PK.root`. -/
def sphincsClaim (c : LeanSphincsClaim) : Entry × BitVec 144 × BitVec 144 :=
  (sphincsCells c, c.1.fields.publicSeed, c.1.fields.root)

/-- Bytes, each in the exponent (`exponent_bytes`, `aggregation/cells.rs`). -/
def exponentBytes (bytes : List UInt8) : Entry :=
  bytes.map fun b ↦ count b.toNat

/-- A claim value's last two bytes, each in the exponent, one entry (`claim_tail`): what the guest
rebuilds the value's tail cell from. -/
def claimTailEntry (v : BitVec 144) : Entry :=
  exponentBytes ((HashSig.littleEndianBytes 18 v).drop 16)

/-- How a list of `n` claims splits into whole frames of `claimBig`, then whole groups of
`claimGroup`, then the rest (`list_split`, `aggregation/statement.rs`). -/
def listSplit (n : ℕ) : Entry :=
  [count (n / claimBig), count (n % claimBig / claimGroup), count (n % claimBig % claimGroup)]

/-- A claim's pushes: its cells (`item`), then its two values' last bytes (`claim_tail`,
`claim_hints`, `aggregation/hints.rs`). -/
def claimPushes (item : String) (claim : Entry × BitVec 144 × BitVec 144) : List (String × Entry) :=
  [(item, claim.1), ("claim_tail", claimTailEntry claim.2.1), ("claim_tail", claimTailEntry claim.2.2)]

/-- A list's split, if it is not empty, then each claim's pushes. -/
def listPushes (item : String) (claims : List (Entry × BitVec 144 × BitVec 144)) :
    List (String × Entry) :=
  (if claims = [] then [] else [("signers_split", listSplit claims.length)]) ++
    claims.flatMap (claimPushes item)

/-- A codeword's digits as the guest dispatches on them: `size` at a time, then the rest, each
group's index little endian in base 4, in the exponent (`digit_hints`,
`aggregation/hints.rs`). -/
def digitHints (size : ℕ) (digits : List ℕ) : List Entry :=
  (List.range ((digits.length + size - 1) / size)).map fun i ↦
    [count (((digits.drop (size * i)).take size).foldr (· + 4 * ·) 0)]

/-- A leanSPHINCS layer's digits' pushes: `digitGroup` at a time, one push each. -/
def digitGroups (digits : List ℕ) : List (String × Entry) :=
  (digitHints digitGroup digits).map ("digits", ·)

/-! ## A leanXMSS signature (`lean_xmss_hints`) -/

/-- The first level of each of the guest's leanXMSS path windows: `lxWindow` levels each, then
the top (`lx_window_starts`, `aggregation/hints.rs`). -/
def lxWindowStarts : List ℕ :=
  (List.range ((LeanXmss.logLifetime - 2) / lxWindow + 1)).map (lxWindow * ·)

/-- A leanXMSS signature's hints: its leaf index shifted to each path window's first level (one
push), the sibling of every node on the path, the randomizer, the codeword's digits (`digitGroup`
at a time, one push) and the chain values, each value as its two cells. -/
def xmssHints (pk : LeanXmss.PublicKeyFields) (message : HashSig.Message)
    (σ : LeanXmss.SignatureFields) : List (String × Entry) :=
  let index := σ.leafIndex
  let shifts := lxWindowStarts.map fun z ↦ index.val / 2 ^ z
  let digest := Id.run (LeanXmss.Verification.messageDigest (m := Id) keccakF1600 pk.parameter index
    message σ.randomizer)
  let siblings := (List.finRange LeanXmss.logLifetime).map fun l ↦
    ("lx_path", valueCells (σ.authenticationPath l))
  let digits := (List.finRange LeanXmss.chainCount).map fun i ↦
    (HashSig.digestDigits digest i).val
  let starts := (List.finRange LeanXmss.chainCount).map fun i ↦
    ("chain_starts", valueCells (σ.chainValues i))
  ("lx_index", shifts.map fun x ↦ word x 0) :: siblings ++
    [("randomizer", valueCells σ.randomizer),
      ("lx_digits", (digitHints digitGroup digits).flatten)] ++ starts

/-! ## A leanSPHINCS signature (`lean_sphincs_hints`) -/

/-- The end of the low lane of `H_msg`'s second call, byte `40` of the two calls (`SP_LANE_END`,
`aggregation/hints.rs`). -/
def sphincsLaneEnd : ℕ := 40

/-- The bytes of `H_msg`'s two calls past its digest up to `sphincsLaneEnd`, each in the exponent,
one entry (`exponent_bytes(&digest[DIGEST_BYTES..SP_LANE_END])`, `aggregation/hints.rs`). -/
def sphincsUnusedEntry (outputs : Sphincs.DigestCall → HashSig.HashOutput) : Entry :=
  (List.range (sphincsLaneEnd - Sphincs.digestByteCount)).map fun k ↦
    count (Sphincs.digestValue outputs / 2 ^ (8 * (Sphincs.digestByteCount + k)) % 256)

/-- A counter's four bytes, most significant first, each in the exponent, one entry
(`exponent_bytes(&counter.to_be_bytes())`, `aggregation/hints.rs`). -/
def sphincsCounterEntry (counter : Sphincs.EncodingCounter) : Entry :=
  exponentBytes (Sphincs.bigEndianBytes 4 counter)

/-- One layer's hints: the counter's bytes, the codeword's digits, the chain values and the
sibling of every node on the key's path; and the root the layer reaches, which the layer above
signs. -/
def sphincsLayer (publicSeed : HashSig.PublicParameter) (index : Sphincs.Index)
    (σ : Sphincs.SignatureFields) (layer : Sphincs.Layer) (signed : HashSig.Digest) :
    List (String × Entry) × HashSig.Digest :=
  let tree := Sphincs.treeOfIndex layer index
  let leaf := Sphincs.leafOfIndex layer index
  let part := σ.layers layer
  let encoding := Id.run (Sphincs.Verification.encode (m := Id) keccakF1600 publicSeed layer tree
    leaf signed part.counter)
  let digits := (List.finRange Sphincs.chainCount).map fun i ↦ (encoding.map (· i |>.val)).getD 0
  let starts := (List.finRange Sphincs.chainCount).map fun i ↦
    ("chain_starts", valueCells (part.chainValues i))
  let siblings := (List.finRange (Sphincs.layerHeight layer)).map fun l ↦
    ("sp_path", valueCells (part.authenticationPath l))
  let value := (Id.run (Sphincs.Verification.otsLeaf (m := Id) keccakF1600 publicSeed layer tree
    leaf signed part.counter part.chainValues)).getD 0
  let root := Id.run (Sphincs.Verification.treeFold (m := Id) keccakF1600 publicSeed layer tree
    leaf (Sphincs.Verification.layerPath σ layer) (Sphincs.layerHeight layer) value)
  ([("sp_counter", sphincsCounterEntry part.counter)] ++ digitGroups digits ++ starts ++ siblings,
    root)

/-- A leanSPHINCS signature's hints (`lean_sphincs_hints`, `aggregation/hints.rs`): the
randomizer, `H_msg`'s bytes past its digest, every FORS tree's secret, every tree's path from its
leaf up, then each layer's, bottom first, the bottom one-time key signing the FORS key and each
above the root below; each value as its two cells. -/
def sphincsHints (pk : Sphincs.PublicKeyFields) (message : HashSig.Message)
    (σ : Sphincs.SignatureFields) :
    List (String × Entry) :=
  let publicSeed := pk.publicSeed
  let outputs := fun call ↦ Id.run (Sphincs.Verification.messageDigestCall (m := Id) keccakF1600
    σ.randomizer publicSeed pk.root message call)
  let digest := Sphincs.truncateMessageDigest outputs
  let index := Sphincs.digestIndex digest
  let leaves := Sphincs.digestForsLeaves digest
  let trees := List.finRange Sphincs.forsTreeCount
  let secrets := trees.map fun c ↦ ("sp_fors_secrets", valueCells (σ.forsOpening c).secret)
  let climbs := trees.flatMap fun c ↦ (List.finRange Sphincs.forsTreeHeight).map fun z ↦
    ("sp_path", valueCells ((σ.forsOpening c).path z))
  let forsKey := Id.run (Sphincs.Verification.forsRecover (m := Id) keccakF1600 publicSeed index
    leaves σ.forsOpening)
  let (bottom, rootB) := sphincsLayer publicSeed index σ 0 forsKey
  let (middle, rootM) := sphincsLayer publicSeed index σ 1 rootB
  let (top, _) := sphincsLayer publicSeed index σ 2 rootM
  [("sp_rand", valueCells σ.randomizer), ("sp_unused", sphincsUnusedEntry outputs)] ++ secrets ++
    climbs ++ bottom ++ middle ++ top

/-! ## LeanDA -/

/-- A blob matrix's hints: the claim's membership challenge, the blob count, and every blob's
cells, blob by blob (`aggregation/node.rs`). The Rust pushes the commitment's challenge
(`membership_challenge`, `crates/verifier/src/da.rs`), the claim's on an honest node. -/
def daHints (c : DaClaim) (w : Da.MatrixWitness) : List (String × Entry) :=
  [("da_challenge", [c.membershipChallenge]), ("da_n_blobs", [count w.rows.length])] ++
    w.rows.flatMap fun row ↦
      (List.range LeanDa.cellsPerRow).map fun j ↦ ("da_symbols", LeanDa.listCell row j)

/-! ## A child (`gen_verify`) -/

/-- An opening's climb from tree index `index` (the root `1`, a leaf of a depth-`d` tree at
`2^d` plus its position): per level, the node's index, the node and its sibling; and the root. -/
def climbSteps : ℕ → Digest256 → List Digest256 → List (ℕ × Digest256 × Digest256) × Digest256
  | _, node, [] => ([], node)
  | index, node, s :: ss =>
    let parent := if index % 2 = 0 then hashPair node s else hashPair s node
    let (steps, root) := climbSteps (index / 2) parent ss
    ((index, node, s) :: steps, root)

/-- A leaf's lanes as the guest's cells: level `0`'s a `K` lane each, a deeper level's an `E` word
of two lanes each (`aggregation/child.rs`). -/
def leafCells (first : Bool) (leaf : List K) : Entry :=
  if first then leaf.map ofK
  else (List.range (leaf.length / 2)).map fun i ↦
    E.ofLimbs (leaf.getD (2 * i) 0) (leaf.getD (2 * i + 1) 0)

/-- The bits of a query position the guest reads per window (`QUERY_WINDOW_BITS`). -/
def queryWindowBits : ℕ := 6

/-- A level's cap depth (`merkle_cap_depth`): whole windows below the root, the last ending from
`log2 count - 5` to five levels below that, and at least two levels deep. -/
def capDepthOf (count depth : ℕ) : ℕ :=
  let near := min (max (log2Ceil count - (queryWindowBits - 1)) 2) depth
  depth - (depth - near) / queryWindowBits * queryWindowBits

/-- A level's distinct positions, ascending: each one's opening, the first query sampling it,
which opens it, and the others, which repeat it. -/
def openedPositions (openings : List Opening) : List (Opening × ℕ × List ℕ) :=
  ((openings.map (·.leafIndex)).eraseDups.mergeSort (· ≤ ·)).filterMap fun position ↦
    match openings.zipIdx.filter (·.1.leafIndex = position) with
    | (o, query) :: others => some (o, query, others.map (·.2))
    | [] => none

/-- How a path ties to the one before it in position order (`walk_link`): `0` with none before,
`2 + t` where the two part at level `t` below the cap, the highest bit their positions differ in,
and `1` where they part in the cap. -/
def pathTie (pathDepth : ℕ) (before : Option ℕ) (position : ℕ) : ℕ :=
  match before with
  | none => 0
  | some before =>
    let parting := Nat.log2 (position ^^^ before)
    if parting < pathDepth then 2 + parting else 1

/-- One opened position's pushes, the position before it `before`: the query that opens it and its
path's tie (`merkle_slots`), its leaf's cells past the `zeros` (`merkle_leaf_rows`), its path's
siblings below the cap (`merkle_children`), and each query that repeats it, with the one that
opened it (`merkle_repeats`). -/
def positionPushes (first : Bool) (zeros pathDepth : ℕ) (before : Option ℕ)
    (p : Opening × ℕ × List ℕ) : List (String × Entry) :=
  [("merkle_slots", [count p.2.1, count (pathTie pathDepth before p.1.leafIndex)]),
      ("merkle_leaf_rows", leafCells first (p.1.leaf.drop zeros))] ++
    (p.1.path.take pathDepth).map ("merkle_children", digestCells ·) ++
    p.2.2.map fun other ↦ ("merkle_repeats", [count other, count p.2.1])

/-- A level's cap pushes, from its depth, its cap's and its opened positions' openings: the cap's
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

/-- One level's Merkle hints, from whether it is level `0`, the zero words its leaves lead with,
its commitment's height, its query count and its queries' openings, as the guest walks them
(`level_queries`; `aggregation/child.rs`): the distinct positions' count (`merkle_distinct`; at
level `0`, walked two at a time, the pairs and whether one is left), each distinct position's
pushes, ascending (`positionPushes`), then the cap's (`capPushes`). -/
def levelHintsAt (first : Bool) (zeros depth count : ℕ) (phase : List Opening) :
    List (String × Entry) :=
  let capDepth := capDepthOf count depth
  let opened := openedPositions phase
  ("merkle_distinct",
      if first then [Hints.count (opened.length / 2), Hints.count (opened.length % 2)]
      else [Hints.count opened.length]) ::
    ((none :: opened.map (some ·.1.leafIndex)).zip opened).flatMap (fun p ↦
      positionPushes first zeros (depth - capDepth) p.1 p.2) ++
    capPushes depth capDepth (opened.map (·.1))

/-- One level's Merkle hints (`levelHintsAt`), the height its first opening's path length and the
query count its openings'. -/
def levelHints (first : Bool) (zeros : ℕ) (openings : List Opening) : List (String × Entry) :=
  levelHintsAt first zeros ((openings.head?.map (·.path.length)).getD 0) openings.length openings

/-- Every level's Merkle hints, the first `first`, whose leaves lead with `zeros` zero words. -/
def merkleHints (first : Bool) (zeros : ℕ) : List (List Opening) → List (String × Entry)
  | openings :: rest => levelHints first zeros openings ++ merkleHints false 0 rest
  | [] => []

/-- A side's blocks in the order the stacked leaf cube lays them out, by offset. -/
def blockOrder (sizes : List ℕ) : List ℕ :=
  let offsets := (stackOffsets sizes).1
  (List.range sizes.length).mergeSort fun i j ↦ offsets.getD i 0 ≤ offsets.getD j 0

/-- A list with each run of equal neighbours kept once. -/
def runHeads : List ℕ → List ℕ
  | a :: b :: l => if a = b then runHeads (b :: l) else a :: runHeads (b :: l)
  | l => l

/-- The group of each key of a run, numbered from `next`: a group is a maximal run of one key
(`block_groups`, `col_groups`, `aggregation/child.rs`). -/
def runGroups : ℕ → Option ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | next, prev, k :: ks =>
      if prev = some k then (next - 1) :: runGroups next prev ks
      else next :: runGroups (next + 1) (some k) ks

/-- A bus block's kappa source, as a key (`block_kappa_sources`, `layout.rs`): the
framework's three blocks `(0, 0)`, `(1, 0)`, `(0, log_bytecode)`, a table's block its table. -/
def blockKey (b : BusBlock) : ℕ := 3 + b.owner

/-- Every side's block groups in layout order, each as `g` to its index over the three sides,
once per group, whose blocks are consecutive (`block_group_order`, `aggregation/child.rs`):
push and pull after the framework's three blocks, then count; a group is a maximal run of blocks
of one kappa source within a side. -/
def blockGroupOrder (layout : Layout) : Entry :=
  let framework := [0, layout.logMemory, layout.logBytecode]
  let sides := [(framework ++ layout.push.map (·.logRows), [0, 1, 2] ++ layout.push.map blockKey),
    (framework ++ layout.pull.map (·.logRows), [0, 1, 2] ++ layout.pull.map blockKey),
    (layout.count.map (·.logRows), layout.count.map blockKey)]
  (sides.foldl (fun (acc : Entry × ℕ) side ↦
    let groups := runGroups acc.2 none side.2
    (acc.1 ++ (runHeads ((blockOrder side.1).map (groups.getD · 0))).map count,
      acc.2 + (runHeads groups).length)) ([], 0)).1

/-- The committed columns: every global column but the `KECCAK` value lanes. -/
def committedColumns (layout : Layout) : List ℕ :=
  (List.range layout.placements.length).filter fun c ↦
    (keccakSlot c).isNone ∧ c ∉ keccakOutputColumns

/-- A global column's kappa source, as a key (`col_kappa_sources`, `layout.rs`): the
memory's two columns and `MFCNT` `(1, 0)`, `BFCNT` `(0, log_bytecode)`, `QKECCAK` its own, a
table's columns their table. -/
def colKey (c : ℕ) : ℕ :=
  if c < 3 then 0 else if c < 5 then c - 2 else 3 + (globalColumnBases.filter (· ≤ c)).length

/-- The committed columns' groups in stack order, each as `g` to its index, once per group,
whose columns are consecutive (`col_group_order`, `aggregation/child.rs`): a group is a
maximal run of committed columns, in their order, of one kappa source. -/
def colGroupOrder (layout : Layout) : Entry :=
  let columns := committedColumns layout
  let groups := runGroups 0 none (columns.map colKey)
  let offset := fun i ↦ (layout.placement (columns.getD i 0)).index
  (runHeads (((List.range columns.length).mergeSort fun i j ↦ offset i ≤ offset j).map
    (groups.getD · 0))).map count

/-- A child's hints (`gen_verify`, `aggregation/child.rs`): the scalars its proof sends, padded;
the tables' log heights; the two layout orders; and every level's Merkle hints (`merkleHints`),
level `0`'s leaves past their zero lanes. Nothing for a proof the deferring verifier rejects. -/
def childHints (bytecode : List K) (iv : Digest256) (c : Child) : List (String × Entry) :=
  match announcedLayoutAndRate bytecode c.proof, childRead bytecode iv c with
  | some (layout, _), some read =>
    let zeros := 2 ^ Whir.initialFold - layout.stackLanes
    let queries := merkleHints true zeros read.openings
    let rounds := layout.tableLogHeights.foldl max 0
    [("stream", read.scalars ++ List.replicate (childStreamCap - read.scalars.length) 0),
      ("zc_tau_max", [count rounds]),
      ("table_logs", layout.tableLogHeights.map count),
      ("col_group_order", colGroupOrder layout), ("block_group_order", blockGroupOrder layout)] ++
      queries
  | _, _ => []

/-! ## The node (`aggregate`) -/

/-- Whether a list is strictly increasing (`is_sorted_by(a < b)`). -/
def increasing : List ℕ → Bool
  | a :: b :: l => a < b && increasing (b :: l)
  | _ => true

/-- The gaps between strictly increasing slots, each from the slot after the previous one. -/
def slotGaps : ℕ → List ℕ → List ℕ
  | _, [] => []
  | next, o :: os => (o - next) :: slotGaps (o + 1) os

/-- A child's slots in one scheme's region, if any: the split, then, strictly increasing, the
flag `1` and the gaps (`child_claim_list_mono`), else the flag `0` and the slots
(`aggregation/node.rs`). -/
def childSlotPushes (offsets : List ℕ) : List (String × Entry) :=
  if offsets = [] then [] else
    ("signers_split", listSplit offsets.length) ::
      if increasing offsets then
        ("child_mono", [count 1]) :: (slotGaps 0 offsets).map fun d ↦ ("child_claim_gap", [count d])
      else ("child_mono", [count 0]) :: offsets.map fun o ↦ ("child_claim_index", [count o])

/-- The batching's hints: the proof of work's nonce, the sumcheck's rounds and the bytecode's value at
its end, as the statement's `Prover.batchPushes`. -/
def batchPushes (h : BatchingHints) : List (String × Entry) :=
  [("bc_sumcheck_msgs", h.lambdaGrindNonce :: h.sumcheckMessages.flatMap fun r ↦ [r.1, r.2]),
    ("bc_star_hint", [h.finalBytecodeValue])]

/-- The DA digest the node publishes, as the slot of `da_digests` it picks (`da_pick`,
`aggregation/node.rs`): its own (`n`, the children's count) when it checks a matrix or
publishes zeros, else the first child whose DA digest it publishes. -/
def daPick (s : NodeStatement) (w : NodeWitness) : ℕ :=
  if w.daMatrix.isSome || s.claims.daDigest == zeroDigest then w.children.length
  else (w.children.findIdx? fun c ↦ c.statement.claims.daDigest == s.claims.daDigest).getD w.children.length

/-- **Every push of an honest run**, in the order `aggregate` makes them. -/
def honestPushes (bytecode : List K) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    List (String × Entry) :=
  let rawX := w.xmssSignatures
  let rawS := w.sphincsSignatures
  let xr := coveragePlan s.claims.xmss (rawX.map (·.1)) (w.children.map (·.statement.claims.xmss))
  let sr := coveragePlan s.claims.sphincs (rawS.map (·.1)) (w.children.map (·.statement.claims.sphincs))
  let slots := fun (offsets : List ℕ) ↦ childSlotPushes offsets
  [("meta", [count s.claims.xmss.length, count xr.duplicates.length, count rawX.length,
      count s.claims.sphincs.length, count sr.duplicates.length, count rawS.length,
      count w.children.length, count ((w.daMatrix.map fun _ ↦ 1).getD 0)]),
    ("fiat_shamir_iv", digestCells iv)] ++
  listPushes "claims" (s.claims.xmss.map xmssClaim) ++
  listPushes "claims" (s.claims.sphincs.map sphincsClaim) ++
  (xr.duplicates.map xmssClaim ++ sr.duplicates.map sphincsClaim).flatMap (claimPushes "dup_claims") ++
  (rawX.zip xr.directSlots).flatMap (fun (c, slot) ↦
    ("raw_index", [count slot]) :: xmssHints c.1.1.fields c.1.2 c.2.fields) ++
  (rawS.zip sr.directSlots).flatMap (fun (c, slot) ↦
    ("sp_raw_index", [count slot]) :: sphincsHints c.1.1.fields c.1.2 c.2.fields) ++
  ((w.children.zip xr.childSlots).zip sr.childSlots).flatMap (fun ((c, xs), ss) ↦
    ("child_meta", [count c.statement.claims.xmss.length, count c.statement.claims.sphincs.length]) ::
      slots xs ++ slots ss ++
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
