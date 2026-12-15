module

public import Statement.LeanVmGuest
public import Statement.Prover.Execute
public import Statement.Prover.Prove
public import Statement.Data.AdviceHints

/-!
# The guest's prover, from a node's statement and witness

`guestProve` proves the guest program's run on a node from its statement `s` and witness `w`: the
witness streams (`guestStreams`), the executor's advice (`guestAdvice`), the executor's run on it
(`guestExecution`), then the honest prover (`LeanVM.Prover.prove`). Nothing about the advice is
trusted (`Prover/Execute.lean`).

The streams are the pushes of an honest aggregation on its normal form, read off `s` and `w`: the
children's fresh claims (`c.freshClaim`; `childRead` replays each child's proof with the
deferring verifier), each child's carried claim (`c.statement.deferredClaim`), the batching's hints
(`w.batchingHints`), a leaf's deferred value (`s.deferredClaim`, which the guest does not check), a
blob matrix's membership challenge (`DaClaim.membershipChallenge`) and the DA digest's slot
(`daPick`). The raw signatures are taken in the witness's order, repeats included, where the
deployed prover sorts and deduplicates them. On normal-form inputs the streams are the deployed
prover's, entry for entry (`guest-diff` checks it on real aggregations). A signature's hints are its
scheme's own definitions over Keccak-f[1600].
-/

@[expose] public section

namespace LeanVM.Guest.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

/-! ## Streams -/

/-- One `hint_witness` entry. -/
abbrev Entry : Type := List E

/-- Streams by name, each its entries in the order the guest pops them. -/
abbrev Streams : Type := List (String × List Entry)

/-- The pushes grouped by stream, the streams in the order of their first push. -/
def group (pushes : List (String × Entry)) : Streams :=
  let names := pushes.foldl (fun ns p ↦ if ns.contains p.1 then ns else ns ++ [p.1]) []
  names.map fun n ↦ (n, (pushes.filter (·.1 == n)).map (·.2))

/-! ## The guest's constants -/

/-- The guest's `CLAIM_GROUP`: the claims a claim list's digest absorbs per group. -/
def claimGroup : Nat := 17

/-- The guest's `CLAIM_BIG`: the claims the main list loop absorbs per frame, `8` groups. -/
def claimBig : Nat := claimGroup * 8

/-- The guest's `DIGIT_GROUP`: the codeword digits leanXMSS's chain walk dispatches on at a time,
a byte of the digest. -/
def digitGroup : Nat := 4

/-- The guest's `LX_WINDOW`: the leaf index bits a leanXMSS path dispatch covers. -/
def lxWindow : Nat := 8

/-- The guest's `STREAM_CAP`: the scalars a child's proof sends are zero-padded to it. -/
def streamCap : Nat := 8192

/-- The guest's `QW`: the bits of a query position it dispatches on at a time. -/
def queryWindowBits : Nat := 6

/-! ## Encodings -/

/-- A number in the exponent, `g^n`, as the guest reads counts and indices. -/
def count (n : Nat) : E := gpow n

/-- 16 bytes as a cell, limb `0` the first 8, limb `1` the next 8, limb `2` zero. -/
def cellOfBytes (b : List UInt8) : E :=
  E.ofLimbs (K.ofLane (littleEndianLane b 0)) (K.ofLane (littleEndianLane b 1)) 0

def cellsOfBytes (b : List UInt8) : List E :=
  (List.range (b.length / 16)).map fun i ↦ cellOfBytes (b.drop (16 * i))

def exponentBytes (bytes : List UInt8) : Entry :=
  bytes.map fun b ↦ count b.toNat

/-- How a list of `n` claims splits into whole frames of `claimBig`, then whole groups of
`claimGroup`, then the rest (`list_split`). -/
def listSplit (n : Nat) : Entry :=
  [count (n / claimBig), count (n % claimBig / claimGroup), count (n % claimBig % claimGroup)]

/-- A list's split (`signers_split`), if it is not empty, then one push per item. -/
def listPushes (item : String) (entries : List Entry) : List (String × Entry) :=
  (if entries = [] then [] else [("signers_split", listSplit entries.length)]) ++
    entries.map (item, ·)

/-- A codeword's digits as the guest dispatches on them: `digitGroup` at a time, then the rest,
each group's index in base 4, its first digit most significant, in the exponent. -/
def digitHints (digits : List Nat) : Entry :=
  (List.range ((digits.length + digitGroup - 1) / digitGroup)).map fun i ↦
    count (((digits.drop (digitGroup * i)).take digitGroup).foldl (fun b d ↦ 4 * b + d) 0)

/-! ## Coverage -/

/-- A claim takes its declared slot if it is free, else the next duplicate slot. The state is
which declared slots are taken, and the duplicates so far. -/
def takeSlot {α : Type} [BEq α] (declared : List α) (slotState : List Bool × List α) (claim : α) :
    Nat × (List Bool × List α) :=
  match (List.range declared.length).find? fun j ↦
      declared[j]? == some claim && !(slotState.1.getD j true) with
  | some j => (j, (slotState.1.set j true, slotState.2))
  | none => (declared.length + slotState.2.length, (slotState.1, slotState.2 ++ [claim]))

def takeSlots {α : Type} [BEq α] (declared : List α) :
    List Bool × List α → List α → List Nat × (List Bool × List α)
  | slotState, [] => ([], slotState)
  | slotState, claim :: claims =>
    let (slot, slotState) := takeSlot declared slotState claim
    let (slots, slotState) := takeSlots declared slotState claims
    (slot :: slots, slotState)

def takeSlotsAll {α : Type} [BEq α] (declared : List α) :
    List Bool × List α → List (List α) → List (List Nat) × (List Bool × List α)
  | slotState, [] => ([], slotState)
  | slotState, claims :: claimLists =>
    let (slots, slotState) := takeSlots declared slotState claims
    let (slotLists, slotState) := takeSlotsAll declared slotState claimLists
    (slots :: slotLists, slotState)

/-- One scheme's region of the coverage table. -/
structure CoverageRegion (α : Type) where
  /-- The duplicate claims, in slot order. -/
  duplicates : List α
  /-- The slot of each raw signature's claim. -/
  directSlots : List Nat
  /-- The slots of each child's claims. -/
  childSlots : List (List Nat)

/-- The region of the declared claims `declared`: the raw signatures' claims take their slots, then
the children's. -/
def coveragePlan {α : Type} [BEq α] (declared raw : List α) (children : List (List α)) :
    CoverageRegion α :=
  let (raw, slotState) := takeSlots declared (declared.map fun _ ↦ false, []) raw
  let (children, slotState) := takeSlotsAll declared slotState children
  ⟨slotState.2, raw, children⟩

/-! ## A signature's hash inputs -/

/-- Up to eight bytes, little-endian, in a cell's low limb. -/
def lowBytesWord (b : List UInt8) : E := ofK (K.ofLane (littleEndianLane b 0))

/-- A value of `20` bytes as its slot's two cells, zeros past it: its first 16 bytes, then its
last four in the second cell's low limb. -/
def bytesCells (v : List UInt8) : Entry :=
  [cellOfBytes (v.take 16), lowBytesWord ((v.drop 16).take 4)]

/-- `n` as a word, its low limb `n` (mod `2^64`). -/
def lowWord (n : Nat) : E := ofK (K.ofBits n)

/-- A randomizer `r` (`20` bytes) as the guest hints it: its first 16 bytes as a cell, then its
last four in `K` (`bytesCells`). -/
def randomizerHint (r : List UInt8) : Entry := bytesCells r

/-- `BE_32(v)` where an address's `w3` sits in a hash input's cell `2`: its first two bytes at
bytes `6` and `7` of the low limb, its last two at bytes `0` and `1` of the high one; the part of a
node's address that `v`'s bits give. -/
def indexWord (v : Nat) : E := cellOfBytes (List.replicate 6 0 ++ HashSig.bigEndian 4 v)

/-- `BE_32(v)` where a hash input's cell `1` holds a tree's last four bytes, bytes `1` to `4` of
its high limb, as a low limb: the part of an address's tree that `v` gives. -/
def treeWord (v : Nat) : E := lowBytesWord (0 :: HashSig.bigEndian 4 v)

/-- The cell from which a key's stream is laid out in grid cells (`GRID0`): block `0` reads the
first two values from value slots. -/
def grid0 : Nat := 5

/-- **A key's stream** as the guest hints it, from the `values` its hash input `P ‖ ADRSc ‖ values`
holds after the `42`-byte prefix, the input `16` bytes a cell, the bytes the first two values take
zero (block `0` reads them from value slots) and zeros past its end: its cells from `grid0` to the
one before its last; then its edge, the last cell's low limb and its high limb. -/
def keyStream (values : List UInt8) : Entry × Entry :=
  let stop := 42 + values.length
  let input := List.replicate 82 0 ++ values.drop 40
  let last := (stop - 1) / 16
  ((List.range' grid0 (last - grid0)).map fun k ↦ cellOfBytes (input.drop (16 * k)),
    [lowBytesWord ((input.drop (16 * last)).take 8),
      lowBytesWord ((input.drop (16 * last + 8)).take 8)])

/-! ## A raw signature's claim -/

/-- **A raw signature's claim hint**, either scheme's (`claim_cells`, `lean_ethereum.py`), from its
key's root and `P` and its message, each in a cell's low limb: `P`'s five 32-bit words, the root's
bytes `16` to `19`, its first two 8-byte limbs, then the message's five 8-byte limbs. -/
def claimHint (root P message : List UInt8) : Entry :=
  (Sphincs.chunks P 4).map lowBytesWord ++
    [lowBytesWord (root.drop 16), lowBytesWord (root.take 8),
      lowBytesWord ((root.drop 8).take 8)] ++
    (Sphincs.chunks message 8).map lowBytesWord

/-! ## A leanXMSS signature -/

/-- Each leanXMSS path window `u` above the first's part of the address words of the nodes `z`
below it, `z` from `1` to `lxWindow · u` (`lx_q`): the window's bits of the leaf index `index`, at
their place in it, shifted right by `z` (`indexWord`). -/
def lxQ (index : Nat) : Entry :=
  (List.range' 1 (LeanXmss.logLifetime / lxWindow - 1)).flatMap fun u ↦
    (List.range' 1 (lxWindow * u)).map fun z ↦
      indexWord ((index &&& (2 ^ lxWindow - 1) * 2 ^ (lxWindow * u)) / 2 ^ z)

/-- A leanXMSS signature's hints, at the leaf index `index` it carries: its claim's hint (`lx_claim`,
`claimHint`), the randomizer (`lx_rand`), the one-time key's stream's edge (`lx_stream_edge`,
`keyStream`), the leaf index shifted by each multiple of `lxWindow` (`lx_index`) and those windows
in the exponent (`lx_windows`), the codeword's digits (`lx_digits`, `digitGroup` at a time), every
chain's start (`wots_chain`), the one-time key's stream (`lx_stream`), the path's siblings from the
leaf up (`lx_sibs`) and each window's part of the address words below it (`lx_q`, `lxQ`), one push
each. -/
def xmssHints (pk : LeanXmss.PublicKeyFields) (message : HashSig.Message)
    (σ : LeanXmss.SignatureFields) : List (String × Entry) :=
  let index := σ.leafIndex
  let shifts := (List.range (LeanXmss.logLifetime / lxWindow)).map fun v ↦
    index.val / 2 ^ (lxWindow * v)
  let digest := Id.run (LeanXmss.Verification.messageDigest (m := Id) keccakF1600 pk.parameter
    pk.root index message σ.randomizer)
  let chains := List.finRange LeanXmss.chainCount
  let digit (i : LeanXmss.ChainIndex) : HashSig.WinternitzDigit := HashSig.digestDigits digest i
  let ends := chains.map fun i ↦ Id.run (LeanXmss.Verification.recoverChain (m := Id) keccakF1600
    pk.parameter index i (digit i) (σ.chainValues i))
  let stream := keyStream (ends.flatMap (HashSig.littleEndianBytes 20))
  [("lx_claim", claimHint (HashSig.littleEndianBytes 20 pk.root)
      (HashSig.littleEndianBytes 20 pk.parameter) message.bytes.toList),
    ("lx_rand", randomizerHint (HashSig.littleEndianBytes 20 σ.randomizer)),
    ("lx_stream_edge", stream.2),
    ("lx_index", shifts.map lowWord),
    ("lx_windows", shifts.map fun x ↦ count (x % 2 ^ lxWindow)),
    ("lx_digits", digitHints (chains.map fun i ↦ (digit i).val)),
    ("wots_chain", chains.flatMap fun i ↦
      bytesCells (HashSig.littleEndianBytes 20 (σ.chainValues i))),
    ("lx_stream", stream.1),
    ("lx_sibs", (List.finRange LeanXmss.logLifetime).flatMap fun l ↦
      bytesCells (HashSig.littleEndianBytes 20 (σ.authenticationPath l))),
    ("lx_q", lxQ index.val)]

/-! ## A leanSPHINCS signature -/

/-- One layer of a leanSPHINCS signature, of the WOTS+C key `position index layer` signing `signed`,
from the layer's part of the signature `sig`: its codeword's digits, its key's stream (`keyStream`),
its path's siblings, and the root the layer reaches, which the layer above signs. -/
def sphincsLayer (P : List UInt8) (index layer : Nat) (sig signed : List UInt8) :
    (List Nat × (Entry × Entry) × List (List UInt8)) × List UInt8 :=
  let (tree, leaf) := Sphincs.position index layer
  let wots := sig.take (4 + Sphincs.chainCount * Sphincs.valueBytes)
  let digits := Id.run (Sphincs.digits (m := Id) keccakF1600 P layer tree leaf signed (wots.take 4))
  let values := Sphincs.chunks (wots.drop 4) Sphincs.valueBytes
  let ends := values.zipIdx.map fun (v, i) ↦ Id.run (Sphincs.chain (m := Id) keccakF1600 P layer
    tree leaf i v (digits.getD i 0) (Sphincs.chainLength - 1))
  let key := Id.run (Sphincs.tweakableHash (m := Id) keccakF1600 P
    (HashSig.address layer tree Sphincs.AddressType.wotsPublicKey leaf) ends.flatten)
  let path := Sphincs.chunks (sig.drop (4 + Sphincs.chainCount * Sphincs.valueBytes))
    Sphincs.valueBytes
  ((digits, keyStream ends.flatten, path),
    Id.run (Sphincs.climb (m := Id) (Sphincs.treeNode keccakF1600 P layer tree) key leaf path))

/-- The top layer's leaf windows, by their first bit and width (`SP_TOP_WINDOWS`, `SP_TOP_HEIGHT`). -/
def spTopWindows : List (Nat × Nat) := [(0, 7), (7, 7), (14, 6)]

/-- A top window's bits of the top leaf `top`, at their place in it. -/
def spTopBits (top : Nat) (window : Nat × Nat) : Nat :=
  top &&& (2 ^ window.2 - 1) * 2 ^ window.1

/-- A leanSPHINCS signature's hints: its claim's hint (`sp_claim`, `claimHint`); the randomizer
(`sp_rand`); the digest's bits no window reads (`sp_junk`): bytes `27` to `30` in a low limb, then
in the exponent byte `31`, byte `21`'s low `6` bits, byte `22`'s high `7` and byte `26`'s high `3`;
the streams' edges, the FORS key's then each layer's (`sp_edges`, `keyStream`); the index's parts
(`sp_index`): the bottom leaf `l₀` and the middle leaf `l₁`, then per top window (`spTopWindows`)
its bits `v` of the top leaf as their parts of the bottom layer's tree (`treeWord (v · 2^5)`), of
the middle layer's tree (`treeWord v`) and of the top layer's key pair, `BE_32(v)`'s byte `1`, then
its bytes `2` and `3`; the windows that spell the index in the exponent (`sp_index_windows`); each
FORS leaf index's halves in the exponent (`sp_fors_windows`); the FORS key's stream (`sp_roots`);
per FORS tree its secret (`sp_fors`), its siblings (`sp_fors_sibs`) and its leaf index's high half's
part of the address words of the leaf and the nodes above it (`sp_fors_q`, `indexWord`); per layer,
bottom first, the path's siblings (`sp_sibs`), the counter's bytes in the exponent (`sp_ctr`), the
key's stream (`sp_stream`), its codeword's digits in the exponent (`sp_digits`) and every chain's
start (`wots_chain`); then the upper top windows' parts of the address words below them
(`sp_top_q`). -/
def sphincsHints (pk : Sphincs.PublicKey) (message : HashSig.Message) (σ : Sphincs.Signature) :
    List (String × Entry) :=
  let P := pk.bytes.toList.take Sphincs.valueBytes
  let root := pk.bytes.toList.drop Sphincs.valueBytes
  let sig := σ.bytes.toList
  let R := sig.take Sphincs.valueBytes
  let digest := Id.run (Sphincs.keccak (m := Id) keccakF1600
    (Sphincs.messageDigestInput R P root message.bytes.toList))
  let (index, indices) := Id.run (Sphincs.messageDigest (m := Id) keccakF1600 R P root
    message.bytes.toList)
  let (tree, leaf) := Sphincs.position index 0
  let (l₀, l₁, top) := (index % 2 ^ 5, index / 2 ^ 5 % 2 ^ 5, index / 2 ^ 10)
  let byte (b : Nat) : Nat := (digest.getD b 0).toNat
  let half := 2 ^ (Sphincs.forsTreeHeight / 2)
  let openingBytes := (Sphincs.forsTreeHeight + 1) * Sphincs.valueBytes
  let openings := Sphincs.chunks ((sig.drop Sphincs.valueBytes).take
    (Sphincs.forsTreeCount * openingBytes)) openingBytes
  let roots := (indices.zip openings).zipIdx.map fun ((s, opening), c) ↦
    let node := Sphincs.forsNode (m := Id) keccakF1600 P tree leaf c
    Id.run (Sphincs.climb node (Id.run (node 0 s (opening.take Sphincs.valueBytes))) s
      (Sphincs.chunks (opening.drop Sphincs.valueBytes) Sphincs.valueBytes))
  let forsKey := Id.run (Sphincs.tweakableHash (m := Id) keccakF1600 P
    (HashSig.address 0 tree Sphincs.AddressType.forsRoots leaf) roots.flatten)
  let roots := keyStream roots.flatten
  let lower := 4 + Sphincs.chainCount * Sphincs.valueBytes + 5 * Sphincs.valueBytes
  let layerSigs := sig.drop (Sphincs.valueBytes + Sphincs.forsTreeCount * openingBytes)
  let parts := [layerSigs.take lower, (layerSigs.drop lower).take lower, layerSigs.drop (2 * lower)]
  let layers := (parts.zipIdx.foldl
    (fun (acc : List ((List Nat × (Entry × Entry) × List (List UInt8)) × List UInt8) ×
        List UInt8) (part, layer) ↦
      let (read, next) := sphincsLayer P index layer part acc.2
      (acc.1 ++ [(read, part)], next)) ([], forsKey)).1
  let topParts := spTopWindows.flatMap fun w ↦
    let v := spTopBits top w
    let kp := HashSig.bigEndian 4 v
    [treeWord (v * 2 ^ 5), treeWord v, lowBytesWord (List.replicate 7 0 ++ [kp.getD 1 0]),
      lowBytesWord [kp.getD 2 0, kp.getD 3 0]]
  [("sp_claim", claimHint root P message.bytes.toList),
    ("sp_rand", randomizerHint R),
    ("sp_junk", [lowBytesWord ((digest.drop 27).take 4), count (byte 31), count (byte 21 % 2 ^ 6),
      count (byte 22 / 2), count (byte 26 / 2 ^ 5)]),
    ("sp_edges", roots.2 ++ layers.flatMap fun ((_, stream, _), _) ↦ stream.2),
    ("sp_index", [lowWord l₀, lowWord l₁] ++ topParts),
    ("sp_index_windows", [count l₀, count l₁] ++
      spTopWindows.map fun w ↦ count (spTopBits top w / 2 ^ w.1)),
    ("sp_fors_windows", indices.flatMap fun s ↦ [count (s % half), count (s / half)]),
    ("sp_roots", roots.1)] ++
    (indices.zip openings).flatMap (fun (s, opening) ↦
      [("sp_fors", bytesCells (opening.take Sphincs.valueBytes)),
        ("sp_fors_sibs",
          (Sphincs.chunks (opening.drop Sphincs.valueBytes) Sphincs.valueBytes).flatMap bytesCells),
        ("sp_fors_q", (List.range (Sphincs.forsTreeHeight / 2 + 1)).map fun z ↦
          indexWord (s / half * half / 2 ^ z))]) ++
    layers.flatMap (fun ((digits, stream, path), part) ↦
      [("sp_sibs", path.flatMap bytesCells),
        ("sp_ctr", exponentBytes (part.take 4)),
        ("sp_stream", stream.1),
        ("sp_digits", digits.map count),
        ("wots_chain", (Sphincs.chunks
          ((part.take (4 + Sphincs.chainCount * Sphincs.valueBytes)).drop 4)
          Sphincs.valueBytes).flatMap bytesCells)]) ++
    [("sp_top_q", (spTopWindows.drop 1).flatMap fun w ↦
      (List.range' 1 w.1).map fun z ↦ indexWord (spTopBits top w / 2 ^ z))]

/-! ## LeanDA -/

/-- A blob matrix's hints: the claim's membership challenge (`da_challenge`), the blob count
(`da_n_blobs`), and every blob's cells, blob by blob, each symbol its memory word (`da_symbols`,
`LeanDa.Symbol.toE`). -/
def daHints (c : DaClaim) (w : Da.MatrixWitness) : List (String × Entry) :=
  [("da_challenge", [c.membershipChallenge]), ("da_n_blobs", [count w.rows.length])] ++
    w.rows.flatMap fun row ↦
      (List.range LeanDa.cellsPerRow).map fun j ↦
        ("da_symbols",
          ((row.drop (j * LeanDa.cellSymbols)).take LeanDa.cellSymbols).map LeanDa.Symbol.toE)

/-! ## A child -/

/-- What the deferring verifier reads of a child's proof (`verifyDeferred`'s run, over the
bytecode `bytecode` and the IV `iv`); none if it rejects the proof or its fresh claim. -/
def childRead (bytecode : List K) (iv : Digest256) (c : Child) : Option Read :=
  let publicInput := statementDigest iv c.statement
  match Id.run (Compile.run (m := Id) keccakF1600
      (verifyExecution (claimedBytecodeValue c.freshClaim) bytecode publicInput)
      ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, c.proof, [], {}⟩) with
  | some (_, s) => if s.proof.isEmpty then some s.read else none
  | none => none

/-- An opening's climb from tree index `index` (the root `1`, a leaf of a depth-`d` tree at
`2^d` plus its position): per level, the node's index, the node and its sibling; and the root. -/
def climbSteps : Nat → Digest256 → List Digest256 → List (Nat × Digest256 × Digest256) × Digest256
  | _, node, [] => ([], node)
  | index, node, s :: ss =>
    let parent := if index % 2 = 0 then keccak256 (digestBytes node ++ digestBytes s)
      else keccak256 (digestBytes s ++ digestBytes node)
    let (steps, root) := climbSteps (index / 2) parent ss
    ((index, node, s) :: steps, root)

/-- A leaf's words as the guest's cells: level `0`'s a `K` word each, a deeper level's two `K` words
each, limb `2` zero, three cells for every two of the leaf's `E` lanes. -/
def leafCells (first : Bool) (leaf : List K) : Entry :=
  if first then leaf.map ofK
  else (List.range (leaf.length / 2)).map fun i ↦
    E.ofLimbs (leaf.getD (2 * i) 0) (leaf.getD (2 * i + 1) 0) 0

/-- A level's cap depth: whole windows below the root, the last ending from
`log2 count - 5` to five levels below that, and at least two levels deep. -/
def capDepthOf (count depth : Nat) : Nat :=
  let near := min (max (log2Ceil count - (queryWindowBits - 1)) 2) depth
  depth - (depth - near) / queryWindowBits * queryWindowBits

/-- A level's distinct positions, ascending: each one's opening, the first query sampling it,
which opens it, and the others, which repeat it. -/
def openedPositions (openings : List Opening) : List (Opening × Nat × List Nat) :=
  ((openings.map (·.leafIndex)).eraseDups.mergeSort (· ≤ ·)).filterMap fun position ↦
    match openings.zipIdx.filter (·.1.leafIndex = position) with
    | (o, query) :: others => some (o, query, others.map (·.2))
    | [] => none

/-- How a path ties to the one before it in position order (`walk_link`): `0` with none before,
`2 + t` where the two part at level `t` below the cap, the highest bit their positions differ in,
and `1` where they part in the cap. -/
def pathTie (pathDepth : Nat) (before : Option Nat) (position : Nat) : Nat :=
  match before with
  | none => 0
  | some before =>
    let parting := Nat.log2 (position ^^^ before)
    if parting < pathDepth then 2 + parting else 1

/-- One level's Merkle hints, from whether it is level `0`, the zero words its leaves lead with and
its queries' openings, as the guest walks them (`level_queries`). The distinct positions' count
(`merkle_distinct`; at level `0`, walked two at a time, the pairs and whether one is left). Per
distinct position, ascending: the query that opens it and its path's tie (`merkle_slots`), its
leaf's cells past the zeros (`merkle_leaf_rows`), its path's siblings below the cap
(`merkle_children`), and each query that repeats it, with the one that opened it
(`merkle_repeats`). Then the cap's nodes by index (`merkle_caps`), and a flag per index, `1` at
each node below the root that a path climbs through (`merkle_cap_active`). -/
def levelHints (first : Bool) (zeros : Nat) (openings : List Opening) : List (String × Entry) :=
  let depth := (openings.head?.map (·.path.length)).getD 0
  let capDepth := capDepthOf openings.length depth
  let pathDepth := depth - capDepth
  let opened := openedPositions openings
  let distinct := opened.length
  let befores := none :: opened.map (some ·.1.leafIndex)
  let pushes := (List.zip befores opened).flatMap fun (before, o, query, others) ↦
    let tie := pathTie pathDepth before o.leafIndex
    [("merkle_slots", [count query, count tie]),
        ("merkle_leaf_rows", leafCells first (o.leaf.drop zeros))] ++
      (o.path.take pathDepth).map ("merkle_children", digestCells ·) ++
      others.map fun other ↦ ("merkle_repeats", [count other, count query])
  let climbs := opened.map fun (o, _) ↦
    climbSteps (2 ^ depth + o.leafIndex) (keccak256 (o.leaf.flatMap K.toBytes)) o.path
  let capSteps := climbs.flatMap fun (steps, _) ↦ steps.drop pathDepth
  let nodes := capSteps.foldl (fun (a : Array Digest256) step ↦
      (a.set! step.1 step.2.1).set! (step.1 ^^^ 1) step.2.2)
    (Array.replicate (2 * 2 ^ capDepth) (Vector.replicate 4 0))
  let nodes := climbs.foldl (fun (a : Array Digest256) (_, root) ↦ a.set! 1 root) nodes
  let active := capSteps.foldl (fun (a : Array E) step ↦ a.set! step.1 1)
    (Array.replicate (2 * 2 ^ capDepth) 0)
  ("merkle_distinct",
      if first then [count (distinct / 2), count (distinct % 2)] else [count distinct]) ::
    pushes ++
    [("merkle_caps", nodes.toList.flatMap digestCells), ("merkle_cap_active", active.toList)]

/-- Every level's Merkle hints, the first `first`, whose leaves lead with `zeros` zero words. -/
def merkleHints (first : Bool) (zeros : Nat) : List (List Opening) → List (String × Entry)
  | openings :: rest => levelHints first zeros openings ++ merkleHints false 0 rest
  | [] => []

/-- A side's blocks in the order the stacked leaf cube lays them out, by offset. -/
def blockOrder (sizes : List Nat) : List Nat :=
  let offsets := (stackOffsets sizes).1
  (List.range sizes.length).mergeSort fun i j ↦ offsets.getD i 0 ≤ offsets.getD j 0

def runHeads : List Nat → List Nat
  | a :: b :: l => if a = b then runHeads (b :: l) else a :: runHeads (b :: l)
  | l => l

/-- The group of each key of a run, numbered from `next`: a group is a maximal run of one key. -/
def runGroups : Nat → Option Nat → List Nat → List Nat
  | _, _, [] => []
  | next, prev, k :: ks =>
      if prev = some k then (next - 1) :: runGroups next prev ks
      else next :: runGroups (next + 1) (some k) ks

/-- A bus block's kappa source, as a key: the framework's three blocks `0` to `2`, a table's block
its table. -/
def blockKey (b : BusBlock) : Nat := 3 + b.owner

/-- Every side's block groups in layout order, each as `g` to its index over the three sides,
once per group, whose blocks are consecutive (`block_group_order`): push and pull after the
framework's three blocks, then count; a group is a maximal run of blocks of one kappa source
within a side. -/
def blockGroupOrder (layout : Layout) : Entry :=
  let framework := [0, layout.logMemory, layout.logBytecode]
  let sides := [(framework ++ layout.push.map (·.logRows), [0, 1, 2] ++ layout.push.map blockKey),
    (framework ++ layout.pull.map (·.logRows), [0, 1, 2] ++ layout.pull.map blockKey),
    (layout.count.map (·.logRows), layout.count.map blockKey)]
  (sides.foldl (fun (acc : Entry × Nat) side ↦
    let groups := runGroups acc.2 none side.2
    (acc.1 ++ (runHeads ((blockOrder side.1).map (groups.getD · 0))).map count,
      acc.2 + (runHeads groups).length)) ([], 0)).1

/-- The committed columns: every global column but those `q_keccak` carries and the `KECCAK`
virtual columns. -/
def committedColumns (layout : Layout) : List Nat :=
  (List.range layout.placements.length).filter fun c ↦
    (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns

/-- A global column's kappa source, as a key: the memory's three limbs and its final counts `0`, the
bytecode's final counts `1`, `q_keccak` `2`, a table's columns their table. -/
def colKey (c : Nat) : Nat :=
  if c < 4 then 0 else if c < 6 then c - 3 else 3 + (globalColumnBases.filter (· ≤ c)).length

/-- The committed columns' groups in stack order, each as `g` to its index, once per group,
whose columns are consecutive (`col_group_order`): a group is a maximal run of committed columns,
in their order, of one kappa source. -/
def colGroupOrder (layout : Layout) : Entry :=
  let columns := committedColumns layout
  let groups := runGroups 0 none (columns.map colKey)
  let offset := fun i ↦ (layout.placement (columns.getD i 0)).index
  (runHeads (((List.range columns.length).mergeSort fun i j ↦ offset i ≤ offset j).map
    (groups.getD · 0))).map count

/-- A child's hints: the scalars its proof sends, zero-padded to `streamCap` (`stream`); the
tables' rounds (`zc_tau_max`) and log heights (`table_logs`); the two layout orders; and every
level's Merkle hints (`merkleHints`), level `0`'s leaves past their zero lanes. Nothing for a proof
the deferring verifier rejects. -/
def childHints (bytecode : List K) (iv : Digest256) (c : Child) : List (String × Entry) :=
  match announcedLayoutAndRate bytecode c.proof, childRead bytecode iv c with
  | some (layout, _), some read =>
    let zeros := 2 ^ Whir.initialFold - layout.stackLanes
    let queries := merkleHints true zeros read.openings
    let rounds := layout.tableLogHeights.foldl max 0
    [("stream", read.scalars ++ List.replicate (streamCap - read.scalars.length) 0),
      ("zc_tau_max", [count rounds]),
      ("table_logs", layout.tableLogHeights.map count),
      ("col_group_order", colGroupOrder layout), ("block_group_order", blockGroupOrder layout)] ++
      queries
  | _, _ => []

/-! ## The node -/

def increasing : List Nat → Bool
  | a :: b :: l => a < b && increasing (b :: l)
  | _ => true

/-- The gaps between strictly increasing slots, each from the slot after the previous one. -/
def slotGaps : Nat → List Nat → List Nat
  | _, [] => []
  | next, o :: os => (o - next) :: slotGaps (o + 1) os

/-- A child's slots in one scheme's region, if any: the split, then, strictly increasing, the
flag `1` (`child_mono`) and the gaps (`child_claim_gap`), else the flag `0` and the slots
(`child_claim_index`). -/
def childSlotPushes (offsets : List Nat) : List (String × Entry) :=
  if offsets = [] then [] else
    ("signers_split", listSplit offsets.length) ::
      if increasing offsets then
        ("child_mono", [count 1]) :: (slotGaps 0 offsets).map fun d ↦ ("child_claim_gap", [count d])
      else ("child_mono", [count 0]) :: offsets.map fun o ↦ ("child_claim_index", [count o])

/-- The batching's hints: each round's `(g(1), g(∞))` (`bc_sumcheck_msgs`), and the bytecode's
value at the end (`bc_star_hint`). -/
def batchPushes (h : BatchingHints) : List (String × Entry) :=
  [("bc_sumcheck_msgs", h.sumcheckMessages.flatMap fun g ↦ [g.1, g.2]),
    ("bc_star_hint", [h.finalBytecodeValue])]

/-- The DA digest the node publishes, as the slot of `da_digests` it picks (`da_pick`): its own
(`n`, the children's count) when it checks a matrix or publishes zeros, else the first child whose
DA digest it publishes. -/
def daPick (s : NodeStatement) (w : NodeWitness) : Nat :=
  if w.daMatrix.isSome || s.claims.daDigest == zeroDigest then w.children.length
  else (w.children.findIdx? fun c ↦ c.statement.claims.daDigest == s.claims.daDigest).getD
    w.children.length

/-- **Every push of an honest run**, in the order an honest aggregation makes them: the node's
sizes (`meta`) and IV (`fiat_shamir_iv`), the claim lists (`claims`) and the
duplicates (`dup_claims`), each raw signature's slot (`raw_index`, `sp_raw_index`) and hints, each
child's sizes (`child_meta`), slots, carried claim (`child_defer`), DA digest (`child_da`) and
hints, the batching's hints or a leaf's deferred value (`leaf_defer`), the blob matrix's hints and
the DA digest's pick. -/
def honestPushes (bytecode : List K) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    List (String × Entry) :=
  let rawX := w.xmssSignatures
  let rawS := w.sphincsSignatures
  let xr := coveragePlan s.claims.xmss (rawX.map (·.1)) (w.children.map (·.statement.claims.xmss))
  let sr := coveragePlan s.claims.sphincs (rawS.map (·.1))
    (w.children.map (·.statement.claims.sphincs))
  let xCells := fun (c : LeanXmssClaim) ↦ cellsOfBytes c.bytes
  let sCells := fun (c : LeanSphincsClaim) ↦ cellsOfBytes c.bytes
  [("meta", [count s.claims.xmss.length, count xr.duplicates.length, count rawX.length,
      count s.claims.sphincs.length, count sr.duplicates.length, count rawS.length,
      count w.children.length, count ((w.daMatrix.map fun _ ↦ 1).getD 0)]),
    ("fiat_shamir_iv", digestCells iv)] ++
  listPushes "claims" (s.claims.xmss.map xCells) ++
  listPushes "claims" (s.claims.sphincs.map sCells) ++
  (xr.duplicates.map xCells ++ sr.duplicates.map sCells).map ("dup_claims", ·) ++
  (rawX.zip xr.directSlots).flatMap (fun (c, slot) ↦
    ("raw_index", [count slot]) :: xmssHints c.1.1.fields c.1.2 c.2.fields) ++
  (rawS.zip sr.directSlots).flatMap (fun (c, slot) ↦
    ("sp_raw_index", [count slot]) :: sphincsHints c.1.1 c.1.2 c.2) ++
  ((w.children.zip xr.childSlots).zip sr.childSlots).flatMap (fun ((c, xs), ss) ↦
    ("child_meta",
        [count c.statement.claims.xmss.length, count c.statement.claims.sphincs.length]) ::
      childSlotPushes xs ++ childSlotPushes ss ++
      [("child_defer", c.statement.deferredClaim.toWords),
        ("child_da", digestCells c.statement.claims.daDigest)] ++
      childHints bytecode iv c) ++
  (if w.children = [] then [("leaf_defer", [s.deferredClaim.bytecodeValue])]
    else batchPushes w.batchingHints) ++
  (w.daMatrix.map (fun c ↦ daHints c.1 c.2)).getD [] ++
  [("da_pick", [count (daPick s w)])]

end LeanVM.Guest.Prover

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Prover

/-- **The witness streams** on the statement `s`, from the witness `w`, under the IV `iv`: the
honest pushes, by stream. Of the bytecode `bytecode`, the deferring verifier reads only the
length. -/
def guestStreams (bytecode : List K) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    Prover.Streams :=
  Prover.group (Prover.honestPushes bytecode iv s w)

/-- **The guest's advice** on a node: `main`'s frame size and the compiler's hints by `pc`,
generated (`Statement/Data/AdviceHints*.lean`), and the witness streams. -/
def guestAdvice (bytecode : List K) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    Exec.Advice :=
  ⟨Data.adviceMainFrame, Data.adviceHints, guestStreams bytecode iv s w⟩

/-- **The guest's execution on a node**: the executor's run of the guest program `guest` on the
statement's digest under `guest`'s IV, with the guest's advice; the execution, or the `pc` and
fault it stops at. `guest` is `guestProgram`, an argument so that a run may pass an equal program
whose instructions read faster. -/
def guestExecution (guest : LeanIsaProgram) (s : NodeStatement) (w : NodeWitness) :
    Except (Nat × Exec.Fault) (Execution guest) :=
  let iv := deployedIv guest
  Exec.execute guest (PublicInput.ofDigest (statementDigest iv s))
    (guestAdvice (bytecodeWords guest) iv s w)

/-- **The guest's prover**: the honest prover's (`prove`, over `π`, at the rate `2^-ρ`, `fuel`
nonces per proof of work) proof of the guest's execution on the node; `none` if the executor
stops. -/
def guestProve {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (guest : LeanIsaProgram) (s : NodeStatement) (w : NodeWitness) (ρ fuel : Nat) :
    m (Option Proof) :=
  match guestExecution guest s w with
  | .ok t => prove π guest (PublicInput.ofDigest (statementDigest (deployedIv guest) s)) t ρ fuel
  | .error _ => pure none

end LeanVM.Guest

end
