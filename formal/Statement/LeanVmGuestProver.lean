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

/-- 16 bytes as a cell, limb `0` the first 8. -/
def cellOfBytes (b : List UInt8) : E :=
  E.ofLimbs (K.ofLane (littleEndianLane b 0)) (K.ofLane (littleEndianLane b 1))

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

/-- A codeword's digits as the guest dispatches on them: `size` at a time, then the rest, each
group's index in base 4, its first digit most significant, in the exponent. -/
def digitHints (size : Nat) (digits : List Nat) : List Entry :=
  (List.range ((digits.length + size - 1) / size)).map fun i ↦
    [count (((digits.drop (size * i)).take size).foldl (fun b d ↦ 4 * b + d) 0)]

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

/-- An 18-byte value of either scheme as the guest reads it: its 32-byte slot's two cells, its
first 16 bytes, then its last two and zeros. -/
def valueCells (v : HashSig.Digest) : Entry :=
  cellsOfBytes (HashSig.littleEndianBytes 18 v ++ List.replicate 14 0)

/-- A value of at most 18 bytes (`v`'s first 18) as its 32-byte slot's two cells, zeros past it:
its first 16 bytes, then the rest. -/
def bytesCells (v : List UInt8) : Entry :=
  cellsOfBytes (v.take 18 ++ List.replicate (32 - (v.take 18).length) 0)

/-- A randomizer `r` (`18` bytes) as the guest hints it: its first 16 bytes as a cell, then its
last two in the exponent. -/
def randomizerHint (r : List UInt8) : Entry :=
  [cellOfBytes (r.take 16), count (r.getD 16 0).toNat, count (r.getD 17 0).toNat]

/-- `v`'s low 32 bits, big-endian, at a lane's bytes `4` to `7`, as a word: the part of a node's
address word, its hash input's lane `4` (`w2 ‖ w3`, `w3` a node's index), that `v`'s bits give. -/
def indexWord (v : Nat) : E :=
  ofK (K.ofLane (littleEndianLane (List.replicate 4 0 ++ Sphincs.bigEndian 4 v) 0))

/-- `v`'s low 24 bits, big-endian, at a lane's bytes `0` to `2`, as a word: the part of an
address's lane `3` that a tree number `v` gives. -/
def treeWord (v : Nat) : E :=
  ofK (K.ofLane (littleEndianLane (Sphincs.bigEndian 3 v) 0))

/-- A key's hash input `P ‖ ADRSc ‖ values`, its 40-byte prefix zero, padded as Keccak-256 pads
it (`padFirst` after it, `padLast` in its last block's last byte). -/
def paddedKeyInput (values : List UInt8) : List UInt8 :=
  let input := List.replicate 40 0 ++ values
  let length := (input.length / rate + 1) * rate
  ((input ++ List.replicate (length - input.length) 0).modify input.length (· ^^^ padFirst)).modify
    (length - 1) (· ^^^ padLast)

/-- **A key's grid** as the guest hints it, from the `values` its hash input `P ‖ ADRSc ‖ values`
holds (`paddedKeyInput`, `values` a multiple of 8 bytes long): grid cell `k` is the input's cell
`k + 2`, its lanes `2k + 4` and `2k + 5`, so value byte `b` is grid byte `8 + b`. The grid cells
from `1` on that hold only values, then the edges, a lane each: grid cell `0`'s high limb (the
values' first 8 bytes) and, where the values end halfway through a cell, that cell's low limb. -/
def keyGrid (values : List UInt8) : Entry × Entry :=
  let padded := paddedKeyInput values
  let lane (l : Nat) : K := K.ofLane (littleEndianLane padded l)
  let stop := 8 + values.length
  ((List.range (stop / 16 - 1)).map (fun k ↦ E.ofLimbs (lane (2 * k + 6)) (lane (2 * k + 7))),
    ofK (lane 5) :: if stop % 16 = 8 then [ofK (lane (2 * (stop / 16) + 4))] else [])

/-- A leaf index window's part of the address words of the nodes `1` to `nodes` of a window
below it: the bits of the index `index` that the window's mask `mask` keeps, shifted right by each
node's height (`indexWord`). -/
def windowQ (index mask nodes : Nat) : Entry :=
  (List.range nodes).map fun z ↦ indexWord ((index &&& mask) / 2 ^ (z + 1))

/-! ## A raw signature's claim -/

end LeanVM.Guest.Prover

/-- The bytes an aggregate's claim of `(pk, m)` is built from: the digest's input with the
randomizer and the leaf index zero. -/
def LeanXmss.claimDigestInput (publicKey : LeanXmss.PublicKeyFields) (message : HashSig.Message) :
    HashSig.HashInput :=
  LeanXmss.digestInput 0 publicKey.parameter publicKey.root message ⟨0, by decide⟩

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Protocol.KeccakHash

/-- **A claim's eight cells**, either scheme's, from its public parameter `p` (`18` bytes), its
message digest's input `x` (at most a block, the randomizer zero) and the first of its message's
three lane pairs `m`: `p` as the cells `(p[0…8), p[8…16))` and `(p[16…18), 0)`, the limbs a
hash input's even layout reads it in, then `x`'s first block (`padBlock`ed if shorter than a block)
as its lanes `2` to `7` and `m` to `m + 5`, two a cell, a lane past the block zero; the other lanes
are the same for every claim of a scheme, and the guest program reads them as constants
(`lean_ethereum.py`). -/
def packedClaimCells (p x : List UInt8) (m : Nat) : List E :=
  let block := if x.length < rate then padBlock x else x
  let lane (l : Nat) : K := K.ofLane (littleEndianLane block l)
  let pLane (l : Nat) : K := K.ofLane (littleEndianLane p l)
  [E.ofLimbs (pLane 0) (pLane 1), E.ofLimbs (pLane 2) 0, E.ofLimbs (lane 2) (lane 3),
    E.ofLimbs (lane 4) (lane 5), E.ofLimbs (lane 6) (lane 7), E.ofLimbs (lane m) (lane (m + 1)),
    E.ofLimbs (lane (m + 2)) (lane (m + 3)), E.ofLimbs (lane (m + 4)) (lane (m + 5))]

/-- A leanXMSS claim's cells: from the key's public parameter and the message digest's input
`R ‖ P ‖ root ‖ M' ‖ BE_32(e)` with `R` and the leaf index `e` zero (`LeanXmss.claimDigestInput`),
its message's lanes from `10`: a claim holds no leaf index. -/
def LeanXmssClaim.cells (claim : LeanXmssClaim) : List E :=
  let f := claim.1.fields
  packedClaimCells (HashSig.littleEndianBytes 18 f.parameter)
    (LeanXmss.claimDigestInput f claim.2) 10

/-- A leanSPHINCS claim's cells: from the key's `P` (its first 18 bytes, the root the rest) and the
message digest's input with the randomizer zero (`Sphincs.messageDigestInput`), its message's lanes
from `12`. -/
def LeanSphincsClaim.cells (claim : LeanSphincsClaim) : List E :=
  let pk := claim.1.bytes.toList
  packedClaimCells (pk.take 18)
    (Sphincs.messageDigestInput (List.replicate 18 0) (pk.take 18) (pk.drop 18)
      claim.2.bytes.toList) 12

end LeanVM.Node

namespace LeanVM.Guest.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

/-- A limb's low 16 bits as a value slot's second cell holds them: `(u, 0)`. -/
def piece16 (limb : UInt64) : E := ofK (K.ofLane (limb &&& 0xffff))

/-- A limb's low 32 bits as a value read's message cell `4` holds them: `(0, x^32 u)`. -/
def piece32 (limb : UInt64) : E := E.ofLimbs 0 (K.ofLane ((limb &&& 0xffffffff) <<< 32))

/-- **A raw signature's claim hint**, either scheme's, from its claim's cells `c` (`canonical_claim`,
`lean_ethereum.py`): the cells, the third plus `z`'s low 16 bits (`piece16`); the cells the rows
pinning them read where cells `3` to `5` hold limb pairs: `(0, x^32 u)` for `u` cell `3`'s low
limb's top 32 bits, then `(c₃ high, c₄ low)`, `(c₄ high, c₅ low)` and `(c₅ high, 0)`; `z`'s next 32
bits (`piece32`), `b4`, zero, `z`'s low 16 bits; then `rest`. `z` is the root's last 6 bytes, cell
`4`'s low 48 bits. -/
def claimHint (c : List E) (b4 : E) (rest : Entry) : Entry :=
  let cell (i : Nat) : E := c.getD i 0
  let z := (cell 4).c0.lane
  [cell 0, cell 1, cell 2 + piece16 z, cell 3, cell 4, cell 5, cell 6, cell 7,
    E.ofLimbs 0 (K.ofLane ((cell 3).c0.lane >>> 32 <<< 32)), E.ofLimbs (cell 3).c1 (cell 4).c0,
    E.ofLimbs (cell 4).c1 (cell 5).c0, E.ofLimbs (cell 5).c1 0, piece32 (z >>> 16), b4, 0,
    piece16 z] ++ rest

/-- A raw leanXMSS signature's claim hint (`lx_claim`, `verify_lean_xmss`), from its claim's cells
`c` (`claimHint`): cell `5`'s message bytes `M[0…6)` as a 16-bit piece and a `piece32`, the latter
`b4`; cell `7`'s low 48 bits, `M[30…36)`, as three 16-bit pieces; then cell `5`'s high limb. -/
def lxClaimHint (c : List E) : Entry :=
  let m0 := (c.getD 5 0).c0.lane >>> 16
  let m2 := (c.getD 7 0).c0.lane
  claimHint c (piece32 (m0 >>> 16))
    [piece16 m0, piece16 m2, piece16 (m2 >>> 16), piece16 (m2 >>> 32), ofK (c.getD 5 0).c1]

/-- A raw leanSPHINCS signature's claim hint (`sp_claim`, `verify_lean_sphincs`), from its claim's
cells `c` (`claimHint`): cell `7`'s message bytes `M[32…36)` as two 16-bit pieces. -/
def spClaimHint (c : List E) : Entry :=
  let m2 := (c.getD 7 0).c0.lane
  claimHint c 0 [piece16 m2, piece16 (m2 >>> 16)]

/-! ## A leanXMSS signature -/

/-- Each leanXMSS path window `m` above the first's part of the address words of the first
window's nodes, `1` to `lxWindow` (`lx_q`, `windowQ`). -/
def lxQ (index : Nat) : Entry :=
  (List.range (LeanXmss.logLifetime / lxWindow - 1)).flatMap fun m ↦
    windowQ index ((2 ^ lxWindow - 1) * 2 ^ (lxWindow * (m + 1))) lxWindow

/-- A leanXMSS signature's hints: its claim's hint (`lx_claim`, `lxClaimHint`), the leaf index
shifted by each multiple of `lxWindow` (`lx_index`) and those windows in the exponent
(`lx_windows`), the windows' parts of the nodes' address words (`lx_q`, `lxQ`), the one-time public
key's grid and edges (`lx_stream`, `lx_stream_edges`, `keyGrid`), the path's siblings from the leaf
up, one push (`lx_sibs`), the randomizer (`lx_rand`), the codeword's digits (`lx_digits`,
`digitGroup` at a time, one push), then each walked chain's start, a chain whose digit is below
`chainLength - 1` (`wots_chain`). -/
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
  let grid := keyGrid (ends.flatMap (HashSig.littleEndianBytes 18))
  [("lx_claim", lxClaimHint (LeanXmssClaim.cells (pk.toPublicKey, message))),
    ("lx_index", shifts.map fun x ↦ ofK (K.ofBits x)),
    ("lx_windows", shifts.map fun x ↦ count (x % 2 ^ lxWindow)),
    ("lx_q", lxQ index.val),
    ("lx_stream", grid.1),
    ("lx_stream_edges", grid.2),
    ("lx_sibs", (List.finRange LeanXmss.logLifetime).flatMap fun l ↦
      valueCells (σ.authenticationPath l)),
    ("lx_rand", randomizerHint (HashSig.littleEndianBytes 18 σ.randomizer)),
    ("lx_digits", (digitHints digitGroup (chains.map fun i ↦ (digit i).val)).flatten)] ++
    (chains.filter fun i ↦ (digit i).val < HashSig.chainLength - 1).map fun i ↦
      ("wots_chain", valueCells (σ.chainValues i))

/-! ## A leanSPHINCS signature -/

/-- `n` as a word, its low limb `n` (mod `2^64`). -/
def lowWord (n : Nat) : E := ofK (K.ofBits n)

/-- One layer's hints, of the WOTS+C key `position index layer` signing `signed`, from the layer's
part of the signature `sig`: its counter's 4 bytes, big-endian, in the exponent (`sp_ctr`); its
key's grid and edge (`sp_stream`, `sp_stream_lane`, `keyGrid`); its encoding's digits in the
exponent (`sp_digits`); each walked chain's start, a chain whose digit is below `chainLength - 1`
(`wots_chain`); the path's siblings from the leaf up, one push (`sp_sibs`); and the root the layer
reaches, which the layer above signs. -/
def sphincsLayer (P : List UInt8) (index layer : Nat) (sig signed : List UInt8) :
    List (String × Entry) × List UInt8 :=
  let (tree, leaf) := Sphincs.position index layer
  let wots := sig.take (4 + Sphincs.chainCount * Sphincs.valueBytes)
  let digits := Id.run (Sphincs.digits (m := Id) keccakF1600 P layer tree leaf signed (wots.take 4))
  let values := Sphincs.chunks (wots.drop 4) Sphincs.valueBytes
  let ends := values.zipIdx.map fun (v, i) ↦ Id.run (Sphincs.chain (m := Id) keccakF1600 P layer
    tree leaf i v (digits.getD i 0) (Sphincs.chainLength - 1))
  let key := Id.run (Sphincs.tweakableHash (m := Id) keccakF1600 P
    (Sphincs.address layer tree Sphincs.AddressType.wotsPublicKey leaf) ends.flatten)
  let path := Sphincs.chunks (sig.drop (4 + Sphincs.chainCount * Sphincs.valueBytes))
    Sphincs.valueBytes
  let grid := keyGrid ends.flatten
  ([("sp_ctr", exponentBytes (wots.take 4)),
      ("sp_stream", grid.1),
      ("sp_stream_lane", grid.2),
      ("sp_digits", digits.map count)] ++
    ((values.zip digits).filter (·.2 < Sphincs.chainLength - 1)).map
      (fun (v, _) ↦ ("wots_chain", bytesCells v)) ++
    [("sp_sibs", path.flatMap bytesCells)],
    Id.run (Sphincs.climb (m := Id) (Sphincs.treeNode keccakF1600 P layer tree) key leaf path))

/-- The top layer's leaf windows, as masks of its bits: `0` to `2`, `3` to `10` and `11` to `17`. -/
def spTopWindows : List Nat := [2 ^ 3 - 1, (2 ^ 8 - 1) * 2 ^ 3, (2 ^ 7 - 1) * 2 ^ 11]

/-- A leanSPHINCS signature's hints: its claim's hint (`sp_claim`, `spClaimHint`); the index's
pieces, the bottom leaf `l₀`, the middle leaf `l₁`, the top leaf `l₂` and `l₂` above its bits `3`
and `11` (`sp_index`), and the digest's bytes that spell them in the exponent, byte `23`, byte `22`'s
low `5` bits and its high `3`, bytes `21` and `20` (`sp_index_windows`); the randomizer
(`sp_rand`); each FORS leaf index's low and high `5`-bit halves in the exponent (`sp_fors_windows`);
the digest's last lane (`sp_junk`); `l₂`'s windows (`spTopWindows`) as their parts of lane `3`'s
tree number (`sp_g`, `treeWord`) and the second and third windows as their parts of the address
words of the nodes below them, nodes `1` to `3` and `1` to `11` (`sp_top_q`, `windowQ`); per FORS
tree, its secret (`sp_fors`), its path's siblings, one push (`sp_fors_sibs`), and its leaf index's
high half as its part of the address words of the leaf and nodes `1` to `5` (`sp_fors_q`); the FORS
key's grid and edges (`sp_roots`, `sp_roots_edges`, `keyGrid`); then each layer's hints
(`sphincsLayer`), bottom first. -/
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
  let (l₀, l₁, l₂) := (index % 2 ^ 5, index / 2 ^ 5 % 2 ^ 5, index / 2 ^ 10)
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
    (Sphincs.address 0 tree Sphincs.AddressType.forsRoots leaf) roots.flatten)
  let grid := keyGrid roots.flatten
  let lower := 4 + Sphincs.chainCount * Sphincs.valueBytes + 5 * Sphincs.valueBytes
  let layers := sig.drop (Sphincs.valueBytes + Sphincs.forsTreeCount * openingBytes)
  let parts := [layers.take lower, (layers.drop lower).take lower, layers.drop (2 * lower)]
  let walk := parts.zipIdx.foldl (fun (acc : List (String × Entry) × List UInt8) (part, layer) ↦
    let (pushes, next) := sphincsLayer P index layer part acc.2
    (acc.1 ++ pushes, next)) ([], forsKey)
  [("sp_claim", spClaimHint (LeanSphincsClaim.cells (pk, message))),
    ("sp_index", [l₀, l₁, l₂, l₂ / 2 ^ 3, l₂ / 2 ^ 11].map lowWord),
    ("sp_index_windows", [byte 23, byte 22 % 2 ^ 5, byte 22 / 2 ^ 5, byte 21, byte 20].map count),
    ("sp_rand", randomizerHint R),
    ("sp_fors_windows", indices.flatMap fun s ↦ [count (s % half), count (s / half)]),
    ("sp_junk", [ofK (K.ofLane (littleEndianLane digest 3))]),
    ("sp_g", spTopWindows.map fun mask ↦ treeWord (l₂ &&& mask)),
    ("sp_top_q", windowQ l₂ (spTopWindows.getD 1 0) 3 ++ windowQ l₂ (spTopWindows.getD 2 0) 11)] ++
    (indices.zip openings).flatMap (fun (s, opening) ↦
      [("sp_fors", bytesCells (opening.take Sphincs.valueBytes)),
        ("sp_fors_sibs",
          (Sphincs.chunks (opening.drop Sphincs.valueBytes) Sphincs.valueBytes).flatMap bytesCells),
        ("sp_fors_q", (List.range (Sphincs.forsTreeHeight / 2 + 1)).map fun z ↦
          indexWord (s / half * half / 2 ^ z))]) ++
    [("sp_roots", grid.1), ("sp_roots_edges", grid.2)] ++
    walk.1

/-! ## LeanDA -/

/-- A blob matrix's hints: the claim's membership challenge (`da_challenge`), the blob count
(`da_n_blobs`), and every blob's cells, blob by blob (`da_symbols`). -/
def daHints (c : DaClaim) (w : Da.MatrixWitness) : List (String × Entry) :=
  [("da_challenge", [c.membershipChallenge]), ("da_n_blobs", [count w.rows.length])] ++
    w.rows.flatMap fun row ↦
      (List.range LeanDa.cellsPerRow).map fun j ↦
        ("da_symbols", (row.drop (j * LeanDa.cellSymbols)).take LeanDa.cellSymbols)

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

/-- A leaf's words as the guest's cells: level `0`'s a `K` word each, a deeper level's an `E` word
of two `K` words each. -/
def leafCells (first : Bool) (leaf : List K) : Entry :=
  if first then leaf.map ofK
  else (List.range (leaf.length / 2)).map fun i ↦
    E.ofLimbs (leaf.getD (2 * i) 0) (leaf.getD (2 * i + 1) 0)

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

/-- A kappa source `(source, adj)` as a key, the kappa being the source's log size plus `adj`:
source `0` the constant zero, `1` the memory, `2 + t` table `t`. -/
def kappaKey (source adj : Nat) : Nat := source + 64 * adj

/-- A bus block's kappa source, as a key (`kappaKey`): its owner's table. -/
def blockKey (b : BusBlock) : Nat := kappaKey (2 + b.owner) 0

/-- Every side's block groups in layout order, each as `g` to its index over the three sides,
once per group, whose blocks are consecutive (`block_group_order`): push and pull after the
framework's three blocks (the state, the memory, the bytecode), then count; a group is a maximal
run of blocks of one kappa source within a side. -/
def blockGroupOrder (layout : Layout) : Entry :=
  let framework := [0, layout.logMemory, layout.logBytecode]
  let keys := [kappaKey 0 0, kappaKey 1 0, kappaKey 0 layout.logBytecode]
  let sides := [(framework ++ layout.push.map (·.logRows), keys ++ layout.push.map blockKey),
    (framework ++ layout.pull.map (·.logRows), keys ++ layout.pull.map blockKey),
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

/-- A global column's kappa source, as a key: the memory's two limbs and its final counts the
memory's, the bytecode's final counts its size, `q_keccak` the `KECCAK` table's plus its slot
bits, a table's columns their table. -/
def colKey (logBytecode c : Nat) : Nat :=
  if c < 3 then kappaKey 1 0 else if c = 3 then kappaKey 0 logBytecode
  else if c = 4 then kappaKey (2 + opKeccak) qkeccakSlotBits
  else kappaKey (1 + (globalColumnBases.filter (· ≤ c)).length) 0

/-- The committed columns' groups in stack order, each as `g` to its index, once per group,
whose columns are consecutive (`col_group_order`): a group is a maximal run of committed columns,
in their order, of one kappa source. -/
def colGroupOrder (layout : Layout) : Entry :=
  let columns := committedColumns layout
  let groups := runGroups 0 none (columns.map (colKey layout.logBytecode))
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

/-- The batching's hints: the proof of work's nonce (`batchLambdaGrindBits` is nonzero) and each
round's `(g(1), g(∞))`, a round grinding `0` bits (`bc_sumcheck_msgs`), and the bytecode's value at
the end (`bc_star_hint`). -/
def batchPushes (h : BatchingHints) : List (String × Entry) :=
  [("bc_sumcheck_msgs", h.lambdaGrindNonce :: h.sumcheckMessages.flatMap fun g ↦ [g.1, g.2]),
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
  let xr := coveragePlan s.claims.xmss (rawX.map (·.1.toClaim))
    (w.children.map (·.statement.claims.xmss))
  let sr := coveragePlan s.claims.sphincs (rawS.map (·.1.toClaim))
    (w.children.map (·.statement.claims.sphincs))
  [("meta", [count s.claims.xmss.length, count xr.duplicates.length, count rawX.length,
      count s.claims.sphincs.length, count sr.duplicates.length, count rawS.length,
      count w.children.length, count ((w.daMatrix.map fun _ ↦ 1).getD 0)]),
    ("fiat_shamir_iv", digestCells iv)] ++
  listPushes "claims" (s.claims.xmss.map (·.toList)) ++
  listPushes "claims" (s.claims.sphincs.map (·.toList)) ++
  (xr.duplicates.map (·.toList) ++ sr.duplicates.map (·.toList)).map ("dup_claims", ·) ++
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
