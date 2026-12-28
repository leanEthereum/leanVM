import LeanVM.Prover.Fast.Guest
import LeanVM.Guest.Hints
import LeanVMTests.Runs

-- The library code the runs call, compiled with the copies.
fast_copy_modules LeanVM.Facts.NodeRelation LeanVM.Guest.Hints LeanVM.Guest.AcceptableChild

/-!
# Tests: the honest hint generator on a raw-signature leaf, run

A leaf holding one leanXMSS claim by a signature: the streams it pops and the number of entries
of each, the node's own entries in full, and the signature's entries as `lean_xmss_hints` lays
them out (its claim's hint, the randomizer, the one-time key's stream and its edge, the leaf index
shifted by each multiple of 8 and those windows, the windows' parts of the nodes' address words,
the path's siblings in one push, the codeword's digit groups in one push, then every chain's start
in one push). The signature is not a valid one: the generator computes what an honest run pops,
whatever it is given. The address and tree words and the key stream's shape. And the coverage
planner on claims held twice: by a raw signature and two children, and by both children.
Compiled (`lake exe test-runs`); `lake exe guest-diff` checks the generator against Rust
aggregations.
-/

namespace LeanVMTests.Guest.Hints

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Core LeanVM.Guest
open LeanVM.Guest.Hints LeanVM.Guest.Coverage

/-- `n`'s 20 bytes, little-endian. -/
def le20 (n : Nat) : List UInt8 := (List.range 20).map fun k ↦ (n / 256 ^ k).toUInt8

/-- `P = 0x5678`, then the root `0x1234`. -/
def key : LeanXmss.PublicKey := ⟨Vector.ofFn fun i ↦ (le20 0x5678 ++ le20 0x1234).getD i 0⟩

def message : HashSig.Message := ⟨Vector.ofFn fun i ↦ i.val.toUInt8⟩

/-- The signature at the leaf index `2^16 + 2`, the randomizer `7`, chain `i`'s value `i`, the path's
node `100 + l` at level `l`. -/
def signature : LeanXmss.Signature :=
  let bytes := HashSig.bigEndian 4 0x10002 ++ le20 7 ++
    (List.range LeanXmss.chainCount).flatMap le20 ++ (List.range 32).flatMap fun l ↦ le20 (100 + l)
  ⟨Vector.ofFn fun i ↦ bytes.getD i 0⟩

def iv : Digest256 := keccak256 [1, 2, 3]

def leaf : NodeStatement :=
  ⟨⟨[(key, message)], [], [], zeroDigest⟩, ⟨List.replicate 23 0, 5⟩⟩

def witness : NodeWitness :=
  ⟨[], [((key, message), signature)], [], [], none, none, ⟨[], 0⟩⟩

def streams : Streams := honestStreams [] iv leaf witness

def get (n : String) : List Entry := (streams.lookup n).getD []

test_runs runs := [
  ("the streams in the order of their first push, and their entry counts", fun _ ↦
    streams.map (fun s ↦ (s.1, s.2.length)) ==
      [("meta", 1), ("fiat_shamir_iv", 1), ("signers_split", 1), ("claims", 1), ("raw_index", 1),
        ("lx_claim", 1), ("lx_rand", 1), ("lx_stream_edge", 1), ("lx_index", 1), ("lx_windows", 1),
        ("lx_digits", 1), ("wots_chain", 1), ("lx_stream", 1), ("lx_sibs", 1), ("lx_q", 1),
        ("leaf_defer", 1), ("da_pick", 1)]),
  ("the node's own entries", fun _ ↦
    get "meta" == [[count 1, count 0, count 1, count 0, count 0, count 0, count 0, count 0, count 0,
      count 0, count 0, count 0]] &&
    get "fiat_shamir_iv" == [digestCells iv] &&
    get "signers_split" == [[count 0, count 0, count 1]] &&
    get "claims" == [Prover.cellsOfBytes (LeanXmssClaim.bytes (key, message))] &&
    (get "claims").map List.length == [5] &&
    get "raw_index" == [[count 0]] &&
    get "leaf_defer" == [[5]] &&
    -- No blob matrix and no child: the node publishes its own slot, zeros.
    get "da_pick" == [[count 0]]),
  -- The claim's hint is 13 cells; its values are pinned to the Rust's in `Guest/Inputs.lean`
  -- (`xmss_hint`, `sphincs_hint`). The leaf index `2^16 + 2` shifted right by `0, 8, 16, 24`, and
  -- those shifts' low bytes in the exponent; of the windows above the first, only the second has a
  -- bit, `2^16`, so its part of node `z`'s address word is `BE32(2^(16 - z))`.
  ("the claim, the leaf index, its windows and their address words", fun _ ↦
    (get "lx_claim").map List.length == [13] &&
    get "lx_index" == [[lowWord 0x10002, lowWord 0x100, lowWord 1, lowWord 0]] &&
    get "lx_windows" == [[count 2, count 0, count 1, count 0]] &&
    get "lx_q" == [List.replicate 8 0 ++ (List.range' 1 16).map (fun z ↦ indexWord (2 ^ (16 - z))) ++
      List.replicate 24 0]),
  -- `BE32(0x8000)`'s last two bytes at bytes 0 and 1 of the high limb, and `BE32(0x123456)` after
  -- a zero byte in the low one, as `index_word` and `tree_word` write them.
  ("an address word and a tree word", fun _ ↦
    indexWord 0x8000 == E.ofLimbs 0 (K.ofLane 0x80) 0 && indexWord 0 == 0 &&
    treeWord 0x123456 == ofK (K.ofLane 0x5634120000)),
  -- The randomizer `7`: its first 16 bytes, then its last four in the low limb of a second cell.
  -- The chains' starts, chain `i`'s value `i`, in chain order, one push.
  ("the randomizer and the chain starts", fun _ ↦
    get "lx_rand" == [[cellOfBytes [7], 0]] &&
    get "wots_chain" == [(List.range LeanXmss.chainCount).flatMap fun i ↦
      bytesCells (le20 i)]),
  -- The sibling of every node on the path, from the leaf up, `100 + l` at level `l`, one push.
  ("the path", fun _ ↦
    get "lx_sibs" == [(List.range 32).flatMap fun l ↦ bytesCells (le20 (100 + l))]),
  -- The digits in one push, a group of `digitGroup` digits per entry; the one-time public key's
  -- stream and its edge's two cells.
  ("the digits and the stream", fun _ ↦
    (get "lx_digits").map List.length == [LeanXmss.chainCount / digitGroup] &&
    (get "lx_stream").map List.length == [97] && (get "lx_stream_edge").map List.length == [2]),
  -- A key stream's cells and edge: the input `P ‖ ADRSc ‖ values` has its first `82` bytes zero
  -- (block `0` reads the first two values from value slots), the stream is cells `5` to the one
  -- before the last, the edge that cell's two low limbs.
  ("the key stream", fun _ ↦
    let values := (List.range 1600).map Nat.toUInt8
    let stream := keyStream values
    stream.1.length == 97 && stream.1.head? == some (cellOfBytes (List.replicate 2 0 ++ values.drop 40)) &&
      stream.2 == [lowBytesWord ((List.replicate 82 0 ++ values.drop 40).drop (16 * 102)),
        lowBytesWord ((List.replicate 82 0 ++ values.drop 40).drop (16 * 102 + 8))] &&
      (keyStream (List.replicate 200 0)).1.length == 10),
  -- A digit group's index: its digits in base 4, the first most significant, in the exponent.
  ("a digit group's index", fun _ ↦
    digitHints [1, 2, 3, 0, 1] == [count 108, count 1]),
  -- A list of `n` claims splits into `n / 136` whole frames of eight groups, then the rest's whole
  -- groups of 17 and the claims after them; `exponent_bytes` puts each byte in the exponent.
  ("the list split and the exponent bytes", fun _ ↦
    listSplit 40 == [count 0, count 2, count 6] &&
    listSplit 300 == [count 2, count 1, count 11] &&
    exponentBytes [1, 2, 3] == [count 1, count 2, count 3]),
  -- `b` is held by the raw signature, then by both children, which take duplicate slots after the
  -- declared `a, b, c`; `d`, undeclared, takes one too.
  ("coverage", fun _ ↦
    let r := coveragePlan ["a", "b", "c"] ["b"] [["a", "b"], ["b", "c", "d"]]
    (r.duplicates, r.directSlots, r.childSlots) == (["b", "b", "d"], [1], [[0, 3], [4, 2, 5]]))]

end LeanVMTests.Guest.Hints
