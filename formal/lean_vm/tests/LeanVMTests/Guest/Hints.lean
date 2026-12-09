import LeanVM.Guest.Hints
import LeanVMTests.Runs

/-!
# Tests: the honest hint generator on a raw-signature leaf, run

A leaf holding one leanXMSS claim by a signature: the streams it pops and the number of entries
of each, the node's own entries in full, and the signature's entries as `lean_xmss_hints` lays
them out (the cells its claim is the hash of, its leaf index shifted by each multiple of 8 and
those windows, the one-time public key's input, the randomizer, its 18 digit groups in one push,
then its 72 chain values and the 32 siblings on its path, a push each). The signature is not a
valid one: the generator computes what an honest run pops, whatever it is given. And the coverage
planner on claims held twice: by a raw signature and two children, and by both children.
Compiled (`lake exe test-runs`); `lake exe guest-diff` checks the generator against Rust
aggregations.
-/

namespace LeanVMTests.Guest.Hints

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest
open LeanVM.Guest.Hints LeanVM.Guest.Coverage

def keyFields : LeanXmss.PublicKeyFields := ⟨BitVec.ofNat 144 0x1234, BitVec.ofNat 144 0x5678⟩

def key : LeanXmss.PublicKey := keyFields.toPublicKey

def message : HashSig.Message := ⟨Vector.ofFn fun i ↦ i.val.toUInt8⟩

def signature : LeanXmss.SignatureFields :=
  ⟨⟨0x10002, by decide⟩, BitVec.ofNat 144 7, fun i ↦ BitVec.ofNat 144 i.val,
    fun l ↦ BitVec.ofNat 144 (100 + l.val)⟩

def iv : Digest256 := keccak256 [1, 2, 3]

def leaf : NodeStatement :=
  ⟨⟨[LeanXmssClaim.toClaim (key, message)], [], zeroDigest⟩, ⟨List.replicate 23 0, 5⟩⟩

def witness : NodeWitness :=
  ⟨[], [((key, message), signature.toSignature)], [], none, ⟨0, [], 0⟩, [], []⟩

def streams : Streams := honestStreams [] iv leaf witness

def get (n : String) : List Entry := (streams.lookup n).getD []

test_runs runs := [
  ("the streams in the order of their first push, and their entry counts", fun _ ↦
    streams.map (fun s ↦ (s.1, s.2.length)) ==
      [("meta", 1), ("fiat_shamir_iv", 1), ("signers_split", 1), ("claims", 1), ("raw_index", 1),
        ("lx_claim", 1), ("lx_index", 1), ("lx_windows", 1), ("lx_stream", 1), ("lx_rand", 1),
        ("lx_digits", 1), ("wots_chain", 72), ("lx_sib", 32), ("leaf_defer", 1), ("da_pick", 1)]),
  ("the node's own entries", fun _ ↦
    get "meta" == [[count 1, count 0, count 1, count 0, count 0, count 0, count 0, count 0]] &&
    get "fiat_shamir_iv" == [digestCells iv] &&
    get "signers_split" == [[count 0, count 0, count 1]] &&
    get "claims" == [digestCells (LeanXmssClaim.toClaim (key, message))] &&
    get "raw_index" == [[count 0]] &&
    get "leaf_defer" == [[5]] &&
    -- No blob matrix and no child: the node publishes its own slot, zeros.
    get "da_pick" == [[count 0]]),
  -- The leaf index `2^16 + 2` shifted right by `0, 8, 16, 24`, and those shifts' low bytes in the
  -- exponent.
  ("the claim, the leaf index and its windows", fun _ ↦
    get "lx_claim" == [LeanXmssClaim.cells (key, message)] &&
    get "lx_index" == [[lowWord 0x10002, lowWord 0x100, lowWord 1, lowWord 0]] &&
    get "lx_windows" == [[count 2, count 0, count 1, count 0]]),
  ("the randomizer and the chain values", fun _ ↦
    get "lx_rand" == [valueCells (BitVec.ofNat 144 7)] &&
    get "wots_chain" == (List.range 72).map fun i ↦ valueCells (BitVec.ofNat 144 i)),
  -- The sibling of every node on the path, from the leaf up, `100 + l` at level `l`.
  ("the path", fun _ ↦
    get "lx_sib" == (List.range 32).map fun l ↦ valueCells (BitVec.ofNat 144 (100 + l))),
  -- The digits in one push, 18 groups of 4 (72 digits): an entry of 18 cells; the one-time public
  -- key's input, grid cells `3` to `85`.
  ("the digits and the stream", fun _ ↦
    (get "lx_digits").map List.length == [18] && (get "lx_stream").map List.length == [83]),
  -- A digit group's index: its digits in base 4, the first most significant, in the exponent.
  ("a digit group's index", fun _ ↦
    digitHints digitGroup [1, 2, 3, 0, 1] == [[count 108], [count 1]]),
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
