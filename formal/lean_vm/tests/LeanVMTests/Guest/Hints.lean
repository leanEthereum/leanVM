import LeanVM.Guest.Hints
import LeanVMTests.Runs

/-!
# Tests: the honest hint generator on a raw-signature leaf, run

A leaf holding one leanXMSS claim by a signature: the streams it pops and the number of entries
of each, the node's own entries in full, and the signature's entries as `lean_xmss_hints` lays
them out (its leaf index shifted to each path window's first level, then the 32 siblings on its path, the randomizer, its 24 digit groups in one push and 72
chain values, each value as its two cells). The signature is
not a valid one: the generator computes what an honest run pops, whatever it is given. And the
coverage planner on claims held twice: by a raw signature and two children, and by both children.
Compiled (`lake exe test-runs`); `lake exe guest-diff` checks the generator against Rust
aggregations.
-/

namespace LeanVMTests.Guest.Hints

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest
open LeanVM.Guest.Hints LeanVM.Guest.Coverage

def keyFields : LeanXmss.PublicKeyFields := ⟨BitVec.ofNat 144 0x1234, BitVec.ofNat 144 (0x5678 * 2 ^ 128)⟩

def key : LeanXmss.PublicKey := keyFields.toPublicKey

def message : HashSig.Message := HashSig.Message.ofValue (BitVec.ofNat 256 0x9abc)

def signature : LeanXmss.SignatureFields :=
  ⟨⟨0x10002, by decide⟩, BitVec.ofNat 144 7, fun i ↦ BitVec.ofNat 144 i.val,
    fun l ↦ BitVec.ofNat 144 (100 + l.val)⟩

def iv : Digest256 := keccak256 [1, 2, 3]

def leaf : NodeStatement := ⟨⟨[(key, message)], [], zeroDigest⟩, ⟨List.replicate 23 0, 5⟩⟩

def witness : NodeWitness :=
  ⟨[], [((key, message), signature.toSignature)], [], none, ⟨0, [], 0⟩⟩

def streams : Streams := honestStreams [] iv leaf witness

def get (n : String) : List Entry := (streams.lookup n).getD []

test_runs runs := [
  ("the streams in the order of their first push, and their entry counts", fun _ ↦
    streams.map (fun s ↦ (s.1, s.2.length)) ==
      [("meta", 1), ("fiat_shamir_iv", 1), ("signers_split", 1), ("claims", 1), ("claim_tail", 2),
        ("raw_index", 1), ("lx_index", 1), ("lx_path", 32), ("randomizer", 1), ("lx_digits", 1),
        ("chain_starts", 72), ("leaf_defer", 1), ("da_pick", 1)]),
  ("the node's own entries", fun _ ↦
    get "meta" == [[count 1, count 0, count 1, count 0, count 0, count 0, count 0, count 0]] &&
    get "fiat_shamir_iv" == [digestCells iv] &&
    get "signers_split" == [[count 0, count 0, count 1]] &&
    get "claims" == [claimCells keyFields.parameter keyFields.root (BitVec.ofNat 256 0x9abc)] &&
    get "raw_index" == [[count 0]] &&
    get "leaf_defer" == [[5]] &&
    -- No blob matrix and no child: the node publishes its own slot, zeros.
    get "da_pick" == [[count 0]]),
  -- Each claim value's bytes 16 and 17 in the exponent: the parameter's `0x78` and `0x56`, then the
  -- root's zeros.
  ("the claim's tails", fun _ ↦ get "claim_tail" == [[count 0x78, count 0x56], [count 0, count 0]]),
  -- The leaf index `2^16 + 2` shifted right by `0, 7, 14, 21, 28`.
  ("the leaf index", fun _ ↦
    get "lx_index" == [[word 0x10002 0, word 0x200 0, word 4 0, word 0 0, word 0 0]]),
  ("the randomizer and the chain values", fun _ ↦
    get "randomizer" == [valueCells (BitVec.ofNat 144 7)] &&
    get "chain_starts" == (List.range 72).map fun i ↦ valueCells (BitVec.ofNat 144 i)),
  -- The sibling of every node on the path, bottom first: at level `l`, `100 + l` (the guest orders
  -- each pair by the index's bit, which its window's dispatch arm fixes).
  ("the path", fun _ ↦
    (get "lx_path").zipIdx.all fun (e, l) ↦ e == valueCells (BitVec.ofNat 144 (100 + l))),
  -- The digits in one push, 24 groups of 3 (72 digits): an entry of 24 cells.
  ("the digits", fun _ ↦ (get "lx_digits").map List.length == [24]),
  -- A digit group's index: its digits little endian in base 4, in the exponent, groups of 3;
  -- leanSPHINCS's one push each.
  ("a digit group's index", fun _ ↦
    digitHints digitGroup [1, 2, 3, 0, 1] == [[count 57], [count 4]] &&
    digitGroups [1, 2, 3, 0] == [("digits", [count 57]), ("digits", [count 0])]),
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
