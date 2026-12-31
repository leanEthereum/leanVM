/-
  LeanVM.Guest.B1.Sig.XmssHonestWords

  The words of an honest `verify_lean_xmss`: what each name holds when a key, a leaf index, a
  message and a verifying signature are run.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestData
public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.RowHonest
public import LeanVM.Guest.B1.Sig.KeyStream

/-!
# The honest words

`xHonestAt rd p pk e m sig` gives each name of `xmssRef` the word it holds in the run of the key `pk`
at the leaf index `e` on the message `m` and the signature `sig`, the claim at `p`, over the
memory `rd`: the hinted words (the claim's hint, the randomizer, the index's shifts and windows, the
digit groups, the chains' starts, the key's stream, the siblings, the `q` cells) are the entries of
`xmssHints`, the other words are what the commands compute: the chain steps' values on the arm the
digest's byte takes (`cv`), the stream blocks' states (`state`), the path's nodes (`cur`), the
groups' products and encodings, the range checks' witnesses from memory (`rc`, `rcw`) and the range
row's output (`spare`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open HashSig LeanXmss
open LeanVM.Guest.Prover

@[expose] public section

/-- The range check of `g^a` under `g^255`: its complement, then the words memory holds at both. -/
def rangeW (rd : Reader) (a j : ℕ) : E :=
  if j = 0 then gen ^ (255 - a) else if j = 1 then memWord rd a else memWord rd (255 - a)

/-- The encoding's number after group `g` of the digest `D`: its bytes up to byte `g`. -/
def encN (D : List UInt8) (g : ℕ) : ℕ := leNat (D.take (g + 1))

section Words

variable (rd : Reader) (p : E) (pk : PublicKey) (e : LeafIndex) (m : Message) (sig : Signature)

/-- The claim's hint, entry `i`. -/
def xdH (i : ℕ) : E := (claimHint (xdRoot pk) (xdP pk) m.bytes.toList).getD i 0

/-- The randomizer's hint, entry `j`. -/
def xdRnd (j : ℕ) : E := [cellOfBytes ((xdR sig).take 16), lowBytesWord ((xdR sig).drop 16)].getD j 0

/-- **The names' honest words**, at the leaf index `e`. -/
def xHonestAt : XName → E
  | .signer => p
  | .h i => xdH pk m i
  | .rnd j => xdRnd sig j
  | .spare => rangeOut [xdH pk m 0, xdH pk m 1, xdH pk m 2, xdH pk m 3, xdH pk m 4, xdRnd sig 1]
  | .his w => lowWord (e.val / 2 ^ (8 * w))
  | .win w => gen ^ (e.val / 2 ^ (8 * w) % 256)
  | .rcw w j => rangeW rd (e.val / 2 ^ (8 * w) % 256) j
  | .dig => valueWord (xdD pk e m sig)
  | .grp g => gen ^ xdByte pk e m sig g
  | .rc g j => rangeW rd (xdByte pk e m sig g) j
  | .start i => valueWord (xdVal sig i)
  | .cv i v u => if v = xdByte pk e m sig (i / 4) then valueWord (xdWalk pk e m sig i u) else 0
  | .st k => (keyStream (xdEnds pk e m sig)).getD k 0
  | .prod g => gen ^ ∑ j ∈ Finset.range (g + 1), digitSum4 (xdByte pk e m sig j)
  | .encd g => wordN (encN (xdD pk e m sig) g)
  | .state j => streamState (xdKeyInput pk e m sig) (j / 13 + 1) (j % 13)
  | .cur z => valueWord (xdNode pk e m sig z)
  | .sib z => valueWord (xdSib sig z)
  | .q k => (lxQ e.val).getD k 0
  | .tmp _ => 0

end Words

/-- **The names' honest words** of a signature: at the leaf index it carries. -/
def xHonest (rd : Reader) (p : E) (pk : PublicKey) (m : Message) (sig : Signature) : XName → E :=
  xHonestAt rd p pk sig.fields.leafIndex m sig

/-- A value's word holds it. -/
theorem holds_valueWord {v : List UInt8} (hv : v.length = 20) :
    WordHolds 20 (valueWord v) ∧ wordValue (valueWord v) = v := (eq_valueWord_iff hv).mp rfl

end
end LeanVM.Guest.B1.Sig
