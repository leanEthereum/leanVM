/-
  LeanVM.Guest.B1.Sig.XmssHonestWords

  The words of an honest `verify_lean_xmss`: what each name holds when a key, a leaf index, a
  message and a verifying signature are run.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestData
public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.KeyStream
public import LeanVM.Guest.Value.KeccakSponge
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The honest words

`xHonestAt rd p pk e m sig` gives each name of `xmssRef` the word it holds in the run of the key `pk`
at the leaf index `e` on the message `m` and the signature `sig`, the claim at `p`, over the
memory `rd`: the hinted words (the claim's hint, the randomizer, the stream's edge and cells, the
index's shifts and windows, the digit groups, the chains' starts, the siblings, the `q` cells) are
the entries of `xmssHints`, the other words are what the commands compute: the chain steps' values
on the arm the digest's byte takes (`cv`), the chains' ends (`vals`), the stream blocks' states
(`state`), the path's nodes (`cur`), the groups' products and encodings, the range checks'
witnesses from memory (`rc`, `rcw`) and the range rows' outputs (`spare`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Prover
  LeanVM.Guest.Ref LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Verifier
open HashSig LeanXmss

@[expose] public section

/-! ## Memory words -/

/-- The word memory holds at `g^i`, `0` where it holds none. -/
def memWord (rd : Reader) (i : ℕ) : E := (rd (addressOfIndex i)).getD 0

/-- The range check of `g^a` under `g^255`: its complement, then the words memory holds at both. -/
def rangeW (rd : Reader) (a j : ℕ) : E :=
  if j = 0 then gen ^ (255 - a) else if j = 1 then memWord rd a else memWord rd (255 - a)

/-! ## Numbers -/

/-- The digest's bytes of the encoding's cell up to byte `g`. -/
def encBytes (D : List UInt8) (g : ℕ) : List UInt8 := (D.take (g + 1)).drop (16 * (g / 16))

/-- The encoding's number after group `g` of the digest `D`: the bytes of `D` from the start of
the group's cell, at their places. -/
def encN (D : List UInt8) (g : ℕ) : ℕ := leNat (encBytes D g)

/-- The state cells an honest run of a key's blocks writes, from the key's cells `P`: state cell
`k` is cell `k mod 13` of the state after `k / 13 + 1` blocks, in the next block's layout. -/
def keyStatesOf (P : List E) (k : ℕ) : E :=
  cellsOfState (absorbChunks (k / 13 + 1) zeroState (cellsBytes P)) (inLayout (k / 13 + 1))
    ⟨k % 13, Nat.mod_lt _ (by decide)⟩

/-! ## The words -/

section Words

variable (rd : Reader) (p : E) (pk : PublicKey) (e : LeafIndex) (m : Message) (sig : Signature)

/-- The claim's hint, entry `i`. -/
def xdH (i : ℕ) : E := (claimHint (xdRoot pk) (xdP pk) m.bytes.toList).getD i 0

/-- The range rows' reads: the message cell `2` and the two slots' four cells (`xRanges`). -/
def xdRangeIn (r : ℕ) : E × E × E × E × E :=
  if r = 0 then (y * (keyStream (xdEnds pk e m sig)).2.getD 1 0, xdH pk m 0, xdH pk m 1, xdH pk m 1, xdH pk m 2)
  else if r = 1 then (0, xdH pk m 2, xdH pk m 3, xdH pk m 3, xdH pk m 4)
  else if r = 2 then (0, xdH pk m 4, xdH pk m 5, 0, xdH pk m 0)
  else (0, (bytesCells (xdR sig)).getD 0 0, (bytesCells (xdR sig)).getD 1 0,
    (bytesCells (xdR sig)).getD 0 0, (bytesCells (xdR sig)).getD 1 0)

/-- The value a range row's output holds: one permutation of its block (message cell `2` `c2`, the
slots `a0 a1` and `b0 b1`). -/
def xdSpare (c2 a0 a1 b0 b1 : E) : List UInt8 :=
  outputValue (keccakF1600 (xorRate zeroState (thBlock 0 0 c2 0 a0 a1 b0 b1 [0, 0, 0])))

/-- A range row's output value. -/
def xdSpareOf (r : ℕ) : List UInt8 :=
  xdSpare (xdRangeIn pk e m sig r).1 (xdRangeIn pk e m sig r).2.1 (xdRangeIn pk e m sig r).2.2.1
    (xdRangeIn pk e m sig r).2.2.2.1 (xdRangeIn pk e m sig r).2.2.2.2

/-- Every name but the stream blocks' states. -/
def xdBase : XName → E
  | .signer => p
  | .h i => xdH pk m i
  | .rnd j => (bytesCells (xdR sig)).getD j 0
  | .edge j => (keyStream (xdEnds pk e m sig)).2.getD j 0
  | .spare j => (bytesCells (xdSpareOf pk e m sig (j / 2))).getD (j % 2) 0
  | .his w => lowWord (e.val / 2 ^ (8 * w))
  | .win w => gen ^ (e.val / 2 ^ (8 * w) % 256)
  | .rcw w j => rangeW rd (e.val / 2 ^ (8 * w) % 256) j
  | .dig j => if j = 0 then wordN (encN (xdD pk e m sig) 15) else if j = 1 then wordN (encN (xdD pk e m sig) 19) else 0
  | .grp g => gen ^ xdByte pk e m sig g
  | .rc g j => rangeW rd (xdByte pk e m sig g) j
  | .start k => (bytesCells (xdVal sig (k / 2))).getD (k % 2) 0
  | .cv i v u =>
    if v = xdByte pk e m sig (i / 4) then (bytesCells (xdWalk pk e m sig i (u / 2))).getD (u % 2) 0 else 0
  | .vals k => (bytesCells (xdEnd pk e m sig (k / 2))).getD (k % 2) 0
  | .st k => (keyStream (xdEnds pk e m sig)).1.getD (k - 1) 0
  | .prod g => gen ^ ∑ j ∈ Finset.range (g + 1), digitSum4 (xdByte pk e m sig j)
  | .encd g => wordN (encN (xdD pk e m sig) g)
  | .state _ => 0
  | .cur k => (bytesCells (xdNode pk e m sig (k / 2))).getD (k % 2) 0
  | .sib k => (bytesCells (xdSib sig (k / 2))).getD (k % 2) 0
  | .q k => (lxQ e.val).getD k 0
  | .tmp _ => 0

/-- **The names' honest words**, at the leaf index `e`. -/
def xHonestAt : XName → E
  | .state j => keyStatesOf (streamCells (xdBase rd p pk e m sig) xC0 xTpk xKp xVals xGrid
      (guest_const% LX_LAST) (guest_const% WOTS_BLOCKS)) j
  | x => xdBase rd p pk e m sig x

end Words

/-- **The names' honest words** of a signature: at the leaf index it carries. -/
def xHonest (rd : Reader) (p : E) (pk : PublicKey) (m : Message) (sig : Signature) : XName → E :=
  xHonestAt rd p pk sig.fields.leafIndex m sig

end
end LeanVM.Guest.B1.Sig
