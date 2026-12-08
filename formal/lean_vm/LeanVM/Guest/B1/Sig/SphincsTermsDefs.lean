/-
  LeanVM.Guest.B1.Sig.SphincsTermsDefs

  The digest's numbers, and the terms of `verify_sig_lean_sphincs`'s values as sums of bits:
  the digest's bit names and constant bits at their places.
-/

module

public import LeanVM.Guest.B1.Sig.SpBytes
public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.Ref.Aff

/-!
# The digest's numbers and bit sums

`SpBits ρ N`: the bit names hold the bits of `N` (`bit a b` bit `128 a + b`: the first call's two
cells, then the second call's first 56 bits). The statement reads the digest `spDigestOf N`, its
first 39 bytes: the index `spIdx N`, layer `l`'s tree and leaf (`spTree`, `spLeafL`), FORS tree
`c`'s leaf (`spLeafF`).

A bit sum is a list of bits (`BitE`: zero, one, or bit `p` of `N`), the first the low; its term
`bitsTmE` (the bit names at their places, `cT` of the constant ones) and its number `bsE`, which
`eval_bitsTmE` equates under `SpBits`. Its segments: `segBits a m` (`N`'s `m` bits from bit `a`),
`segConst K m` (`K`'s low `m` bits), `segZero m`. `fbits c` are FORS tree `c`'s leaf's bit
positions, `leafBitsL l` and `treeBitsL l` layer `l`'s leaf's and tree's, the low first.
`placeN i`, `placeSum f n` are the place constants `mdByte`, `mdCell` carry, on patterns.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Ref LeanVM.Guest.Value
open LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The digest's numbers -/

/-- **The bit names hold the bits of `N`**: `bit a b` bit `128 a + b`, for the first call's two
cells and the second call's first 56 bits. -/
def SpBits (ρ : SphName → E) (N : ℕ) : Prop :=
  ∀ a b, (a < 2 ∧ b < 128 ∨ a = 2 ∧ b < 56) → ρ (.bit a b) = eOfNat (N / 2 ^ (128 * a + b) % 2)

/-- The digest whose number is `N`, its first 39 bytes. -/
def spDigestOf (N : ℕ) : Sphincs.MessageDigest := BitVec.ofNat (8 * Sphincs.digestByteCount) N

/-- The index the digest picks. -/
def spIdx (N : ℕ) : Sphincs.Index := Sphincs.digestIndex (spDigestOf N)

/-- Layer `l`'s tree. -/
def spTree (N : ℕ) (l : Sphincs.Layer) : ℕ := (Sphincs.treeOfIndex l (spIdx N)).val

/-- Layer `l`'s leaf. -/
def spLeafL (N : ℕ) (l : Sphincs.Layer) : ℕ := (Sphincs.leafOfIndex l (spIdx N)).val

/-- FORS tree `c`'s leaf. -/
def spLeafF (N : ℕ) (c : Sphincs.ForsTreeIndex) : ℕ :=
  (Sphincs.digestForsLeaves (spDigestOf N) c).val

/-! ## Bit sums -/

/-- A bit of a sum: zero, one, or bit `p` of the digest's number. -/
inductive BitE where
  | zero
  | one
  | pos (p : ℕ)

/-- A bit's value in `N`. -/
def BitE.val (N : ℕ) : BitE → ℕ
  | .zero => 0
  | .one => 1
  | .pos p => N / 2 ^ p % 2

/-- A sum's number in `N`, the first bit the low. -/
def bsE (N : ℕ) : List BitE → ℕ
  | [] => 0
  | x :: xs => x.val N + 2 * bsE N xs

/-- The name of bit `p` of `N`. -/
def bitN (p : ℕ) : SphName := .bit (p / 128) (p % 128)

/-- A sum's term, from the place `2^e`. -/
def bitsTmE : List BitE → ℕ → T
  | [], _ => cT 0
  | .zero :: xs, e => bitsTmE xs (e + 1)
  | .one :: xs, e => .add (cT (2 ^ e)) (bitsTmE xs (e + 1))
  | .pos p :: xs, e => .add (.mul (vT (bitN p)) (cT (2 ^ e))) (bitsTmE xs (e + 1))

/-- `N`'s `m` bits from bit `a`. -/
def segBits (a m : ℕ) : List BitE := (List.range' a m).map .pos

/-- `K`'s low `m` bits. -/
def segConst (K m : ℕ) : List BitE := (List.range m).map fun k => if K.testBit k then .one else .zero

/-- `m` zero bits. -/
def segZero (m : ℕ) : List BitE := List.replicate m .zero

/-- A list of bits padded with zeros to eight. -/
def pad8 (l : List BitE) : List BitE := l ++ segZero (8 - l.length)

/-! ## The values' bits -/

/-- Bit `p` of the digest read most significant first (`messageDigestBit`): bit `7 - p % 8` of
byte `p / 8`. -/
def qpos (p : ℕ) : ℕ := 8 * (p / 8) + 7 - p % 8

/-- FORS tree `c`'s leaf's bit positions, the low first. -/
def fbits (c : ℕ) : List ℕ := (List.range 10).reverse.map fun j => qpos (10 * c + j)

/-- Layer `l`'s leaf's bit positions, the low first: the bottom leaf byte `38`, the middle leaf
byte `37`, the top leaf byte `36` and byte `35`'s low two bits. -/
def leafBitsL : ℕ → List ℕ
  | 0 => List.range' 304 8
  | 1 => List.range' 296 8
  | _ => List.range' 288 8 ++ List.range' 280 2

/-- Layer `l`'s tree's bit positions, the low first: the bottom tree bytes `37`, `36` and byte
`35`'s low two bits, the middle tree the top leaf's, the top tree none. -/
def treeBitsL : ℕ → List ℕ
  | 0 => List.range' 296 8 ++ List.range' 288 8 ++ List.range' 280 2
  | 1 => List.range' 288 8 ++ List.range' 280 2
  | _ => []

/-- FORS tree `c`'s node index at height `z` (`forsTreeIndex`), its bits: the leaf's from `z`,
then `c`'s. -/
def fidxBits (c z : ℕ) : List BitE := ((fbits c).drop z).map .pos ++ segConst c 5

/-- A cell of an address word (`spAdrsMidBytes`): the tree's two low bytes big endian, the type,
the key pair's two low bytes big endian, the chain or height. -/
def c2Seg (tree : List BitE) (type : ℕ) (leaf : List BitE) (h : ℕ) : List BitE :=
  pad8 ((tree.drop 8).take 8) ++ pad8 (tree.take 8) ++ segZero 24 ++ segConst type 8 ++
    segZero 16 ++ pad8 ((leaf.drop 8).take 8) ++ pad8 (leaf.take 8) ++ segZero 24 ++ segConst h 8

/-- The payload's first two bytes (`spAdrsHiBytes`): a value's two low bytes, big endian. -/
def hiSeg (v : List BitE) : List BitE := pad8 ((v.drop 8).take 8) ++ pad8 (v.take 8)

/-! ## The digest's places -/

/-- Byte `i`'s place constant (`mdByte`'s second), on patterns. -/
def placeN (i : ℕ) : ℕ :=
  if 8 * i / 10 = (8 * i + 7) / 10 then
    if 8 * i ≠ 10 * (8 * i / 10) then 0 else emulN (8 * i / 10 * 256) (2 ^ (8 * (i % 16)))
  else emulN ((8 * i / 10 + 1) * 2 ^ (8 * i + 8 - 10 * (8 * i / 10 + 1))) (2 ^ (8 * (i % 16)))

/-- `mdCell first n`'s place constant, on patterns. -/
def placeSum (first : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => placeSum first n ^^^ placeN (first + n)

/-- The tree index's bytes and the bottom leaf, with the unused byte's place: the second call's
first cell past the FORS leaves' bytes. -/
def highRestT : T := .add (.add treeT (.mul (lval 0) (cT (2 ^ 48)))) (.mul (vT .unByte) (cT (2 ^ 56)))

end
end LeanVM.Guest.B1.Sig
