module

public import Statement.SufCma
public import Statement.Fast.Keccak

/-!
# Hash-based signatures: what leanXMSS and leanSPHINCS share

The two schemes share 32-byte messages, byte encodings, the Keccak-256 hash over a permutation,
hash-chain traversal, and Merkle path folding. The 16-byte digest and its encodings serve
leanSPHINCS. leanXMSS supplies its 18-byte digest and the padded encoding of its Merkle children
to the same traversals.
-/

@[expose] public section

namespace HashSig

/-! ## Signature types and 16-byte digests -/

/-- `n`: a 16-byte digest's width in bits. -/
def digestBits : Nat := 128
/-- `w`: the bits of a Winternitz digit (`2`). -/
def winternitzBits : Nat := 2
def chainLength : Nat := 2 ^ winternitzBits
/-- A digest: a tweakable hash's output, `n` bits (a chain value, a Merkle node, a root). -/
abbrev Digest := BitVec digestBits
/-- The hash `H`'s output, `256` bits, before truncation to a digest. -/
abbrev HashOutput := BitVec 256
/-- The public parameter `P`, `128` bits, prefixed to every addressed (tweakable) hash call. -/
abbrev PublicParameter := BitVec 128
abbrev Randomizer := Digest
/-- A Winternitz digit: a position on a hash chain. -/
abbrev WinternitzDigit := Fin chainLength
/-- A step along a chain, from position `t` to `t + 1`: `0` to `chainLength - 2`. -/
abbrev ChainStep := Fin (chainLength - 1)
abbrev HashInput := List UInt8

/-- `Truncate_16`: keep the first 16 bytes of a hash output, the low 128 bits of the
little-endian bit vector. -/
def truncateHash (output : HashOutput) : Digest :=
  output.extractLsb' 0 digestBits

/-- **A message**: its 32 bytes. -/
structure Message where
  bytes : Vector UInt8 32
deriving DecidableEq

def littleEndianBytes (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * index.val) 8)

/-- `LE^{-1}`: the bit vector whose `byteCount` little-endian bytes are `bytes`. -/
def ofLittleEndianBytes (byteCount : Nat) (bytes : List UInt8) : BitVec (8 * byteCount) :=
  BitVec.ofNat (8 * byteCount) (bytes.foldr (fun byte acc ↦ byte.toNat + 256 * acc) 0)

/-- `d_0 || ... || d_{n-1}`, 16 bytes each: a one-time key's chain ends, which its leaf hashes. -/
def digestsPayload {n : Nat} (digests : Fin n → Digest) : HashInput :=
  (List.ofFn digests).flatMap (littleEndianBytes 16)

/-- The `n` digests `digestsPayload` lays out: digest `i` is bytes `16 i` to `16 i + 15`. -/
def digestsOfPayload (n : Nat) (bytes : List UInt8) : Fin n → Digest :=
  fun i ↦ ofLittleEndianBytes 16 ((bytes.drop (16 * i.val)).take 16)

/-- The first `n` base-`2^w` digits of a digest, little endian: digit `i` is bits `w i` to
`w i + w - 1`, how far a WOTS+C signature opens chain `i`. -/
def digestDigits {n : Nat} (digest : Digest) (i : Fin n) : WinternitzDigit :=
  (digest.extractLsb' (winternitzBits * i.val) winternitzBits).toFin

def digitSum {n : Nat} (word : Fin n → WinternitzDigit) : Nat :=
  (List.ofFn fun i ↦ (word i).val).sum

/-- `prefix || address || payload`: the input of the 16-byte-prefix tweakable hash
`Truncate_16(H(prefix || address || payload))`. The address and payload are supplied by the calling scheme. -/
def hasherInput (hashPrefix : PublicParameter) (address payload : HashInput) : HashInput :=
  littleEndianBytes 16 hashPrefix ++ address ++ payload

namespace OverPermutation

open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakHash (digestBytes keccak256With)

/-! ## Chains, Merkle paths and trees, and the hash, over a permutation `π` -/

/-- Run the `n` computations in index order and collect their results. Index `i` reads the first
result or the rest's at `i - 1` directly, as `Fin.cases` would, whose compiled form evaluates
every index below `i`. -/
def sequenceFin {m : Type → Type} [Monad m] {α : Type} {n : Nat}
    (computation : Fin n → m α) : m (Fin n → α) :=
  match n with
  | 0 => pure Fin.elim0
  | n + 1 => do
      let head ← computation 0
      let tail ← sequenceFin fun index : Fin n => computation index.succ
      return fun i => if h : i.val = 0 then head else tail ⟨i.val - 1, by omega⟩

/-- `steps` steps of a hash chain from position `start`: the step leaving position
`t < stepFunctionCount` is `step t`, and a walk past position `stepFunctionCount` gives `0`. -/
def walkChain {m : Type → Type} [Monad m] {bits stepFunctionCount : Nat}
    (step : Fin stepFunctionCount → BitVec bits → m (BitVec bits)) :
    Nat → Nat → BitVec bits → m (BitVec bits)
  | _, 0, value => pure value
  | start, steps + 1, value => do
      let previous ← walkChain step start steps value
      if h : start + steps < stepFunctionCount then step ⟨start + steps, h⟩ previous else pure 0

def nodePayload (left right : Digest) : HashInput :=
  littleEndianBytes 16 left ++ littleEndianBytes 16 right

/-- Fold the leaf at index `leafIndex` and its path, the sibling at level `l` being
`siblingAtLevel l`, up `levels` levels: the node at level `l + 1` is
`node l (leafIndex / 2^(l + 1))` of its children in index order. Both schemes' Merkle paths fold
this way. -/
def foldPathWith {α : Type} {m : Type → Type} [Monad m] (pair : α → α → HashInput)
    (node : Nat → Nat → HashInput → m α)
    (leafIndex : Nat) (siblingAtLevel : Nat → α) : Nat → α → m α
  | 0, value => pure value
  | l + 1, value => do
      let current ← foldPathWith pair node leafIndex siblingAtLevel l value
      node l (leafIndex / 2 ^ (l + 1))
        (if leafIndex.testBit l then pair (siblingAtLevel l) current
          else pair current (siblingAtLevel l))

/-- Fold a path whose children are encoded as two 16-byte digests. -/
abbrev foldPath {m : Type → Type} [Monad m] (node : Nat → Nat → HashInput → m Digest) :=
  foldPathWith nodePayload node

/-- Node `index` at level `level` of the Merkle tree over the leaves `leaf i`: the node at level
`l + 1` is `node l index` of its two children. -/
def buildTreeWith {α : Type} {m : Type → Type} [Monad m] (pair : α → α → HashInput)
    (leaf : Nat → m α)
    (node : Nat → Nat → HashInput → m α) : Nat → Nat → m α
  | 0, index => leaf index
  | l + 1, index => do
      let left ← buildTreeWith pair leaf node l (2 * index)
      let right ← buildTreeWith pair leaf node l (2 * index + 1)
      node l index (pair left right)

/-- Build a tree whose children are encoded as two 16-byte digests. -/
abbrev buildTree {m : Type → Type} [Monad m] (leaf : Nat → m Digest)
    (node : Nat → Nat → HashInput → m Digest) :=
  buildTreeWith nodePayload leaf node

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The hash `H`**: Keccak-256 over the permutation `π` (`keccak256With`), its digest's 32 bytes
(`digestBytes`) read as a little-endian number. -/
def keccakHash (input : HashInput) : m HashOutput :=
  (fun digest ↦ BitVec.ofNat 256 ((digestBytes digest).foldr (fun b acc ↦ b.toNat + 256 * acc) 0))
    <$> keccak256With π input

end OverPermutation

/-- **`n` uniform bytes**: one coin over the `256` values of each byte, in index order. -/
def uniformBytes (n : Nat) : Rpm.Coins (Vector UInt8 n) :=
  Vector.ofFnM fun _ ↦ (UInt8.ofNat ∘ Fin.val) <$> Rpm.coin 255

end HashSig
