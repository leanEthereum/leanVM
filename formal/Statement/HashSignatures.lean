module

public import Statement.SufCma
public import Statement.Fast.Keccak

/-!
# Hash-based signatures: what leanXMSS and leanSPHINCS share, and leanXMSS's values

Both schemes' messages (`Message`, 36 bytes), big-endian bytes (`bigEndian`), FIPS 205's compressed
address (`address`), the uniform bytes of their secret keys (`uniformBytes`), and SHAKE256 over a
permutation `π` in any monad (`HashSig.OverPermutation.shake256`). The rest is leanXMSS's: its
18-byte values (`Digest`, `PublicParameter`), their bytes (`littleEndianBytes`,
`ofLittleEndianBytes`, `digestsPayload`, `digestsOfPayload`), its digits (`digestDigits`), its
tweakable hash's input and truncation (`hasherInput`, `truncateHash`), and over `π` the hash `H`
(`keccakHash`) and its chains, paths and tree (`walkChain`, `foldPath`, `buildTree`). leanSPHINCS
is stated on byte strings (`Statement/LeanSphincs.lean`).
-/

@[expose] public section

namespace HashSig

/-! ## Sizes and types -/

/-- `8 n`: a digest's bits (`144`, `n = 18` bytes), leanXMSS's. -/
def digestBits : Nat := 144
/-- The bits of a Winternitz digit (`2`). -/
def winternitzBits : Nat := 2
/-- `w`: a chain's positions (`4`). -/
def chainLength : Nat := 2 ^ winternitzBits
/-- A digest: a tweakable hash's output, `8 n` bits (a chain value, a Merkle node, a root). -/
abbrev Digest := BitVec digestBits
/-- The hash `H`'s output, `256` bits, before truncation to a digest. -/
abbrev HashOutput := BitVec 256
/-- The public parameter `P`, `144` bits, prefixed to every addressed (tweakable) hash call. -/
abbrev PublicParameter := BitVec 144
abbrev Randomizer := Digest
/-- A Winternitz digit: a position on a hash chain. -/
abbrev WinternitzDigit := Fin chainLength
/-- A step along a chain, from position `t` to `t + 1`: `0` to `chainLength - 2`. -/
abbrev ChainStep := Fin (chainLength - 1)
abbrev HashInput := List UInt8

/-- `Truncate_18`: keep the first 18 bytes of a hash output, the low 144 bits of the
little-endian bit vector. -/
def truncateHash (output : HashOutput) : Digest :=
  output.extractLsb' 0 digestBits

/-- **A message**: its 36 bytes. -/
structure Message where
  bytes : Vector UInt8 36
deriving DecidableEq

def littleEndianBytes (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * index.val) 8)

/-- `x` on `width` bytes, big-endian (FIPS 205's `toByte`). -/
def bigEndian (width x : Nat) : List UInt8 :=
  (List.range width).reverse.map fun i ↦ (x / 256 ^ i).toUInt8

/-- FIPS 205's compressed address `ADRSc`, 22 bytes: the layer (1 byte, counted from the bottom),
the tree (8), the type (1), then the key pair and two words (4 each), big-endian. -/
def address (layer tree type : Nat) (keyPair word2 word3 : Nat := 0) : List UInt8 :=
  bigEndian 1 layer ++ bigEndian 8 tree ++ bigEndian 1 type ++ bigEndian 4 keyPair ++
    bigEndian 4 word2 ++ bigEndian 4 word3

/-- `LE^{-1}`: the bit vector whose `byteCount` little-endian bytes are `bytes`. -/
def ofLittleEndianBytes (byteCount : Nat) (bytes : List UInt8) : BitVec (8 * byteCount) :=
  BitVec.ofNat (8 * byteCount) (bytes.foldr (fun byte acc ↦ byte.toNat + 256 * acc) 0)

/-- `d_0 || ... || d_{n-1}`, 18 bytes each: a signature's chain values or path, or a one-time
key's chain ends, which its leaf hashes. -/
def digestsPayload {n : Nat} (digests : Fin n → Digest) : HashInput :=
  (List.ofFn digests).flatMap (littleEndianBytes 18)

/-- The `n` digests `digestsPayload` lays out: digest `i` is bytes `18 i` to `18 i + 17`. -/
def digestsOfPayload (n : Nat) (bytes : List UInt8) : Fin n → Digest :=
  fun i ↦ ofLittleEndianBytes 18 ((bytes.drop (18 * i.val)).take 18)

/-- The first `n` base-`w` digits of a digest, as FIPS 205's `base_2b` reads them: digit `i` is
bits `6 - 2 (i mod 4)` to `7 - 2 (i mod 4)` of byte `⌊i / 4⌋`; how far a WOTS+C signature opens
chain `i`. -/
def digestDigits {n : Nat} (digest : Digest) (i : Fin n) : WinternitzDigit :=
  (digest.extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) winternitzBits).toFin

def digitSum {n : Nat} (word : Fin n → WinternitzDigit) : Nat :=
  (List.ofFn fun i ↦ (word i).val).sum

/-- `prefix || address || payload`: the input of leanXMSS's tweakable hash
`Truncate_18(H(prefix || address || payload))`, the prefix its 18-byte public parameter `P`. -/
def hasherInput (hashPrefix : PublicParameter) (address payload : HashInput) : HashInput :=
  littleEndianBytes 18 hashPrefix ++ address ++ payload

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
def walkChain {m : Type → Type} [Monad m] {stepFunctionCount : Nat}
    (step : Fin stepFunctionCount → Digest → m Digest) :
    Nat → Nat → Digest → m Digest
  | _, 0, value => pure value
  | start, steps + 1, value => do
      let previous ← walkChain step start steps value
      if h : start + steps < stepFunctionCount then step ⟨start + steps, h⟩ previous else pure 0

/-- `left || right`: a Merkle node's children, concatenated. -/
def nodePayload (left right : Digest) : HashInput :=
  littleEndianBytes 18 left ++ littleEndianBytes 18 right

/-- Fold the leaf at index `leafIndex` and its path, the sibling at level `l` being
`siblingAtLevel l`, up `levels` levels: the node at level `l + 1` is
`node l (leafIndex / 2^(l + 1))` of its children in index order. -/
def foldPath {m : Type → Type} [Monad m] (node : Nat → Nat → HashInput → m Digest)
    (leafIndex : Nat) (siblingAtLevel : Nat → Digest) : Nat → Digest → m Digest
  | 0, value => pure value
  | l + 1, value => do
      let current ← foldPath node leafIndex siblingAtLevel l value
      node l (leafIndex / 2 ^ (l + 1))
        (if leafIndex.testBit l then nodePayload (siblingAtLevel l) current
          else nodePayload current (siblingAtLevel l))

/-- Node `index` at level `level` of the Merkle tree over the leaves `leaf i`: the node at level
`l + 1` is `node l index` of its two children. -/
def buildTree {m : Type → Type} [Monad m] (leaf : Nat → m Digest)
    (node : Nat → Nat → HashInput → m Digest) : Nat → Nat → m Digest
  | 0, index => leaf index
  | l + 1, index => do
      let left ← buildTree leaf node l (2 * index)
      let right ← buildTree leaf node l (2 * index + 1)
      node l index (nodePayload left right)

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The hash `H`**: Keccak-256 over the permutation `π` (`keccak256With`), its digest's 32 bytes
(`digestBytes`) read as a little-endian number. -/
def keccakHash (input : HashInput) : m HashOutput :=
  (fun digest ↦ BitVec.ofNat 256 ((digestBytes digest).foldr (fun b acc ↦ b.toNat + 256 * acc) 0))
    <$> keccak256With π input

/-! ## SHAKE256 -/

open LeanVM.Protocol.KeccakHash (rate absorbBlockWith wordBytes)

/-- SHAKE256's last block: the remaining `0` to `135` bytes, `0x1F` after them, zeros, and `0x80`
XORed into the block's last byte. -/
def shakePadBlock (remainingBytes : List UInt8) : List UInt8 :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ 0x1F)).modify (rate - 1) (· ^^^ 0x80)

/-- Absorb `data` with SHAKE256's padding: `wholeBlockCount` whole blocks, then the padded last
block. -/
def shakeAbsorbWith : (wholeBlockCount : Nat) → KeccakState → List UInt8 → m KeccakState
  | 0, state, data => absorbBlockWith π state (shakePadBlock data)
  | wholeBlockCount + 1, state, data => do
    let state ← absorbBlockWith π state (data.take rate)
    shakeAbsorbWith wholeBlockCount state (data.drop rate)

/-- A state's rate, its first `136` bytes. -/
def rateBytes (state : KeccakState) : List UInt8 :=
  (List.range 17).flatMap fun i ↦ wordBytes (LeanVM.Semantics.Keccak.lane state i)

/-- The rate of `state`, then `more` times `π` and the rate of the new state. -/
def squeezeWith : (more : Nat) → KeccakState → m (List UInt8)
  | 0, state => pure (rateBytes state)
  | more + 1, state => do
    let rest ← squeezeWith more (← π state)
    pure (rateBytes state ++ rest)

/-- **SHAKE256** (FIPS 202) over the permutation `π`: the first `outputBytes` bytes of its
output. -/
def shake256 (input : HashInput) (outputBytes : Nat) : m (List UInt8) := do
  let state ← shakeAbsorbWith π (input.length / rate) (Vector.replicate 25 0) input
  return (← squeezeWith π ((outputBytes - 1) / rate) state).take outputBytes

end OverPermutation

/-- **`n` uniform bytes**: one coin over the `256` values of each byte, in index order. -/
def uniformBytes (n : Nat) : Rpm.Coins (Vector UInt8 n) :=
  Vector.ofFnM fun _ ↦ (UInt8.ofNat ∘ Fin.val) <$> Rpm.coin 255

end HashSig
