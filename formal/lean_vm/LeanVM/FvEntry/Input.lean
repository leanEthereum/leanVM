/-
  LeanVM.FvEntry.Input

  The input of the x86 binary's entry point `leanvm_fv_prove`, decoded (`decode`,
  `crates/fv_entry/src/lib.rs`).
-/

module

public import Statement.LeanVmGuest
public import LeanVM.Protocol.Verifier

/-!
# The binary's input

`decodeInput vars input` is `decode` (`crates/fv_entry/src/lib.rs`): the input bytes to the inverse
rate's log, the children, the leanXMSS and the leanSPHINCS signers, or `none` exactly where the
Rust's `decode` returns `None`. Every length and count is a little-endian `u32`:

* `log_inv_rate`, one byte;
* the children: a count, then each child's claims (a length, then `AggregateClaims::to_bytes`,
  decoded by `AggregateClaims.fromBytes`) and its proof: the deferred point and the stream, each a
  count and its elements as two little-endian `u64` words, then the phases, a count and each
  phase's paths, a count and each path's leaf index (a `u64`), leaf (a count and its `u64` words) and
  siblings (a count and their 32 bytes); a point not of `vars` coordinates fails
  (`AggregateProof::__from_parts`);
* the leanXMSS signers: a count, then each public key (32 bytes), message (32 bytes) and signature
  (2404 bytes);
* the leanSPHINCS signers, the same way (signatures of 7740 bytes);
* nothing after them.

The keys and signatures decode from any bytes (`from_bytes` of the schemes' crates take arrays).
-/

@[expose] public section

namespace LeanVM.FvEntry

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Node

/-! ## Reading bytes (`Reader`) -/

/-- A reader over the bytes left: the value and the bytes after it, or `none`. -/
abbrev Read (α : Type) : Type := StateT (List UInt8) Option α

/-- `take(n)`: the next `n` bytes, `none` if fewer are left. -/
def take (n : ℕ) : Read (List UInt8) := fun bytes ↦
  let head := bytes.take n
  if head.length = n then some (head, bytes.drop n) else none

/-- The number of little-endian bytes. -/
def leNat (bytes : List UInt8) : ℕ := bytes.foldr (fun b acc ↦ b.toNat + 256 * acc) 0

/-- The bit vector of little-endian bytes. -/
def leBits (n : ℕ) (bytes : List UInt8) : BitVec n := BitVec.ofNat n (leNat bytes)

/-- `len()`: a little-endian `u32`. -/
def readU32 : Read ℕ := return leNat (← take 4)

/-- A little-endian `u64` (`word()`, and the claims' counts). -/
def readU64 : Read ℕ := return leNat (← take 8)

/-- `bytes()`: a length, then that many bytes. -/
def readBytes : Read (List UInt8) := do take (← readU32)

/-- `count` values in order, `acc` the ones read so far, reversed; `none` at the first that fails.
Every value takes input bytes, so a forged count fails when they run out. -/
def readMany {α : Type} (read : Read α) : ℕ → List α → Read (List α)
  | 0, acc => pure acc.reverse
  | count + 1, acc => do readMany read count ((← read) :: acc)

/-- A count, then that many values (`items()`, and the loops over a count). -/
def readCounted {α : Type} (read : Read α) : Read (List α) := do readMany read (← readU32) []

/-- The whole input read, nothing left (`decode`'s last check). -/
def readAll {α : Type} (read : Read α) (bytes : List UInt8) : Option α :=
  match read.run bytes with
  | some (a, []) => some a
  | _ => none

/-! ## The claims (`AggregateClaims`, `crates/claims/src/lib.rs`) -/

/-- What an aggregate attests (`AggregateClaims`): its leanXMSS and leanSPHINCS claims, in their
order (the decoder keeps it, sorted or not), and the DA root, if any. -/
structure AggregateClaims where
  /-- The leanXMSS claims. -/
  leanXmss : List LeanXmssClaim
  /-- The leanSPHINCS claims. -/
  leanSphincs : List LeanSphincsClaim
  /-- The DA root, `None` for no blobs. -/
  daCommitment : Option Digest

/-- A leanXMSS key of 32 bytes: the root, then the parameter (`LeanXmssPublicKey::from_bytes`). -/
def xmssPublicKeyOf (bytes : List UInt8) : HashSig.PublicKey :=
  ⟨leBits 128 (bytes.take 16), leBits 128 (bytes.drop 16)⟩

/-- A leanSPHINCS key of 32 bytes: `PK.seed`, then `PK.root` (`LeanSphincsPublicKey::from_bytes`). -/
def sphincsPublicKeyOf (bytes : List UInt8) : Sphincs.PublicKey :=
  ⟨leBits 128 (bytes.take 16), leBits 128 (bytes.drop 16)⟩

/-- A message of 32 bytes, little-endian. -/
def messageOf (bytes : List UInt8) : HashSig.Message := leBits 256 bytes

/-- `decode_claims`: a `u64` count and that many 32-byte key, 32-byte message pairs. -/
def readClaims {PublicKey : Type} (keyOf : List UInt8 → PublicKey) :
    Read (List (PublicKey × HashSig.Message)) := do
  readMany (do return (keyOf (← take 32), messageOf (← take 32))) (← readU64) []

/-- **`AggregateClaims::from_bytes`**: the leanXMSS claims, the leanSPHINCS claims, then `0`, or `1`
and the 32-byte DA root; `none` unless the bytes are exactly one encoding. -/
def AggregateClaims.fromBytes (bytes : List UInt8) : Option AggregateClaims := do
  let (leanXmss, rest) ← (readClaims xmssPublicKeyOf).run bytes
  let (leanSphincs, rest) ← (readClaims sphincsPublicKeyOf).run rest
  let daCommitment ← match rest with
    | [0] => some none
    | 1 :: root => if root.length = 32 then some (some (digestOfBytes root)) else none
    | _ => none
  return ⟨leanXmss, leanSphincs, daCommitment⟩

/-! ## A child's proof (`AggregateProof`, `crates/aggregation/src/proof.rs`) -/

/-- A proof of some claims (`AggregateProof`): the point of its deferred bytecode claim and the VM
proof. -/
structure AggregateProof where
  /-- The deferred claim's point. -/
  bytecodePoint : List E
  /-- The VM proof. -/
  proof : Proof

/-- An element as its two little-endian words, the low one first (`scalar`). -/
def readScalar : Read E := return eOfBytes (← take 16)

/-- A Merkle path (`MerklePath`): its `u64` leaf index, its leaf's words and its siblings. -/
def readPath : Read Opening := do
  let leafIndex ← readU64
  let leaf ← readCounted (return kOfBytes (← take 8))
  let siblings ← readCounted (return digestOfBytes (← take 32))
  return ⟨leafIndex, leaf, siblings⟩

/-- **A child's proof** (`Reader::proof`): the point, the stream, the phases of paths; `none` if
the point is not `vars` long (`AggregateProof::__from_parts`, `bytecode_vars`). -/
def readProof (vars : ℕ) : Read AggregateProof := do
  let point ← readCounted readScalar
  let stream ← readCounted readScalar
  let openings ← readCounted (readCounted readPath)
  if point.length = vars then return ⟨point, ⟨stream, openings⟩⟩ else failure

/-! ## The signatures (`from_bytes`, `crates/lean_xmss/src/scheme.rs`, `crates/lean_sphincs/src/scheme.rs`) -/

/-- The 16 bytes at offset `o`, little-endian. -/
def digestAt (bytes : List UInt8) (o : ℕ) : HashSig.Digest := leBits 128 ((bytes.drop o).take 16)

/-- A leanXMSS signature of 2404 bytes (`LeanXmssSignature::from_bytes`): the leaf index, a
little-endian `u32`, then the bottom and top layers, each a randomizer, 58 chain values and 16
siblings. -/
def xmssSignatureOf (bytes : List UInt8) : LeanXmss.Signature :=
  let layerStart (layer : LeanXmss.Layer) : ℕ := 4 + 1200 * layer.val
  ⟨(leBits 32 (bytes.take 4)).toFin,
    fun layer ↦ ⟨digestAt bytes (layerStart layer),
      fun chain ↦ digestAt bytes (layerStart layer + 16 + 16 * chain.val),
      fun level ↦ digestAt bytes (layerStart layer + 16 + 928 + 16 * level.val)⟩⟩

/-- A leanSPHINCS signature of 7740 bytes (`LeanSphincsSignature::from_bytes`): the randomizer,
24 FORS openings of a secret and 10 path nodes, then the bottom, middle and top layers, each a
4-byte big-endian counter, 64 chain values and its tree's siblings (8, 8, then 10). -/
def sphincsSignatureOf (bytes : List UInt8) : Sphincs.Signature :=
  let layerStart (layer : Sphincs.Layer) : ℕ := 16 + 24 * 176 + 1156 * layer.val
  ⟨digestAt bytes 0,
    fun tree ↦ ⟨digestAt bytes (16 + 176 * tree.val),
      fun level ↦ digestAt bytes (16 + 176 * tree.val + 16 + 16 * level.val)⟩,
    fun layer ↦ ⟨leBits 32 ((bytes.drop (layerStart layer)).take 4).reverse,
      fun chain ↦ digestAt bytes (layerStart layer + 4 + 16 * chain.val),
      fun level ↦ digestAt bytes (layerStart layer + 4 + 1024 + 16 * level.val)⟩⟩

/-- A leanXMSS signer (`XmssSigner`): public key, message, signature. -/
abbrev XmssSigner : Type := HashSig.PublicKey × HashSig.Message × LeanXmss.Signature

/-- A leanSPHINCS signer (`SphincsSigner`): public key, message, signature. -/
abbrev SphincsSigner : Type := Sphincs.PublicKey × HashSig.Message × Sphincs.Signature

/-! ## The input (`decode`) -/

/-- What `decode` returns (`Input`): the inverse rate's log, the children, the signers. -/
structure Input where
  /-- `log_inv_rate`. -/
  logInvRate : ℕ
  /-- Each child's claims and proof. -/
  children : List (AggregateClaims × AggregateProof)
  /-- The leanXMSS signers, in the input's order. -/
  xmss : List XmssSigner
  /-- The leanSPHINCS signers, in the input's order. -/
  sphincs : List SphincsSigner

/-- **`decode`** (`crates/fv_entry/src/lib.rs`): the input, every child's point `vars` long (the
guest's `bytecode_vars`); `none` exactly where the Rust returns `None`. -/
def decodeInput (vars : ℕ) (input : List UInt8) : Option Input :=
  readAll (do
    let logInvRate := leNat (← take 1)
    let children ← readCounted do
      let some claims := AggregateClaims.fromBytes (← readBytes) | failure
      return (claims, ← readProof vars)
    let xmss ← readCounted do
      return (xmssPublicKeyOf (← take 32), messageOf (← take 32), xmssSignatureOf (← take 2404))
    let sphincs ← readCounted do
      return (sphincsPublicKeyOf (← take 32), messageOf (← take 32), sphincsSignatureOf (← take 7740))
    return ⟨logInvRate, children, xmss, sphincs⟩) input

end LeanVM.FvEntry

end
