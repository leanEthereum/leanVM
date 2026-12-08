module

public import NativeRustc.Keccak.Hasher

/-!
# leanXMSS verification as the Rust code computes it

`crates/lean_xmss` transcribed over byte strings, one definition per Rust function, for the
machine code of `rustc/xmss.rs` to refine: the address of a hash call (`Tweak`, `address`,
`hash.rs`), the tweakable hash `th` (`hashBytes`, Keccak-256, of `P | A | payload`, truncated: the
`Hasher` of `NativeRustc.Keccak.Hasher` new, updated and finalized), a chain (`chain`), the message
digest (`messageDigest`), the codeword (`codeword`, `is_codeword` with its `count_ones`), the
one-time leaf (`wotsLeaf`, its chain ends `chainEnds`, `wots.rs`), a Merkle node (`node`,
`tree.rs`), the fold up the path with `keccak256`'s `path_fold` (`root`,
`NativeRustc.Keccak.pathFold`) and `verify` (`scheme.rs`); the parsing of the key and the signature
(`PublicKey.fromBytes`, `Signature.fromBytes`) and `xmss_verify` on the three byte buffers
(`xmssVerifyBytes`). `NativeRustc.Xmss.Verify` proves `xmssVerifyBytes` equal to
`verifyFieldsWithKeccak` of the decoded inputs (`verify_decode_bytes`), which is
`LeanXmss.verifyWithKeccak` of the bytes (`Native.XmssVerifier.verifyWithKeccak_mk`).

A digest, a randomizer, the public parameter and a chain value are 16 bytes, a message 32, the
codeword 64 digits of a byte each; the integers are Rust's (`u8`, `u32`), a `usize` a `Nat`.
-/

@[expose] public section

namespace NativeRustc.Xmss

open LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

/-! ## The tweakable hash (`hash.rs`) -/

/-- `Tweak`: the hash call's type `t < 32`, a chain step `step < 8`, `hi < 2^24` and `lo`. -/
structure Tweak where
  /-- The hash type. -/
  t : UInt8
  /-- The chain step. -/
  step : UInt8
  /-- The high field. -/
  hi : UInt32
  /-- The low field. -/
  lo : UInt32

/-- `tweak(t, hi, lo)`, at step `0`. -/
def tweak (t : UInt8) (hi lo : UInt32) : Tweak := ⟨t, 0, hi, lo⟩

/-- `Tweak::step`: the same address at chain step `step`. -/
def Tweak.withStep (tw : Tweak) (step : Nat) : Tweak := { tw with step := step.toUInt8 }

/-- `address`: `lo` (4 bytes), `hi`'s low 3 bytes, `t | step << 5`, 8 zero bytes. -/
def address (tw : Tweak) : List UInt8 :=
  u32Bytes tw.lo ++ (u32Bytes tw.hi).take 3 ++ [tw.t ||| tw.step <<< 5] ++ List.replicate 8 0

/-- `th`: `Truncate_16` of the hash of `P | A | payload` (`hasher(pp, tw).update(payload)
.finalize()`). -/
def th (pp : List UInt8) (tw : Tweak) (payload : List UInt8) : List UInt8 :=
  (hashBytes (pp ++ address tw ++ payload)).take 16

/-- `(i as u128).to_le_bytes()` of a `usize`. -/
def u128Bytes (i : Nat) : List UInt8 := wordBytes i.toUInt64 ++ List.replicate 8 0

/-! ## WOTS+C (`wots.rs`) -/

/-- `chain`: `steps` steps of chain `i` of key `e` from position `start`; the step leaving position
`from` hashes `current | (i as u128)` at the chain address at step `from`. -/
def chain (pp : List UInt8) (e : UInt32) (i start steps : Nat) (value : List UInt8) : List UInt8 :=
  (List.range' start steps).foldl
    (fun current pos ↦ th pp ((tweak 1 0 e).withStep pos) (current ++ u128Bytes i)) value

/-- `wots_leaf_hash`: the leaf, `Th` over the chain ends. -/
def wotsLeafHash (pp : List UInt8) (e : UInt32) (ends : List (List UInt8)) : List UInt8 :=
  th pp (tweak 2 0 e) ends.flatten

/-- `message_digest`: `Th(P, A_msg, M | R)`, the hasher updated with the message, then the
randomizer. -/
def messageDigest (pp : List UInt8) (e : UInt32) (randomizer message : List UInt8) : List UInt8 :=
  (hashBytes (pp ++ address (tweak 12 0 e) ++ message ++ randomizer)).take 16

/-- `LOW = u128::MAX / 3`: the low bit of every two-bit digit. -/
def low : Nat := (2 ^ 128 - 1) / 3

/-- `!LOW` in `u128`: the high bit of every digit. -/
def notLow : Nat := 2 ^ 128 - 1 - low

/-- `u128::count_ones`. -/
def countOnes (x : Nat) : Nat := ∑ j ∈ Finset.range 128, (x.testBit j).toNat

/-- `is_codeword`: the 64 digits (each its low bit plus twice its high bit) sum to `133`. -/
def isCodeword (d : Nat) : Bool := countOnes (d &&& low) + 2 * countOnes (d &&& notLow) == 133

/-- The 64 two-bit digits of `d`, a byte each (`digits`). -/
def digits (d : Nat) : List UInt8 := (List.range 64).map fun i ↦ UInt8.ofNat (d >>> (2 * i) &&& 3)

/-- `codeword`: the digest's 64 digits, if it is a codeword. -/
def codeword (digest : List UInt8) : Option (List UInt8) :=
  if isCodeword (leNat digest) then some (digits (leNat digest)) else none

/-- `chain_ends`: each chain walked from the signature's value at its digit to its end. -/
def chainEnds (pp : List UInt8) (e : UInt32) (x : List UInt8) (values : List (List UInt8)) :
    List (List UInt8) :=
  (List.range 64).map fun i ↦ chain pp e i (x.getD i 0).toNat (3 - (x.getD i 0).toNat) (values.getD i [])

/-- `wots_leaf`: the leaf of the chains walked from the signature's values to their ends, or
`None` if the message digest is not a codeword. -/
def wotsLeaf (pp : List UInt8) (e : UInt32) (message randomizer : List UInt8)
    (values : List (List UInt8)) : Option (List UInt8) :=
  (codeword (messageDigest pp e randomizer message)).map fun x ↦ wotsLeafHash pp e (chainEnds pp e x values)

/-! ## The tree (`tree.rs`, `keccak256`'s `path_fold`) -/

/-- `node`: the Merkle parent at `level` and index `j`, `Th` over its two children. -/
def node (pp : List UInt8) (level : Nat) (j : UInt32) (children : List UInt8) : List UInt8 :=
  th pp (tweak 3 level.toUInt32 j) children

/-! ## Verification (`scheme.rs`) -/

/-- `LeanXmssPublicKey`. -/
structure PublicKey where
  /-- `merkle_root`. -/
  merkleRoot : List UInt8
  /-- `public_param`. -/
  publicParam : List UInt8

/-- `LeanXmssSignature`. -/
structure Signature where
  /-- `leaf_index`. -/
  leafIndex : UInt32
  /-- `randomizer`. -/
  randomizer : List UInt8
  /-- `chain_values`. -/
  chainValues : List (List UInt8)
  /-- `path`. -/
  path : List (List UInt8)

/-- The root that `path_fold` reaches from key `e`'s leaf and its path. -/
def root (pp : List UInt8) (e : UInt32) (path : List (List UInt8)) (leaf : List UInt8) : List UInt8 :=
  pathFold leaf e.toNat path fun level j children ↦ node pp level j.toUInt32 children

/-- **`verify`**: the leaf from the message, folded up the path, compared with the key's root. -/
def verify (pk : PublicKey) (message : List UInt8) (sig : Signature) : Bool :=
  match wotsLeaf pk.publicParam sig.leafIndex message sig.randomizer sig.chainValues with
  | none => false
  | some leaf => root pk.publicParam sig.leafIndex sig.path leaf == pk.merkleRoot

/-! ## Parsing -/

/-- `LeanXmssPublicKey::from_bytes`: the root, then the public parameter. -/
def PublicKey.fromBytes (bytes : List UInt8) : PublicKey := ⟨bytes.take 16, bytes.drop 16⟩

/-- `LeanXmssSignature::from_bytes`: the leaf index, the randomizer, the 64 chain values and the
32 path nodes. -/
def Signature.fromBytes (bytes : List UInt8) : Signature :=
  ⟨u32Of (bytes.take 4), slice bytes 4 16, (List.range 64).map fun i ↦ slice bytes (20 + 16 * i) 16,
    (List.range 32).map fun j ↦ slice bytes (1044 + 16 * j) 16⟩

/-! ## The wrapper (`rustc/xmss.rs`) -/

/-- **`xmss_verify`** on the crate's byte encodings (`pk`: 32, `msg`: 32, `sig`: 1556): `verify`
of the key and the signature parsed from their bytes, and the message. -/
def xmssVerifyBytes (pk msg sig : List UInt8) : Bool :=
  verify (PublicKey.fromBytes pk) msg (Signature.fromBytes sig)

end NativeRustc.Xmss
