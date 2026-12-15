module

public import NativeRustc.Keccak.Hasher

/-!
# leanXMSS verification as the Rust code computes it

`crates/lean_xmss` transcribed over byte strings, one definition per Rust function, for the
machine code of `rustc/xmss.rs` to refine: the address of a hash call (`adrs`, FIPS 205's
compressed address at layer 0 and tree 0, `keccak256`'s `adrs`), the tweakable hash `th`
(`hashBytes`, Keccak-256, of `P | A | payload`, truncated: the `Hasher` of
`NativeRustc.Keccak.Hasher` new, updated and finalized), a chain (`chain`), the message digest
(`messageDigest`, `keccak256::hash` of `digestInput`), the codeword (`codeword`, the sum of
its `digits`), the one-time leaf (`wotsLeaf`, its
chain ends `chainEnds`, `wots.rs`), a Merkle node (`node`, `tree.rs`), the fold up the path with
`keccak256`'s `path_fold` (`root`, `NativeRustc.Keccak.pathFold`) and `verify` (`scheme.rs`); the
parsing of the key and the signature (`PublicKey.fromBytes`, `Signature.fromBytes`) and
`xmss_verify` on the three byte buffers (`xmssVerifyBytes`). `NativeRustc.Xmss.Verify` proves
`xmssVerifyBytes` equal to `verifyFieldsWithKeccak` of the decoded inputs (`verify_decode_bytes`),
which is `LeanXmss.verifyWithKeccak` of the bytes (`Native.XmssVerifier.verifyWithKeccak_mk`).

A digest, a randomizer, the public parameter and a chain value are 20 bytes, a message 40, the
message digest 32, the codeword 80 digits of a byte each; the integers are Rust's (`u8`, `u32`,
`u64`), a `usize` a `Nat`.
-/

@[expose] public section

namespace NativeRustc.Xmss

open LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

/-! ## The tweakable hash (`hash.rs`, `keccak256`'s `adrs` and `th`) -/

/-- `u32::to_be_bytes`. -/
def be32 (x : UInt32) : List UInt8 := (u32Bytes x).reverse

/-- `adrs`: the address at layer `0` and tree `0`, `0 (1) | 0 (8) | typ | keypair | word2 |
word3`, the words big-endian. -/
def adrs (typ : UInt8) (keypair word2 word3 : UInt32) : List UInt8 :=
  List.replicate 9 0 ++ [typ] ++ be32 keypair ++ be32 word2 ++ be32 word3

/-- `th`: `Truncate_20` of the hash of `P | A | payload` (`th_hasher(pp, a).update(payload)
.finalize()`). -/
def th (pp a payload : List UInt8) : List UInt8 :=
  (hashBytes (pp ++ a ++ payload)).take 20

/-! ## WOTS+C (`wots.rs`) -/

/-- `chain`: `steps` steps of chain `i` of key `e` from position `start`; the step leaving position
`j` hashes the value at the address `adrs(CHAIN, e, i, j)`. -/
def chain (pp : List UInt8) (e : UInt32) (i start steps : Nat) (value : List UInt8) : List UInt8 :=
  (List.range' start steps).foldl
    (fun current pos ↦ th pp (adrs 0 e i.toUInt32 pos.toUInt32) current) value

/-- `wots_pk`: the leaf, `Th` over the chain ends at `adrs(WOTS_PK, e, 0, 0)`. -/
def wotsLeafHash (pp : List UInt8) (e : UInt32) (ends : List (List UInt8)) : List UInt8 :=
  th pp (adrs 1 e 0 0) ends.flatten

/-- `CONTEXT`, the 18 ASCII bytes `leanXMSS:h32w4T160`. -/
def context : List UInt8 :=
  [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0x3a, 0x68, 0x33, 0x32, 0x77, 0x34, 0x54, 0x31,
    0x36, 0x30]

/-- `FRAME`, `keccak256::frame(&CONTEXT)`: `0 | 18 | CONTEXT`. -/
def frame : List UInt8 := [0, 18] ++ context

/-- `digest_input`: `R | P | root | FRAME | M | BE32(e)`, 124 bytes. -/
def digestInput (randomizer pp root : List UInt8) (e : UInt32) (message : List UInt8) :
    List UInt8 :=
  randomizer ++ pp ++ root ++ frame ++ message ++ be32 e

/-- `message_digest`: `keccak256::hash` of `digest_input`, all 32 bytes. -/
def messageDigest (randomizer pp root : List UInt8) (e : UInt32) (message : List UInt8) :
    List UInt8 :=
  hashBytes (digestInput randomizer pp root e message)

/-- `digits`: digit `i` is bits `6 - 2 (i % 4)` and `7 - 2 (i % 4)` of byte `i / 4`. -/
def digits (digest : List UInt8) : List UInt8 :=
  (List.range 80).map fun i ↦ (digest.getD (i / 4) 0 >>> (6 - 2 * (i % 4)).toUInt8) &&& 3

/-- `codeword`: the digest's 80 digits, if they sum to `160`. -/
def codeword (digest : List UInt8) : Option (List UInt8) :=
  if ((digits digest).map UInt8.toNat).sum == 160 then some (digits digest) else none

/-- `chain_ends`: each chain walked from the signature's value at its digit to its end. -/
def chainEnds (pp : List UInt8) (e : UInt32) (x : List UInt8) (values : List (List UInt8)) :
    List (List UInt8) :=
  (List.range 80).map fun i ↦
    chain pp e i (x.getD i 0).toNat (3 - (x.getD i 0).toNat) (values.getD i [])

/-- `wots_leaf`: the leaf of the chains walked from the signature's values to their ends, or
`None` if the message digest is not a codeword. -/
def wotsLeaf (pp root : List UInt8) (e : UInt32) (message randomizer : List UInt8)
    (values : List (List UInt8)) : Option (List UInt8) :=
  (codeword (messageDigest randomizer pp root e message)).map fun x ↦
    wotsLeafHash pp e (chainEnds pp e x values)

/-! ## The tree (`tree.rs`, `keccak256`'s `path_fold`) -/

/-- `node`: the Merkle parent at `level` and index `j`, `Th` over its two children at
`adrs(TREE, 0, level, j)`. -/
def node (pp : List UInt8) (level : Nat) (j : UInt32) (children : List UInt8) : List UInt8 :=
  th pp (adrs 2 0 level.toUInt32 j) children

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
  match wotsLeaf pk.publicParam pk.merkleRoot sig.leafIndex message sig.randomizer
      sig.chainValues with
  | none => false
  | some leaf => root pk.publicParam sig.leafIndex sig.path leaf == pk.merkleRoot

/-! ## Parsing -/

/-- `LeanXmssPublicKey::from_bytes`: the root, then the public parameter. -/
def PublicKey.fromBytes (bytes : List UInt8) : PublicKey := ⟨bytes.take 20, bytes.drop 20⟩

/-- `LeanXmssSignature::from_bytes`: the leaf index `e` given beside the bytes, then from the bytes
the randomizer, the 80 chain values and the 32 path nodes. -/
def Signature.fromBytes (e : UInt32) (bytes : List UInt8) : Signature :=
  ⟨e, slice bytes 0 20, (List.range 80).map fun i ↦ slice bytes (20 + 20 * i) 20,
    (List.range 32).map fun j ↦ slice bytes (1620 + 20 * j) 20⟩

/-! ## The wrapper (`rustc/xmss.rs`) -/

/-- **`xmss_verify`** on the crate's byte encodings (`pk`: 40, `msg`: 40, `sig`: 2260) and the
leaf index `e`: `verify` of the key and the signature parsed from their bytes, and the message. -/
def xmssVerifyBytes (pk msg sig : List UInt8) (e : UInt32) : Bool :=
  verify (PublicKey.fromBytes pk) msg (Signature.fromBytes e sig)

end NativeRustc.Xmss
