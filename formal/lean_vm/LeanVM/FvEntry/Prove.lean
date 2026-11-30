/-
  LeanVM.FvEntry.Prove

  The x86 binary's entry point `leanvm_fv_prove` (`crates/fv_entry/src/lib.rs`) as one function from bytes
  to bytes: `fvProve`.
-/

module

public import LeanVM.FvEntry.Node
public import LeanVM.Wire.Encoding

/-!
# `leanvm_fv_prove`, specified

`fvProve input outCap` is what `leanvm_fv_prove(guest, input, out, out_cap)` writes
(`crates/fv_entry/src/lib.rs`, `prove`): the input decoded (`decodeInput`), the node `aggregate`
builds (`LeanVM.FvEntry.aggregate`), the guest's proof of it (`guestProve` over Keccak-f[1600], with
the nonces below `2^64 - 1` per proof of work, those `grind_from` tries: its last batch ends at
`u64::MAX`, exclusive), and the output: the claims' length (a little-endian `u32`), the claims
(`AggregateClaims::to_bytes`), then the proof (`AggregateProof::to_bytes`: the deferred point, then
the wire encoding `Proof.toBytes`). An error is the binary's code (`FvError.code`).

**The guest.** The binary takes the guest as an input of its own (`Program::from_bytes` of the guest's
bytes, `Error::Guest` where they are no program's encoding); here it is the deployed guest,
`guestProgram`, and nothing decodes the guest's bytes. The end theorem's domain is the binary's runs
whose guest input is the canonical guest's encoding (`Program::to_bytes` of
`aggregation::unified_guest`).

`fvProveWith guest` is the same over an equal program (`guestArray`, whose instructions read faster),
as `guestProve` takes one.
-/

@[expose] public section

namespace LeanVM.FvEntry

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest

/-- Why `prove` wrote no proof (`Error`, `crates/fv_entry/src/lib.rs`). -/
inductive FvError where
  /-- The guest is not one program's encoding (never here: the guest is `guestProgram`). -/
  | guest
  /-- The input is not one encoding. -/
  | decode
  /-- The aggregation failed. -/
  | prove
  /-- The output does not fit. -/
  | outputTooSmall
  deriving DecidableEq

/-- The code `leanvm_fv_prove` returns for an error: `-1`, `-2`, `-3`, `-4` for `decode`, `prove`,
`outputTooSmall`, `guest`. -/
def FvError.code : FvError → Int
  | .decode => -1
  | .prove => -2
  | .outputTooSmall => -3
  | .guest => -4

/-! ## The output -/

/-- The eight little-endian bytes of a `u64`, modulo `2^64`. -/
def u64Bytes (value : ℕ) : List UInt8 :=
  (List.range 8).map fun k ↦ UInt8.ofNat (value / 256 ^ k)

/-- **`AggregateClaims::to_bytes`** (`crates/claims/src/lib.rs`): for leanXMSS, then leanSPHINCS, a
`u64` count and each claim's 32-byte key and 32-byte message; then `0`, or `1` and the 32-byte DA
root. -/
def AggregateClaims.toBytes (claims : AggregateClaims) : List UInt8 :=
  u64Bytes claims.leanXmss.length ++ claims.leanXmss.flatMap xmssKey ++
    u64Bytes claims.leanSphincs.length ++ claims.leanSphincs.flatMap sphincsKey ++
    match claims.daCommitment with
    | none => [0]
    | some root => 1 :: digestBytes root

/-- **`AggregateProof::to_bytes`** (`crates/aggregation/src/proof.rs`, `encode`): the deferred
point, a `u64` count and each element's two little-endian words, then the VM proof's wire encoding
(`Proof::write_bytes`). -/
def AggregateProof.toBytes (proof : AggregateProof) : List UInt8 :=
  u64Bytes proof.bytecodePoint.length ++ proof.bytecodePoint.flatMap E.toBytes ++
    proof.proof.toBytes

/-- **The output** (`prove`): the claims' length as a `u32`, the claims, then the proof;
`outputTooSmall` if it is longer than `outCap` bytes or the claims' length does not fit a `u32`. -/
def encodeOutput (claims : AggregateClaims) (proof : AggregateProof) (outCap : ℕ) :
    Except FvError (List UInt8) := do
  let (claims, proof) := (claims.toBytes, proof.toBytes)
  if outCap < 4 + claims.length + proof.length then throw .outputTooSmall
  if 2 ^ 32 ≤ claims.length then throw .outputTooSmall
  return LeanVM.Prover.u32Bytes claims.length ++ claims ++ proof

/-! ## The entry point -/

/-- **`prove`** on the guest `guest`, an equal program to `guestProgram`: decode, aggregate (every
`AggregateError` is `Error::Prove`), prove at the input's rate, encode. -/
def fvProveWith (guest : LeanIsaProgram) (input : List UInt8) (outCap : ℕ) :
    Except FvError (List UInt8) := do
  let bytecode := bytecodeWords guest
  let table := bytecode.toArray
  let some decoded := decodeInput (Nat.log2 table.size) input | throw .decode
  let .ok node := aggregate bytecode table (deployedSeed guest) decoded | throw .prove
  let some proof := guestProve (m := Id) keccakF1600 guest node.statement node.witness
      decoded.logInvRate (2 ^ 64 - 1) | throw .prove
  encodeOutput node.claims ⟨node.statement.deferredClaim.bytecodePoint, proof⟩ outCap

/-- **`leanvm_fv_prove`, specified**: the bytes the binary writes for `input` into a buffer of
`outCap` bytes, or its error, its guest input being the deployed guest's (`guestProgram`). -/
def fvProve (input : List UInt8) (outCap : ℕ) : Except FvError (List UInt8) :=
  fvProveWith guestProgram input outCap

end LeanVM.FvEntry

end
