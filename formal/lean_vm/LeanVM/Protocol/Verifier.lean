/-
  LeanVM.Protocol.Verifier

  The leanVM verifier (`Statement.Verifier.Lib`) on its files: decoding the bytecode, the public
  input and the scalar stream.
-/

module

public import Statement.Verifier.Lib
public import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes
import LeanVM.Facts.Verifier
import Statement.Field
import LeanVM.Semantics.Lemmas
import FastFields.QuadExt
import FastFields.FieldWords

open EthLib.Cryptography.Hash.Keccak (Lanes4 toLEBytes toList_toLEBytes)
open EthLib.Cryptography.Hash.Keccak.Internal (bytesOfLane)

/-!
# The verifier on its files

The verifier is `Statement.Verifier.Lib`. This module adds the decoders `lake exe leanvm-verify`
and `lake exe leanvm-prove` need to run it on the files the Rust prover's proofs are written to
(`scripts/export-verifier-fixtures-rust.sh`).
-/

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters

@[expose] public section

open LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

/-!
## Decoding the files

* `bytecode.bin`: the bytecode table, 8 little-endian bytes per `K` word (`decodeWords`);
* `public_input.bin`: the 32 bytes of the public input digest (`decodeDigest`);
* `stream.bin`: the scalar stream, 16 bytes per `E` element, its two limbs in order
  (`decodeScalars`).

The Merkle openings are read by `leanvm-verify` (`readPhasesFile`) or from the wire encoding
(`Proof.fromBytes`, `LeanVM.Wire.Encoding`).
-/

/-! ### Words -/

/-- The 64-bit word of eight little-endian bytes. -/
def laneOfBytes (b : Bytes) : UInt64 :=
  UInt64.ofNat ((List.range 8).foldr (fun i acc ↦ (b.getD i 0).toNat + 256 * acc) 0)

/-- Read `n` values of `size` bytes each with `decode`, and the bytes after them; `none` if the
bytes run out (checked on the next `size` bytes, not on the length of all the rest). -/
def readMany {α : Type} (size : ℕ) (decode : Bytes → α) : ℕ → Bytes → Option (List α × Bytes)
  | 0, b => some ([], b)
  | n + 1, b =>
    if (b.take size).length = size then
      (readMany size decode n (b.drop size)).map fun r ↦ (decode (b.take size) :: r.1, r.2)
    else none

/-- The `K` word of eight little-endian bytes. -/
def kOfBytes (b : Bytes) : K := K.ofLane (laneOfBytes b)

/-- The digest of 32 bytes, its four words little-endian. -/
def digestOfBytes (b : Bytes) : Lanes4 :=
  ⟨laneOfBytes b, laneOfBytes (b.drop 8), laneOfBytes (b.drop 16), laneOfBytes (b.drop 24)⟩

/-- The scalar of 16 bytes, two little-endian limbs. -/
def eOfBytes (b : Bytes) : E := E.ofLimbs (kOfBytes b) (kOfBytes (b.drop 8))

/-! ### Round trips -/

/-- A lane is read back from the head of its eight bytes (`toLEBytes`). -/
theorem laneOfBytes_wordBytes_append (w : UInt64) (rest : Bytes) :
    laneOfBytes ((toLEBytes w).toList ++ rest) = w := by
  apply UInt64.toNat_inj.mp
  have hw := w.toNat_lt
  simp only [laneOfBytes, toList_toLEBytes, bytesOfLane, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.foldr_cons,
    List.foldr_nil, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow]
  norm_num
  omega

/-- The bytes of the lane read from the head of a byte string are its first eight. -/
theorem wordBytes_laneOfBytes {b : Bytes} (h : 8 ≤ b.length) :
    (toLEBytes (laneOfBytes b)).toList = b.take 8 := by
  match b, h with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
    have h0 := b0.toNat_lt
    have h1 := b1.toNat_lt
    have h2 := b2.toNat_lt
    have h3 := b3.toNat_lt
    have h4 := b4.toNat_lt
    have h5 := b5.toNat_lt
    have h6 := b6.toNat_lt
    have h7 := b7.toNat_lt
    simp only [laneOfBytes, toList_toLEBytes, bytesOfLane, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.foldr_cons,
      List.foldr_nil, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.take_succ_cons, List.take_zero,
      List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
      simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] <;> norm_num at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;> omega

/-- A `K` word is read back from the head of its bytes. -/
theorem kOfBytes_kBytes_append (a : K) (rest : Bytes) : kOfBytes (K.toBytes a ++ rest) = a := by
  simp only [kOfBytes, K.toBytes, laneOfBytes_wordBytes_append, K.ofLane_lane]

/-- The bytes of the word read from the head of a byte string are its first eight. -/
theorem kBytes_kOfBytes {b : Bytes} (h : 8 ≤ b.length) : K.toBytes (kOfBytes b) = b.take 8 := by
  simp only [kOfBytes, K.toBytes, K.lane_ofLane, wordBytes_laneOfBytes h]


/-! ### The files -/

/-- Read exactly the whole of a byte string as values of `size` bytes. -/
def decodeAll {α : Type} (size : ℕ) (decode : Bytes → α) (b : Bytes) : Option (List α) :=
  match readMany size decode (b.length / size) b with
  | some (xs, []) => some xs
  | _ => none

/-- `bytecode.bin`: the bytecode's words. -/
def decodeWords (b : Bytes) : Option (List K) := decodeAll 8 kOfBytes b

/-- `public_input.bin`: the 32-byte public input. -/
def decodeDigest (b : Bytes) : Option Lanes4 :=
  if b.length = 32 then some (digestOfBytes b) else none

/-- `stream.bin`: the scalars. -/
def decodeScalars (b : Bytes) : Option (List E) := decodeAll 16 eOfBytes b

end
end LeanVM.Protocol.Verifier
