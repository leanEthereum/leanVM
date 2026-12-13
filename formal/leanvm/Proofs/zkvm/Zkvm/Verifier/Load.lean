/-
  Zkvm.Verifier.Load

  The round trips of the files' words with their decoders.
-/

module

public import Zkvm.Verifier
public import Isa.Semantics.Lemmas
public import Theory.Pcs.Scheme
import Isa.Semantics.Lemmas
import Mathlib.Tactic.NormNum.Basic

/-!
# The files' words, round trips

The round trips of the decoders of `LeanVM.Protocol.Verifier`, both ways: decoding a serialized
word gives it back, and the serialization of the word decoded from a byte string is its first
bytes.
-/

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile Common Common.Parameters
  Common.Transcript
open Common.KeccakHash

@[expose] public section

/-! ## Round trips -/

/-- A lane is read back from the head of its eight bytes (`wordBytes`). -/
theorem laneOfBytes_wordBytes_append (w : UInt64) (rest : Bytes) :
    laneOfBytes (wordBytes w ++ rest) = w := by
  apply UInt64.toNat_inj.mp
  have hw := w.toNat_lt
  simp only [laneOfBytes, wordBytes, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append, List.foldr_cons,
    List.foldr_nil, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow]
  norm_num
  omega

/-- The bytes of the lane read from the head of a byte string are its first eight. -/
theorem wordBytes_laneOfBytes {b : Bytes} (h : 8 ≤ b.length) :
    wordBytes (laneOfBytes b) = b.take 8 := by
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
    simp only [wordBytes, laneOfBytes, List.range_succ, List.range_zero, List.nil_append,
      List.map_cons, List.map_nil, List.cons_append, List.foldr_cons,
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

end
end LeanVM.Protocol.Verifier
