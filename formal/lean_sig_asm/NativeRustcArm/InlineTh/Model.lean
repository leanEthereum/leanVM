module

public import NativeRustc.Keccak.Hasher

/-!
# Short-input Keccak-256 helpers for inlined hash calls

When an inlined Keccak-256 call hashes an input shorter than one 136-byte rate block, the state
starts at zero and `finalize` absorbs the padded input directly into the zero state
(`hashBytes_short`).
-/

namespace NativeRustcArm.InlineTh

open NativeRustc NativeRustc.Keccak LeanVM.Protocol.KeccakHash Native.Keccak

public section

/-- The zero state's bytes. -/
theorem stateBytes_zero : stateBytes (Vector.replicate 25 0) = List.replicate 200 0 := by
  rw [stateBytes, Vector.toList_replicate, wordsBytes_replicate_zero]

/-- **Keccak-256 of a short input**: its padded block absorbed into the zero state, the first 32
bytes. -/
theorem hashBytes_short {d : List UInt8} (h : d.length < 136) :
    hashBytes d = (keccakF (xorBlock (List.replicate 200 0) (finalBlock d))).take 32 := by
  have hd : d.length / 136 = 0 := Nat.div_eq_of_lt h
  rw [hashBytes, ← digestOf_absorb_sponge, hd, Nat.mul_zero, List.drop_zero,
    show sponge d = Vector.replicate 25 0 by rw [sponge, hd]; rfl, ← absorb_stateBytes,
    stateBytes_zero, finalBlock_eq_padBlock]
  rfl

end

end NativeRustcArm.InlineTh
