module

public import NativeRustc.Digest
public import NativeRustc.Keccak.Hasher
public import Spec.LeanSphincs

/-!
# Keccak-256 as the statement computes it

The statement's Keccak-256 (`HashSig.keccak`) is `hashBytes` (`run_keccak`), which has 32 bytes
(`length_hashBytes`).
-/

@[expose] public section

namespace NativeRustc

open LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

theorem length_hashBytes (input : List UInt8) : (hashBytes input).length = 32 := by
  rw [hashBytes, show digestBytes (keccak256 input) = wordsBytes (keccak256 input).toList from rfl,
    Proof.length_wordsBytes]
  simp

/-- **The statement's Keccak-256** is `hashBytes`. -/
theorem run_keccak (data : List UInt8) : HashSig.keccak data = hashBytes data :=
  rfl

end NativeRustc
