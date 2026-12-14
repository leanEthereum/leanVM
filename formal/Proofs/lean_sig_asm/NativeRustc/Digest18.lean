module

public import NativeRustc.Digest
public import NativeRustc.Keccak.Hasher
public import Spec.Schemes.LeanSphincs

/-!
# The length of Keccak-256's bytes

`hashBytes` has 32 bytes (`length_hashBytes`).
-/

@[expose] public section

namespace NativeRustc

open LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

theorem length_hashBytes (input : List UInt8) : (hashBytes input).length = 32 := by
  rw [hashBytes, show digestBytes (keccak256 input) = wordsBytes (keccak256 input).toList from rfl,
    Proof.length_wordsBytes]
  simp

end NativeRustc
