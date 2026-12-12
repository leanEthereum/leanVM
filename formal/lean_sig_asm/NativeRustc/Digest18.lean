module

public import NativeRustc.Digest
public import NativeRustc.Keccak.Hasher
public import Statement.LeanSphincs

/-!
# Keccak-256 as the statement computes it

The statement's `Sphincs.keccak` over Keccak-f[1600] in `Id` is `hashBytes` (`run_keccak`), which
has 32 bytes (`length_hashBytes`).
-/

@[expose] public section

namespace NativeRustc

open LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

theorem length_hashBytes (input : List UInt8) : (hashBytes input).length = 32 := by
  rw [hashBytes, show digestBytes (keccak256 input) = wordsBytes (keccak256 input).toList from rfl,
    Proof.length_wordsBytes]
  simp

/-- **The statement's Keccak-256** over Keccak-f[1600] in `Id` is `hashBytes`. -/
theorem run_keccak (data : List UInt8) :
    Id.run (_root_.Sphincs.keccak (m := Id) LeanVM.Semantics.keccakF1600 data) = hashBytes data :=
  rfl

end NativeRustc
