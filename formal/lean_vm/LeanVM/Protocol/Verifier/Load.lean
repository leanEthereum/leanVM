/-
  LeanVM.Protocol.Verifier.Load

  The serializers of the proof files' words, digests and scalars, and their round trips.
-/

module

public import LeanVM.Protocol.Verifier
import LeanVM.Protocol.Compile.Rom.Encoding
import LeanVM.Protocol.KeccakHash

/-!
# The proof files, round trips

The serializer of scalars (`eBytes`), and the round trips of the decoders of
`LeanVM.Protocol.Verifier`, both ways: decoding a serialized value gives it back, and a byte string
that decodes is the serialization of what it decodes to.
-/

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile.Rom
open EthLib.Cryptography.Hash.Keccak (toLEBytes)

@[expose] public section

/-! ## The serializers -/

/-- The 16 bytes of a scalar (`Proof::to_bytes`, `crates/verifier/src/wire.rs`): its two limbs'. -/
def eBytes (x : E) : Bytes := K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)

/-! ## Round trips -/

/-! ### Lists of fixed-size values -/

section ReadMany

variable {α : Type} {size : ℕ} {decode : Bytes → α} {enc : α → Bytes}

end ReadMany

end
end LeanVM.Protocol.Verifier
