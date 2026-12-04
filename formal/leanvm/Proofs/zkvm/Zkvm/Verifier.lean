/-
  Zkvm.Verifier

  The leanVM verifier (`Zkvm.Statement.Verifier.Lib`) on its files: decoding the scalar stream.
-/

module

public import Zkvm.Statement.Verifier.Lib
public import Zkvm.Statement.Encoding
import Zkvm.Facts.Verifier
import Common.Statement.Fast.Keccak
import FastFields.QuadExt
import FastFields.FieldWords

/-!
# The verifier on its files

The verifier is `Zkvm.Statement.Verifier.Lib`, and its bytecode and public input files decode by
`decodeWords`, `decodeProgram` and `decodeDigest` (`Zkvm/Statement/Encoding.lean`). This module adds
the scalar stream's decoder `lake exe leanvm-verify` needs to run it on the files the Rust prover's
proofs are written to (`scripts/export-verifier-fixtures-rust.sh`).
-/

namespace LeanVM.Protocol.Verifier

open Common

open LeanVM.Parameters Common.Parameters

@[expose] public section

open LeanVM.Semantics Common.KeccakHash LeanVM.Protocol.Compile Common.Transcript

/-!
## Decoding the files

* `bytecode.bin`: the bytecode table, 8 little-endian bytes per `K` word (`decodeWords`,
  `Zkvm/Statement/Encoding.lean`);
* `public_input.bin`: the 32 bytes of the public input digest (`decodeDigest`, there);
* `stream.bin`: the scalar stream, 16 bytes per `E` element, its two limbs in order
  (`decodeScalars`).

The Merkle openings are read by `leanvm-verify` (`readPhasesFile`) or from the wire encoding
(`Proof.fromBytes`, `Zkvm/Statement/Wire.lean`).
-/

/-- The scalar of 16 bytes, two little-endian limbs. -/
def eOfBytes (b : Bytes) : E := E.ofLimbs (kOfBytes b) (kOfBytes (b.drop 8))

/-- `stream.bin`: the scalars. -/
def decodeScalars (b : Bytes) : Option (List E) := decodeAll 16 eOfBytes b

end
end LeanVM.Protocol.Verifier
