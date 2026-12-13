/-
  Zkvm.Verifier

  The leanVM verifier (`Spec.Zkvm.Verifier.Lib`) on its files: decoding the bytecode and the public
  input.
-/

module

public import Spec.Zkvm.Verifier.Lib
public import Spec.Zkvm.Encoding
import Zkvm.Facts.Verifier
import Spec.Common.Fast.Keccak

/-!
# The verifier on its files

The verifier is `Spec.Zkvm.Verifier.Lib`, run by `lake exe leanvm-verify` on the files the Rust
prover's proofs are written to (`scripts/export-verifier-fixtures-rust.sh`):

* `bytecode.bin`: the bytecode table, 8 little-endian bytes per `K` word (`decodeWords`,
  `decodeProgram`, `Spec/Zkvm/Encoding.lean`);
* `public_input.bin`: the 32 bytes of the public input digest (`decodeDigest`, there).

The proof is its file's bytes.
-/
