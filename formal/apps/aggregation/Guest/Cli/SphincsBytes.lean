/-
  Guest.Cli.SphincsBytes

  A leanSPHINCS public key and signature read from their bytes, for the executables (`guest-diff`,
  `guest-run`, `scheme-vectors`). No proof imports it.
-/

module

public import Sphincs.Statement.LeanSphincs

@[expose] public section

namespace LeanVM.Cli

/-- A leanSPHINCS public key from its `36` bytes; none at another length. -/
def sphincsPublicKey? (bytes : List UInt8) : Option Sphincs.PublicKey :=
  if bytes.length = 36 then some (Sphincs.PublicKey.ofBytes bytes) else none

/-- A leanSPHINCS signature from its bytes; none at another length. -/
def sphincsSignature? (bytes : List UInt8) : Option Sphincs.Signature :=
  if bytes.length = Sphincs.signatureByteCount then some (Sphincs.Signature.ofBytes bytes) else none

end LeanVM.Cli
