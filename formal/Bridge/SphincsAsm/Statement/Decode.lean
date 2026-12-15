module

public import Spec.Schemes.LeanSphincs

/-!
# The byte lengths of leanSPHINCS's inputs

The byte lengths of a public key, a message and a signature, the sizes of the statements' input
buffers.
-/

@[expose] public section

namespace SphincsAsm.Statement

/-- Canonical byte length of a leanSPHINCS public key (`PK.seed || PK.root`). -/
abbrev pkSize : Nat := 40

/-- Canonical byte length of a leanSPHINCS message. -/
abbrev msgSize : Nat := 40

/-- Canonical byte length of a leanSPHINCS signature. -/
abbrev sigSize : Nat := 6772

end SphincsAsm.Statement

end
