module

public import Sphincs.Statement.LeanSphincs

/-!
# The byte lengths of leanSPHINCS's inputs

The byte lengths of a public key, a message and a signature, the sizes of the statements' input
buffers.
-/

@[expose] public section

namespace SphincsAsm.Statement

/-- Canonical byte length of a leanSPHINCS public key (`PK.seed || PK.root`). -/
abbrev pkSize : Nat := 36

/-- Canonical byte length of a leanSPHINCS message. -/
abbrev msgSize : Nat := 36

/-- Canonical byte length of a leanSPHINCS signature. -/
abbrev sigSize : Nat := 5646

end SphincsAsm.Statement

end
