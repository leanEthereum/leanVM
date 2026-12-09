module

public import Statement.LeanXmss

/-!
# The byte lengths of leanXMSS's inputs

The byte lengths of a public key, a message and a signature, the sizes of the statements' input
buffers.
-/

@[expose] public section

namespace XmssAsm.Statement

/-- Canonical byte length of a leanXMSS public key (the root, then the public parameter). -/
abbrev pkSize : Nat := 36

/-- Canonical byte length of a leanXMSS message. -/
abbrev msgSize : Nat := 36

/-- Canonical byte length of a leanXMSS signature. -/
abbrev sigSize : Nat := 1894

end XmssAsm.Statement

end
