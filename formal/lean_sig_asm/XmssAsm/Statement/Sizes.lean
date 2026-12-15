module

public import Statement.LeanXmss

/-!
# The byte lengths of leanXMSS's inputs

The byte lengths of a public key, a message and a signature, the sizes of the statements' input
buffers, and `checkedErrorCode`, the pointer and length checks of `xmss_verify_checked`.
-/

@[expose] public section

namespace XmssAsm.Statement

/-- Canonical byte length of a leanXMSS public key (the root, then the public parameter). -/
abbrev pkSize : Nat := 36

/-- Canonical byte length of a leanXMSS message. -/
abbrev msgSize : Nat := 36

/-- Canonical byte length of a leanXMSS signature. -/
abbrev sigSize : Nat := 1894

/-- Specification of `xmss_verify_checked`'s pointer and length checks before calling
`xmss_verify`: returns `some code` (`2..7`) when an input pointer/length is rejected, or
`none` when all three lengths match (`pkSize`, `msgSize`, `sigSize`: 36, 36, 1894) and all three
pointers are non-null. The order and the codes are those of `sphincs_verify_checked`. -/
def checkedErrorCode (pk pkLen msg msgLen sig sigLen : BitVec 64) : Option Nat :=
  if pkLen = 0#64 then some 3
  else if pk = 0#64 then some 2
  else if pkLen ≠ BitVec.ofNat 64 pkSize then some 3
  else if msgLen = 0#64 then some 5
  else if msg = 0#64 then some 4
  else if msgLen ≠ BitVec.ofNat 64 msgSize then some 5
  else if sigLen = 0#64 then some 7
  else if sig = 0#64 then some 6
  else if sigLen ≠ BitVec.ofNat 64 sigSize then some 7
  else none

end XmssAsm.Statement

end
