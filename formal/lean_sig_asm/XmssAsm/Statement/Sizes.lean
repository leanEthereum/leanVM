module

public import Statement.LeanXmss

/-!
# The byte lengths of leanXMSS's inputs

The byte lengths of a public key, a message and a signature, the sizes of the statements' input
buffers, `leafIndexOf`, the leaf index an argument register or stack word carries, and
`checkedErrorCode`, the pointer and length checks of `xmss_verify_checked`.
-/

@[expose] public section

namespace XmssAsm.Statement

/-- Canonical byte length of a leanXMSS public key (the root, then the public parameter). -/
abbrev pkSize : Nat := 40

/-- Canonical byte length of a leanXMSS message. -/
abbrev msgSize : Nat := 40

/-- Canonical byte length of a leanXMSS signature, without its leaf index. -/
abbrev sigSize : Nat := 2260

/-- The leaf index a 64-bit argument carries: its low 32 bits, as the System V and AArch64 ABIs pass
a `u32`. -/
abbrev leafIndexOf (w : BitVec 64) : LeanXmss.LeafIndex := (w.setWidth 32).toFin

/-- Specification of `xmss_verify_checked`'s pointer and length checks before calling
`xmss_verify`: returns `some code` (`2..7`) when an input pointer/length is rejected, or
`none` when all three lengths match (`40, 40, 2260`) and all three pointers are non-null. The
order and the codes are those of `sphincs_verify_checked`. -/
def checkedErrorCode (pk pkLen msg msgLen sig sigLen : BitVec 64) : Option Nat :=
  if pkLen = 0#64 then some 3
  else if pk = 0#64 then some 2
  else if pkLen ≠ 40#64 then some 3
  else if msgLen = 0#64 then some 5
  else if msg = 0#64 then some 4
  else if msgLen ≠ 40#64 then some 5
  else if sigLen = 0#64 then some 7
  else if sig = 0#64 then some 6
  else if sigLen ≠ 2260#64 then some 7
  else none

end XmssAsm.Statement

end
