module

/-!
# `sphincs_verify_checked`'s checks

The wrapper `sphincs_verify_checked` (`rustc/wrapper.rs`) checks its three pointers and lengths
before it calls `sphincs_verify`; `checkedErrorCode` is the error code it returns for a rejected
input.
-/

@[expose] public section

namespace Native.SphincsVerifier

/-- Specification of `sphincs_verify_checked`'s pointer and length checks before calling
`sphincs_verify`: returns `some code` (`2..7`) when an input pointer/length is rejected, or
`none` when all three lengths match (`36, 36, 5646`) and all three pointers are non-null. -/
def checkedErrorCode (pk pkLen msg msgLen sig sigLen : BitVec 64) : Option Nat :=
  if pkLen = 0#64 then some 3
  else if pk = 0#64 then some 2
  else if pkLen ≠ 36#64 then some 3
  else if msgLen = 0#64 then some 5
  else if msg = 0#64 then some 4
  else if msgLen ≠ 36#64 then some 5
  else if sigLen = 0#64 then some 7
  else if sig = 0#64 then some 6
  else if sigLen ≠ 5646#64 then some 7
  else none

end Native.SphincsVerifier
