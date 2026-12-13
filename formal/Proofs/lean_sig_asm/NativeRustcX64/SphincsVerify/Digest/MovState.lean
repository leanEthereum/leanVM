module

public import NativeRustcX64.SphincsVerify.Frame
public import Elf.X64.RepMovs
public import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify

/-!
# The digest's `rep movsq`: its symbolic state (x86-64)

`s31m`: the state after `b31`'s directives before the `rep movsq` and the copy itself, from the
frame's state.
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify

@[expose] public section

/-- `b31`'s state after the `rep movsq`. -/
def s31m : SState :=
  match exec (b31.take 19) (Run.frameState []) with
  | some (S, _) => (S.repMovsq).getD S
  | none => Run.frameState []

end

end NativeRustcX64.SphincsVerifyProof.Digest
