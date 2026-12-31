module

public import NativeRustcX64.SphincsVerify.Frame

/-!
# The frame's symbolic state in the FORS key's blocks (x86-64)

`fS k b`: the frame state (`Run.frameState`) with the registers `k` known and the bounds `b`.
-/

namespace NativeRustcX64.SphincsVerifyProof.ForsKey

open NativeRustcX64.Sym

@[expose] public section

/-- The frame's symbolic state: RSP its base, the registers `k`, the bounds `b`. -/
def fS (k : List (Reg64 × Sym)) (b : List (Sym × Nat) := []) : SState :=
  Run.frameState k [] b

end

end NativeRustcX64.SphincsVerifyProof.ForsKey
