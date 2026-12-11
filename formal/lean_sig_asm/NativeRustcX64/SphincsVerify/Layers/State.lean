module

public import NativeRustcX64.SphincsVerify.Frame

/-!
# The layers' symbolic frame state (x86-64)

`fS k`: region 0 the frame with the return address, region 1 the 16 bytes below it, regions 2 and
3 the memcpy and memset GOT slots, RSP the frame's base, the registers `k` known.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustcX64.Sym

@[expose] public section

/-- The symbolic frame state: RSP the frame's base, the registers `k` known, the bounds `b`. -/
def fS (k : List (Reg64 × Sym)) (b : List (Sym × Nat) := []) : SState :=
  Run.frameState k [] b

end

end NativeRustcX64.SphincsVerifyProof.Layers
