module

public import Security.Isa

/-!
# How the guest's code is written

The generated code (`Guest/Statement/Data/`) writes each instruction with the ISA's constructors and
two abbreviations: `a i`, the operand `g^i` naming the word `fp[i]` at `fp · g^i`, and `k k0 k1`,
the constant `k0 + k1·y` by its two 64-bit limbs.
-/

@[expose] public section

namespace LeanVM.Guest.Data

open LeanVM.Parameters LeanVM.Semantics Common.Parameters

def a (i : Nat) : K := addressOfIndex i

def k (k0 k1 : Nat) : E := E.ofLimbs (K.ofBits k0) (K.ofBits k1)

end LeanVM.Guest.Data
