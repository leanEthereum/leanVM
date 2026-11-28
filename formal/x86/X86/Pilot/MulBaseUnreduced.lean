module

public import X86.Sym
public import X86.Code.F.Mul_base_unreduced
public meta import X86.Code.F.Mul_base_unreduced
public meta import X86.Sym

/-!
# Pilot: `F128x8::mul_base_unreduced`

The executor on the function's one block, from a state with its input (`rsi`, 128 bytes), its output (`rdi`, 256
bytes) and the return address (`rsp`) in regions 0, 1 and 2, the input and output 32-byte aligned.
-/

namespace X86.Pilot.MulBaseUnreduced

open X86.Sym

@[expose] public section

/-- The state at the entry. -/
def S0 : SState :=
  ((init [128, 256, 8] [(.rsi, .ptr 0 0), (.rdi, .ptr 1 0), (.rsp, .ptr 2 0)]).withAlign 0 5).withAlign 1 5

sym_block run := exec X86.Code.F.Mul_base_unreduced.code S0

end

end X86.Pilot.MulBaseUnreduced
