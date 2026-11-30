module

public import X86.Auto.LinkProbe
public import X86.Auto.Outer
public import X86.Auto.Leaf
public meta import X86.Auto.LinkProbe
public meta import X86.Sym

namespace X86.Auto.LinkProbe

open X86 X86.Sym X86.Cfg X86.Code.F.Link_365d34c1

@[expose] public section

def stops : List Nat := stopsOf code jumps [j3]

auto_walk wE := run code jumps stops 0 cE.toCut2.S
auto_walk wH := run code jumps stops cH0.i cH0.toCut2.S
auto_walk wC := run code jumps stops cC0.i cC0.toCut2.S
auto_walk wD := run code jumps stops cD0.i cD0.toCut2.S

theorem headOk : nextOkH named cE cH0 wE.S0 = true := by decide +kernel
theorem atOk : callOkO [] 96 [(.rax, 21)] [] cH0 cA0 wH.S0 [(1, 0, 144)] = true := by decide +kernel
theorem cellOk : carveOk cO0 cC0 22 24 0 (.var 21) = true := by decide +kernel
theorem joinOk0 : nextOkH [] cC0 cJ0 wC.S0 = true := by decide +kernel
theorem joinOk1 : nextOkH [] cC0 cJ0 wC.S1 = true := by decide +kernel
theorem goiOk : callOkO [(24, .load 1 72 4)] 96 [(.rax, 23)] [] cD0 cG0 wD.S0 [(1, 0, 144)] = true := by decide +kernel

/-- The `.heapAdd`/`.heapDrop` cuts are `outToHeap`'s and `heapToOut`'s. -/
theorem oEq : cO0 = { cA0 with heap := cA0.heap ++ [(.var 21, .lit 24)], hregs := [] } := rfl
theorem dEq : cD0 = { cJ0 with heap := [], hregs := [] } := rfl
theorem jh : cJ0.heap = [] ++ [(.var 21, .lit 24)] := by decide +kernel

end

end X86.Auto.LinkProbe
