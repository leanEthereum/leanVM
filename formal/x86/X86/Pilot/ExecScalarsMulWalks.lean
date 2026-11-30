module

public import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the `MUL` arm's walks

Region 0 is the frame from its return slot (as in `ExecScalarsXor`; `wX1`'s and `wX3`'s cuts at 355 and 435 there).
`wM1`: from the back-solve's end (420) to the first `Mem::read` (back at 426). `wM3`: from the second read's return
(431; `XOR`'s path at 746, a cut) to `field::mul` (back at 439). `wM5`: to `Mem::put` (back at 756).
-/

namespace X86.Pilot.ExecScalarsXor

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

sym_walk wM1 := run code jumps [] 420 SF
sym_walk wM3 := run code jumps [746] 431 SF
sym_walk wM5 := run code jumps [] 439 SF

/-- The first read's call from 420. -/
theorem wM1_f0 : (wM1.S0.reg .rsp == some (.ptr 0 0) && wM1.S0.regions == [1752] &&
    writesWithin wM1.S0 [(0, 0, 8)] && wM1.S0.reg .rdi == some (.ptr 0 280) && wM1.S0.reg .rbx == some (.ptr 0 280) &&
    wM1.S0.reg .rsi == some (.load 0 24 8) &&
    ([Reg64.r12, .r14, .r15].all fun q => wM1.S0.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `field::mul`'s call from 431 (`XOR`'s at 746, a cut): the first word in RSI:RDI, the second in RCX:RDX, the second
cell at frame word 416. -/
theorem wM3_f1 : (wM3.S1.reg .rsp == some (.ptr 0 0) && wM3.S1.regions == [1752] &&
    writesWithin wM3.S1 [(0, 0, 8), (0, 424, 432)] && loadSym wM3.S1.mem 0 424 8 == .reg .r12 &&
    wM3.S1.reg .rdi == some (.reg .rbp) && wM3.S1.reg .rsi == some (.reg .r13) &&
    wM3.S1.reg .rdx == some (.reg .rax) && wM3.S1.reg .rcx == some (.reg .rdx) &&
    ([Reg64.r14, .r15].all fun q => wM3.S1.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `put`'s call: the product, the third cell. -/
theorem wM5_f0 : (wM5.S0.reg .rsp == some (.ptr 0 0) && wM5.S0.regions == [1752] &&
    writesWithin wM5.S0 [(0, 0, 8)] && wM5.S0.reg .rdx == some (.reg .rax) && wM5.S0.reg .rcx == some (.reg .rdx) &&
    wM5.S0.reg .rdi == some (.ptr 0 280) && wM5.S0.reg .rbp == some (.ptr 0 280) &&
    wM5.S0.reg .rsi == some (.un .trunc .W32 (.load 0 16 8)) && wM5.S0.reg .r12 == some (.load 0 16 8) &&
    ([Reg64.r14, .r15].all fun q => wM5.S0.reg q == some (.reg q))) = true := by
  decide +kernel

end

end X86.Pilot.ExecScalarsXor
