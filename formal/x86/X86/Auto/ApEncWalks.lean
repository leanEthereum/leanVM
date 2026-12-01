module

public import X86.Auto.ApEncCuts
public import X86.Auto.FrameArr
public import X86.Auto.Leaf
public meta import X86.Auto.ApEncCuts
public meta import X86.Sym

/-!
# `isa::program::encode`: the walks, one per tag

The loop indexes two frame arrays by its counter `r13` (ghost 18, below 9 at the head and back from `g_pow`:
`Skel.bounds`): the exponents (`u32`, frame offset 28, region offset 140) are read as a `loadx`, the results (`u64`,
frame offset 64, region offset 176) written as slots (`slotsOk`). `g_pow` runs in the frame (`fsz` 328: its 104
bytes below the call's return slot).
-/

namespace X86.Auto.ApEnc

open X86 X86.Sym X86.Cfg X86.Code.F.Program_encode_2f991b8e

@[expose] public section

auto_walk wT0 := run code (jt 0) [98] 0 (cE 0).toCut2.S
auto_walk wT1 := run code (jt 1) [98] 0 (cE 1).toCut2.S
auto_walk wT2 := run code (jt 2) [98] 0 (cE 2).toCut2.S
auto_walk wT3 := run code (jt 3) [98] 0 (cE 3).toCut2.S
auto_walk wT4 := run code (jt 4) [98] 0 (cE 4).toCut2.S
auto_walk wT5 := run code (jt 5) [98] 0 (cE 5).toCut2.S

auto_walk wH0 := run code (jt 0) [98] 98 (c0h.toCut2.S.withBound (.var 18) 9)
auto_walk wC0 := run code (jt 0) [98] c0c.i (c0c.toCut2.S.withBound (.var 18) 9)

/-- The exponent `g_pow` gets: element `i` of the exponents' array. -/
theorem rdiH : wH0.S0.reg .rdi = some (.loadx 0 140 (.bin .mul .W64 (.var 18) (.lit 4)) 4) := by decide +kernel
/-- The result stored at element `i` of the results' array. -/
theorem okSlots : slotsOk wC0.S0.mem 0 176 8 8 (.var 18) (.var 21) 9 = true := by decide +kernel
theorem okCall : callOkS 328 104 [(.rax, 21)] c0h c0c wH0.S0 = true := by decide +kernel
theorem okBack : nextOkH (Skel.idσ [19, 20]) c0c c0h wC0.S0 = true := by decide +kernel

end

end X86.Auto.ApEnc
