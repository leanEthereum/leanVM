module

public import X86.Auto.LSizesCuts
public import X86.Auto.RulesK
public meta import X86.Auto.LSizesCuts
public meta import X86.Sym

/-!
# `verifier::layout::sizes`: the walks and the carves

The entry reads both label regions (`vmovups` of `TABLE_LOG_FLOORS` into the frame). The heights' loop body runs from
`heights[i]` carved beside `rows[i]` (`carveOkD`, two heap ranges) to the back edge or the exit.
-/

namespace X86.Auto.LSizes

open X86 X86.Sym X86.Cfg X86.Code.F.Layout_sizes_dc7c4f73

@[expose] public section

auto_walk wE := run code jumps sk.stops 0 (sk.startS cE)
auto_walk w2 := run code jumps sk.stops c2.i (sk.startS c2)
auto_walk w3 := run code jumps sk.stops c3.i (sk.startS c3)
auto_walk w6 := run code jumps sk.stops c6.i (sk.startS c6)

theorem eCarveRows : carveOk c4 c5 30 8 0 (.bin .add .W64 (.var 23) (.bin .mul .W64 (.var 29) (.lit 8))) = true := by
  decide +kernel
theorem eCarveHeights :
    carveOkD c5 c6 31 8 1 (.bin .add .W64 (.var 28) (.bin .mul .W64 (.var 29) (.lit 8))) = true := by
  decide +kernel

end

end X86.Auto.LSizes
