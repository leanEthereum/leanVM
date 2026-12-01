module

public import X86.Cfg.PoolSegDKit
public import X86.Auto.Cmd
public import X86.Code.F.Stable_parallel_dispatch_b14088d6
public meta import X86.Cfg.PoolSegDKit
public meta import X86.Auto.Cmd
public meta import X86.Code.F.Stable_parallel_dispatch_b14088d6
public meta import X86.Sym

/-!
# The dispatcher's segments: the walks

`wD<i>` is the checked walk from directive `i` (`runC okD code jumps cutsD i (dS L)`), the literal registers `L`
those the segment's hypotheses fix.
-/

namespace X86.Conc.Rel

open X86 X86.Sym X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

auto_walk wD15 := runC okD code jumps cutsD 15 (dS [])
auto_walk wD198 := runC okD code jumps cutsD 198 (dS [])
auto_walk wD27 := runC okD code jumps cutsD 27 (dS [])
auto_walk wD32 := runC okD code jumps cutsD 32 (dS [])
auto_walk wD35a := runC okD code jumps cutsD 35 (dS [(.rax, 1)])
auto_walk wD35b := runC okD code jumps cutsD 35 (dS [(.rax, 0)])
auto_walk wD44 := runC okD code jumps cutsD 44 (dS [])
auto_walk wD53 := runC okD code jumps cutsD 53 (dS [(.rax, 0)])
auto_walk wD58 := runC okD code jumps cutsD 58 (dS [(.rax, 0)])
auto_walk wD68 := runC okD code jumps cutsD 68 (dS [(.rbp, 0)])
auto_walk wD65 := runC okD code jumps cutsD 65 (dS [(.rax, 0)])
auto_walk wD87 := runC okD code jumps cutsD 87 (dS [])
auto_walk wD95 := runC okD code jumps cutsD 95 (dS [])
auto_walk wD99 := runC okD code jumps cutsD 99 (dS [])
auto_walk wD107 := runC okD code jumps cutsD 107 (dS [])
auto_walk wD109 := runC okD code jumps cutsD 109 (dS [])
auto_walk wD122 := runC okD code jumps cutsD 122 (dS [(.r12, 1)])
auto_walk wD134 := runC okD code jumps cutsD 134 (dS [(.r12, 1)])
auto_walk wD155 := runC okD code jumps cutsD 155 (dS [(.r12, 1)])
auto_walk wD143 := runC okD code jumps cutsD 143 (dS [(.r12, 1)])
auto_walk wD163 := runC okD code jumps cutsD 163 (dS [])
auto_walk wD166 := runC okD code jumps cutsD 166 (dS [])
auto_walk wD179 := runC okD code jumps cutsD 179 (dS [])
auto_walk wD177 := runC okD code jumps cutsD 177 (dS [])
auto_walk wD183 := runC okD code jumps cutsD 183 (dS [(.rbx, 0)])
auto_walk wD185 := runC okD code jumps cutsD 185 (dS [(.rax, 1), (.rbx, 0)])

end

end X86.Conc.Rel
