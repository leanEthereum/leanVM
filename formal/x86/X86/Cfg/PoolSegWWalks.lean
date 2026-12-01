module

public import X86.Cfg.PoolSegWKit
public import X86.Auto.Cmd
public import X86.Code.F.Stable_parallel_worker_main_b52f9916
public meta import X86.Cfg.PoolSegWKit
public meta import X86.Auto.Cmd
public meta import X86.Code.F.Stable_parallel_worker_main_b52f9916
public meta import X86.Sym

/-!
# The workers' segments: the walks

`wW<i>` is the checked walk from `worker_main`'s directive `i` (`runC (okW code reg) code jumps cutsW i (wS reg L)`),
with the call slot as a region (`reg`) where the segment calls.
-/

namespace X86.Conc.Rel

open X86 X86.Sym X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

auto_walk wW17 := runC (okW code false) code jumps cutsW 17 (wS false [])
auto_walk wW20 := runC (okW code false) code jumps cutsW 20 (wS false [])
auto_walk wW26 := runC (okW code true) code jumps cutsW 26 (wS true [])
auto_walk wW34 := runC (okW code false) code jumps cutsW 34 (wS false [])
auto_walk wW36 := runC (okW code false) code jumps cutsW 36 (wS false [])
auto_walk wW44 := runC (okW code false) code jumps cutsW 44 (wS false [])
auto_walk wW56 := runC (okW code false) code jumps cutsW 56 (wS false [])
auto_walk wW68 := runC (okW code false) code jumps cutsW 68 (wS false [])
auto_walk wW89 := runC (okW code false) code jumps cutsW 89 (wS false [])
auto_walk wW77 := runC (okW code false) code jumps cutsW 77 (wS false [])
auto_walk wW95 := runC (okW code true) code jumps cutsW 95 (wS true [])
auto_walk wW102 := runC (okW code false) code jumps cutsW 102 (wS false [])

end

end X86.Conc.Rel
