module

public import X86.Cfg.PoolSegWWalks
public import X86.Cfg.PoolSegHand
public meta import X86.Cfg.PoolSegWWalks

/-!
# The workers' segments: the boot's last walk

`wW9`: from `worker_main`'s directive 9 (after the `IN_TASK` store) to the first spin load.
-/

namespace X86.Conc.Rel

open X86 X86.Sym X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

auto_walk wW9 := runC (okW code false) code jumps cutsW 9 (wS false [])

end

end X86.Conc.Rel
