module

public import X86.Auto.Cuts
public import X86.Auto.PoolWrap
public import X86.Code.F.Stable_parallel_map_collect_9cd10d81
public import X86.Code.Loc.Stable_parallel_map_collect_9cd10d81
public meta import X86.Code.F.Stable_parallel_map_collect_9cd10d81
public meta import X86.Code.Loc.Stable_parallel_map_collect_9cd10d81
public meta import X86.Sym
public meta import X86.Auto.Cuts
public meta import X86.Auto.PoolWrap

/-! # `map_collect` (`Stable_parallel_map_collect_9cd10d81`): the skeleton (`PoolWrap.lean`'s shape) -/

namespace X86.Auto.MCBuildLeaves

open X86 X86.Sym X86.Cfg X86.Code.F.Stable_parallel_map_collect_9cd10d81

@[expose] public section

def zL : Nat := labelAt code ".LStable_parallel_map_collect_9cd10d81_2"

auto_cut cE := entryCut code jumps 80 [(5, 24), (3, 32)] [zL]

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 80
  entry := cE
  named := MCW.named
  regions := [(5, 24), (3, 32)]
  dirty := [(1, 0, 24)]
  cuts := [.callRet (callAt code locFiles locs MCW.rustAllocL) [(.rax, 19)] (some [MCW.blk 128]), .heapDrop 1,
    .call 2 [], .stop zL]

auto_cuts [cA, cB, cD, cZ] := sk

/-- The entry as `MCW.cE` has it, for the overflow test's trap leaf. -/
def e0 : Cut2H := { toCut2 := Cut2.entry 80 (MCW.rest 32 false) [] [] cE.ret }

trap_conds trapC := run code jumps sk.stops e0.i e0.toCut2.S

end

end X86.Auto.MCBuildLeaves
