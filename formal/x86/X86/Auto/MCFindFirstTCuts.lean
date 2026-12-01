module

public import X86.Auto.Cuts
public import X86.Auto.PoolWrap
public import X86.Code.F.Stable_parallel_map_collect_0e1715cd
public import X86.Code.Loc.Stable_parallel_map_collect_0e1715cd
public meta import X86.Code.F.Stable_parallel_map_collect_0e1715cd
public meta import X86.Code.Loc.Stable_parallel_map_collect_0e1715cd
public meta import X86.Sym
public meta import X86.Auto.Cuts
public meta import X86.Auto.PoolWrap

/-! # `map_collect` (`Stable_parallel_map_collect_0e1715cd`): the skeleton (`PoolWrap.lean`'s shape) -/

namespace X86.Auto.MCFindFirstT

open X86 X86.Sym X86.Cfg X86.Code.F.Stable_parallel_map_collect_0e1715cd

@[expose] public section

auto_cut cE := entryCut code jumps 80 [(5, 24), (3, 32)] []

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 80
  entry := cE
  named := MCW.named
  regions := [(5, 24), (3, 32)]
  dirty := [(1, 0, 24)]
  cuts := [.callRet (callAt code locFiles locs MCW.rustAllocL) [(.rax, 19)] (some [MCW.blk 16]), .heapDrop 1,
    .call 2 []]

auto_cuts [cA, cB, cD] := sk

end

end X86.Auto.MCFindFirstT
