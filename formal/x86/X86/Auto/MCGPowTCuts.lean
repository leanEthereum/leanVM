module

public import X86.Auto.Cuts
public import X86.Auto.PoolWrap
public import X86.Code.F.Stable_parallel_map_collect_b9b798d7
public import X86.Code.Loc.Stable_parallel_map_collect_b9b798d7
public meta import X86.Code.F.Stable_parallel_map_collect_b9b798d7
public meta import X86.Code.Loc.Stable_parallel_map_collect_b9b798d7
public meta import X86.Sym
public meta import X86.Auto.Cuts
public meta import X86.Auto.PoolWrap

/-! # `map_collect` (`Stable_parallel_map_collect_b9b798d7`): the skeleton (`PoolWrap.lean`'s shape) -/

namespace X86.Auto.MCGPowT

open X86 X86.Sym X86.Cfg X86.Code.F.Stable_parallel_map_collect_b9b798d7

@[expose] public section

def zL : Nat := labelAt code ".LStable_parallel_map_collect_b9b798d7_1"

auto_cut cE := entryCut code jumps 32 [(5, 24)] [zL]

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 32
  entry := cE
  named := MCW.named
  regions := [(5, 24)]
  dirty := [(1, 0, 24)]
  cuts := [.callRet (callAt code locFiles locs "malloc") [(.rax, 19)] (some [MCW.blk 8]), .heapDrop 1,
    .call 2 [], .stop zL]

auto_cuts [cA, cB, cD, cZ] := sk

end

end X86.Auto.MCGPowT
