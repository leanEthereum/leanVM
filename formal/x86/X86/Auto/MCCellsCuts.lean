module

public import X86.Auto.Cuts
public import X86.Auto.PoolNA
public import X86.Code.F.Stable_parallel_map_collect_a8689864
public import X86.Code.Loc.Stable_parallel_map_collect_a8689864
public meta import X86.Code.F.Stable_parallel_map_collect_a8689864
public meta import X86.Code.Loc.Stable_parallel_map_collect_a8689864
public meta import X86.Sym
public meta import X86.Auto.Cuts
public meta import X86.Auto.PoolNA

/-! # `map_collect` (`Stable_parallel_map_collect_a8689864`), no allocation: the skeleton (`PoolNA.lean`'s shape) -/

namespace X86.Auto.MCCells

open X86 X86.Sym X86.Cfg X86.Code.F.Stable_parallel_map_collect_a8689864

@[expose] public section

auto_cut cE := entryCut code jumps 64 [(5, 24), (3, 32)] []

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 64
  entry := cE
  named := MCW.named
  regions := [(5, 24), (3, 32)]
  dirty := [(1, 0, 24)]
  cuts := [.call 0 []]

auto_cuts [cD] := sk

end

end X86.Auto.MCCells
