module

public import X86.Auto.Cuts
public import X86.Code.F.Multilinear_eq_table_522dbc3e
public import X86.Code.Loc.Multilinear_eq_table_522dbc3e
public import X86.Code.F.Multilinear_eq_table_serial_5b3c2f89
public import X86.Code.F.Stable_parallel_map_collect_3911ab6d
public meta import X86.Code.F.Multilinear_eq_table_522dbc3e
public meta import X86.Code.Loc.Multilinear_eq_table_522dbc3e
public meta import X86.Code.F.Multilinear_eq_table_serial_5b3c2f89
public meta import X86.Code.F.Stable_parallel_map_collect_3911ab6d
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `multilinear::eq_table` (`Multilinear_eq_table_522dbc3e`): the skeleton

Named values: `n` (18, RDX) and `r` (19, RSI). The frame: five pushes, 48 bytes (`low`'s header at frame offset 8,
`high`'s at 32), the callees' return address. The caller's output header stays a region (1). Cuts: back from
`eq_table_serial`, from the recursive call, from `map_collect`, the join before `low`'s drop (`.stop`, where
`high`'s free returns), back from `low`'s free.
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Code.F.Multilinear_eq_table_522dbc3e

@[expose] public section

/-- The join before `low`'s drop. -/
def sL : Nat := labelAt code ".LMultilinear_eq_table_522dbc3e_3"

def named : List (Nat × Sym) := [(18, .var 3), (19, .var 4)]

auto_cut cE := entryCut code jumps 96 [(5, 24)] [sL]

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 96
  entry := cE
  named := named
  regions := [(5, 24)]
  dirty := [(0, 8, 56), (1, 0, 24)]
  cuts := [.callRet (callAt code locFiles locs X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.sym) [],
    .callRet (callAt code locFiles locs sym) [],
    .callRet (callAt code locFiles locs X86.Code.F.Stable_parallel_map_collect_3911ab6d.sym) [],
    .stop sL,
    .callRet (callAt code locFiles locs "free" (nth := 1)) []]

auto_cuts [cA, cB, cC, cS, cF] := sk

end

end X86.Auto.ETab
