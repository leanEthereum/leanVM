module

public import X86.Pilot.WitPHWalks96
public meta import X86.Code.F.Prove
public meta import X86.Sym

/-!
# `Witness::prove`'s walk from 119 to `concat` (149), its facts decided here

`w119c` is `w119` again, so that its leaf's facts decide in this module.
-/

namespace X86.Pilot.WitPWalks

open X86.Sym X86.Code.F.Prove X86.Pilot.WitPWalksKit X86.Cfg

@[expose] public section

/-- `w119`'s initial state. -/
def S119c : SState := (init [87936] [(.rsp, .ptr 0 32)]).withAlign 0 5
sym_walk w119c := run code jumps [10, 162, 250, 308, 357, 423, 509, 520, 525, 549, 579, 663, 672, 737, 816, 824, 903,
    1017, 1030, 1059, 1097, 1124, 1129, 1167, 1192, 1222, 1232, 1313, 1331, 1361, 1368, 1411, 1454, 1502, 1526, 1566,
    1642, 1681, 1723, 1739, 1832, 1850, 1864, 1881, 1979, 2012, 2104, 2175, 2195, 2400, 2412, 2446, 2459, 2479, 2503,
    2645, 2796, 2884, 2925, 2938, 3051, 3163] 119 S119c

/-- `mu` copied from 8256 to 33888. -/
def mu2Tbl : List (Nat × Sym) := (List.range 32).map fun j => (33888 + 8 * j, .load 0 (8256 + 8 * j) 8)

/-- The words `w119c` writes for `concat` and the cut: the result at 576, `n_log - 4` at 568, the two slices at
8256. -/
def cat119 : List (Nat × Sym) := [(576, .reg .rbx), (568, .bin .add .W64 (.reg .r13) (.lit 18446744073709551612)),
  (8256, .bin .add .W64 (.load 0 192 8) (.lit 64)), (8264, .bin .add .W64 (.reg .r13) (.lit 18446744073709551612)),
  (8272, .reg .r15), (8280, .reg .r12)]

theorem w119c_ok : (csOk w119c.S0 && w119c.S0.reg .rdx == some (.lit 2) && w119c.S0.reg .rsi == some (.ptr 0 8256) &&
    w119c.S0.reg .rdi == some (.ptr 0 59488) && w119c.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w119c.S0.mem 0 24 8 == .retAddr && symsAt w119c.S0 0 87936 (keep96.map fun x => (x, .load 0 x 8)) &&
    symsAt w119c.S0 0 87936 mu2Tbl && symsAt w119c.S0 0 87936 cat119 &&
    writesWithin w119c.S0 [(0, 24, 32), (0, 568, 584), (0, 8256, 8288), (0, 33888, 34144)] &&
    w119c.S0.regions == [87936]) = true := by
  decide +kernel

end

end X86.Pilot.WitPWalks
