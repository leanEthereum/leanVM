module

public import X86.Pilot.WitPHWalks265
public meta import X86.Code.F.Prove
public meta import X86.Sym

/-!
# `Witness::prove`'s walk from 324 with 328 a cut

`w324c`: `free(slices)`, or 328 when there is no chunk (so the walk reaches one call).
-/

namespace X86.Pilot.WitPWalks

open X86.Sym X86.Code.F.Prove X86.Pilot.WitPWalksKit

@[expose] public section

/-- The cuts: `cuts265` with 328. -/
def cuts324 : List Nat := [10, 162, 250, 280, 281, 308, 317, 328, 357, 423, 509, 520, 525, 549, 579, 663, 672, 737,
  816, 824, 903, 1017, 1030, 1059, 1097, 1124, 1129, 1167, 1192, 1222, 1232, 1313, 1331, 1361, 1368, 1411, 1454, 1502,
  1526, 1566, 1642, 1681, 1723, 1739, 1832, 1850, 1864, 1881, 1979, 2012, 2104, 2175, 2195, 2400, 2412, 2446, 2459,
  2479, 2503, 2645, 2796, 2884, 2925, 2938, 3051, 3163]

/-- The frame, R15 its 8256. -/
def S324c : SState := (init [87936] [(.r15, .ptr 0 8256), (.rsp, .ptr 0 32)]).withAlign 0 5
sym_walk w324c := run code jumps cuts324 324 S324c

theorem w324c_ok : (keeps w324c.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w324c.S1.reg .rdi == some (.reg .r13) && w324c.S1.reg .rsp == some (.ptr 0 24) &&
    w324c.S1.reg .r15 == some (.ptr 0 8256) && loadSym w324c.S1.mem 0 24 8 == .retAddr &&
    writesWithin w324c.S1 [(0, 24, 32)] && w324c.S1.regions == [87936]) = true := by
  decide +kernel

end

end X86.Pilot.WitPWalks
