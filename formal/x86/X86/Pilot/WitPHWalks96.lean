module

public import X86.Pilot.WitPWalks01
public import X86.Cfg.Tac2Kit
public meta import X86.Code.F.Prove
public meta import X86.Sym

/-!
# `Witness::prove`'s walk from 96 with 119 a cut

`w96` reaches both `free` (118) and, when `mu`'s capacity is zero, `concat` (149): two return addresses. `w96c`
stops at 119 instead, so it reaches `free` only. Its leaves: the `ud2` (S0), the stop at 119 (S1), `free` (S2).
-/

namespace X86.Pilot.WitPWalks

open X86.Sym X86.Code.F.Prove X86.Pilot.WitPWalksKit X86.Cfg

@[expose] public section

/-- `w96`'s initial state. -/
def S96c : SState := ((init [87936, 256] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 33896 8) 1 0
sym_walk w96c := run code jumps [10, 119, 162, 250, 308, 357, 423, 509, 520, 525, 549, 579, 663, 672, 737, 816, 824,
    903, 1017, 1030, 1059, 1097, 1124, 1129, 1167, 1192, 1222, 1232, 1313, 1331, 1361, 1368, 1411, 1454, 1502, 1526,
    1566, 1642, 1681, 1723, 1739, 1832, 1850, 1864, 1881, 1979, 2012, 2104, 2175, 2195, 2400, 2412, 2446, 2459, 2479,
    2503, 2645, 2796, 2884, 2925, 2938, 3051, 3163] 96 S96c

/-- `mu`'s sixteen elements as region 0's words from 8256. -/
def muTbl : List (Nat × Sym) := (List.range 32).map fun j => (8256 + 8 * j, .load 1 (8 * j) 8)

/-- The frame words a head cut keeps, region 0's offsets: `seg_log`, `64 - slot_log`, the arguments, the
challenges' headers, `lanes`' header. -/
def keep96 : List Nat := [64, 584, 112, 368, 216, 168, 192, 240, 224, 816, 824, 832, 840, 848, 856, 3072, 3080, 3088]

theorem w96c_keep : symsAt w96c.S2 0 87936 (keep96.map fun x => (x, .load 0 x 8)) = true := by
  decide +kernel

theorem w96c_ok : (csOk w96c.S2 && keeps w96c.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w96c.S2.reg .rdi == some (.load 0 33896 8) && w96c.S2.reg .rsp == some (.ptr 0 24) &&
    loadSym w96c.S2.mem 0 24 8 == .retAddr && symsAt w96c.S2 0 87936 muTbl &&
    writesWithin w96c.S2 [(0, 24, 32), (0, 8256, 8512)] && w96c.S2.regions == [87936, 256]) = true := by
  decide +kernel

end

end X86.Pilot.WitPWalks
