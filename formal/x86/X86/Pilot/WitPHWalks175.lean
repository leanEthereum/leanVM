module

public import X86.Pilot.WitPHWalks96
public meta import X86.Code.F.Prove
public meta import X86.Sym

/-!
# `Witness::prove`'s walks from 175 and 177 with 177 and 209 cuts

`w175s`: the weight's store (175 to 177). `w177` (177 to the loop's head 162, to 209 when `lanes`' capacity is
zero, or to `free(lanes)` past the claim's assembly at frame 1440). Leaves of `w177`: the loop (S0), the stop at 209
(S1), `free` (S2).
-/

namespace X86.Pilot.WitPWalks

open X86.Sym X86.Code.F.Prove X86.Pilot.WitPWalksKit X86.Cfg

@[expose] public section

/-- `w175s`'s initial state: region 1 the weight's 16 bytes (R15 at its 8). -/
def S175s : SState := ((init [87936, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r15) 1 8
sym_walk w175s := run code jumps [10, 162, 177, 209, 250, 308, 357, 423, 509, 520, 525, 549, 579, 663, 672, 737, 816,
    824, 903, 1017, 1030, 1059, 1097, 1124, 1129, 1167, 1192, 1222, 1232, 1313, 1331, 1361, 1368, 1411, 1454, 1502,
    1526, 1566, 1642, 1681, 1723, 1739, 1832, 1850, 1864, 1881, 1979, 2012, 2104, 2175, 2195, 2400, 2412, 2446, 2459,
    2479, 2503, 2645, 2796, 2884, 2925, 2938, 3051, 3163] 175 S175s

theorem w175s_ok : (keeps w175s.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15] && w175s.S0.reg .rsp == some (.ptr 0 32) && loadSym w175s.S0.mem 1 8 8 == .reg .rdx &&
    loadSym w175s.S0.mem 1 0 8 == .reg .rax &&
    writesWithin w175s.S0 [(1, 0, 16)] && w175s.S0.regions == [87936, 16]) = true := by
  decide +kernel

/-- `w177`'s initial state. -/
def S177 : SState := (init [87936] [(.rsp, .ptr 0 32)]).withAlign 0 5
sym_walk w177 := run code jumps [10, 162, 177, 209, 250, 308, 357, 423, 509, 520, 525, 549, 579, 663, 672, 737, 816,
    824, 903, 1017, 1030, 1059, 1097, 1124, 1129, 1167, 1192, 1222, 1232, 1313, 1331, 1361, 1368, 1411, 1454, 1502,
    1526, 1566, 1642, 1681, 1723, 1739, 1832, 1850, 1864, 1881, 1979, 2012, 2104, 2175, 2195, 2400, 2412, 2446, 2459,
    2479, 2503, 2645, 2796, 2884, 2925, 2938, 3051, 3163] 177 S177

theorem w177_ok0 : (keeps w177.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14] && w177.S0.reg .rsp == some (.ptr 0 32) && w177.S0.reg .r15 == some (.bin .add .W64 (.lit 16) (.reg .r15)) &&
    writesWithin w177.S0 [] && w177.S0.regions == [87936]) = true := by
  decide +kernel

/-- The claim's words at region 0's 1472: the point's header (from 59488), the weights' (1600, the block at 56,
1600), `mu` (from 33888). -/
def clTbl : List (Nat × Sym) :=
  [(1472, .load 0 59488 8), (1480, .load 0 59496 8), (1488, .load 0 59504 8), (1496, .lit 1600),
    (1504, .load 0 56 8), (1512, .lit 1600)] ++ (List.range 32).map fun j => (1520 + 8 * j, .load 0 (33888 + 8 * j) 8)

/-- The frame words the claim's assembly keeps (region 0's offsets): `keep96`, the block's pointer, the result and
`n_log - 4`. -/
def keep177 : List Nat := keep96 ++ [56, 568, 576]

theorem w177_keep : symsAt w177.S2 0 87936 (keep177.map fun x => (x, .load 0 x 8)) = true := by
  decide +kernel

theorem w177_ok2 : (keeps w177.S2 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w177.S2.reg .rdi == some (.reg .r12) && w177.S2.reg .rsp == some (.ptr 0 24) &&
    loadSym w177.S2.mem 0 24 8 == .retAddr && symsAt w177.S2 0 87936 clTbl &&
    writesWithin w177.S2 [(0, 24, 32), (0, 1472, 1776)] && w177.S2.regions == [87936]) = true := by
  decide +kernel

end

end X86.Pilot.WitPWalks
