module

public import X86.Pilot.WitPHWalks328
public meta import X86.Pilot.WitPHWalks328
public meta import X86.Code.F.Prove
public meta import X86.Sym

/-!
# `Witness::prove`'s walks from 336 to 343 with 338 and 343 cuts

`w336c` copies the words' capacity to frame 408 (to 338); `w338` skips `add_scalar` for one segment (to 343) or
calls it with `ps` and `dot`'s value.
-/

namespace X86.Pilot.WitPWalks

open X86.Sym X86.Code.F.Prove X86.Pilot.WitPWalksKit

@[expose] public section

/-- The cuts: `cuts328` with 338 and 343. -/
def cuts336 : List Nat := [10, 162, 250, 280, 281, 308, 317, 328, 332, 333, 338, 343, 357, 423, 509, 520, 525, 549,
  579, 663, 672, 737, 816, 824, 903, 1017, 1030, 1059, 1097, 1124, 1129, 1167, 1192, 1222, 1232, 1313, 1331, 1361,
  1368, 1411, 1454, 1502, 1526, 1566, 1642, 1681, 1723, 1739, 1832, 1850, 1864, 1881, 1979, 2012, 2104, 2175, 2195,
  2400, 2412, 2446, 2459, 2479, 2503, 2645, 2796, 2884, 2925, 2938, 3051, 3163]

sym_walk w336c := run code jumps cuts336 336 SF328

theorem w336c_ok : (keeps w336c.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w336c.S0.reg .rsp == some (.ptr 0 32) && w336c.S0.reg .r15 == some (.ptr 0 8256) &&
    loadSym w336c.S0.mem 0 440 8 == .load 0 8256 8 && writesWithin w336c.S0 [(0, 440, 448)] &&
    w336c.S0.regions == [87936]) = true := by
  decide +kernel

sym_walk w338 := run code jumps cuts336 338 SF328

/-- Leaf 0 (one segment, frame 136 below 2): to 343, nothing written. -/
theorem w338_ok0 : (keeps w338.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w338.S0.reg .rsp == some (.ptr 0 32) && w338.S0.reg .r15 == some (.ptr 0 8256) && writesWithin w338.S0 [] &&
    w338.S0.regions == [87936]) = true := by
  decide +kernel

/-- Leaf 1: `add_scalar(ps, dot)` (frame 80 in RDI, RAX in RSI), back at 343. -/
theorem w338_ok1 : (keeps w338.S1 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w338.S1.reg .rsi == some (.reg .rax) && w338.S1.reg .rdi == some (.load 0 112 8) &&
    w338.S1.reg .rsp == some (.ptr 0 24) && w338.S1.reg .r15 == some (.ptr 0 8256) &&
    loadSym w338.S1.mem 0 24 8 == .retAddr && writesWithin w338.S1 [(0, 24, 32)] &&
    w338.S1.regions == [87936]) = true := by
  decide +kernel

end

end X86.Pilot.WitPWalks
