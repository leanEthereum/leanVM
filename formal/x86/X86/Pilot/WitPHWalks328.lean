module

public import X86.Pilot.WitPHWalks324
public meta import X86.Code.F.Prove
public meta import X86.Sym

/-!
# `Witness::prove`'s walks from 328 to 336 with 332 and 333 cuts

`dot`'s call split so each walk writes one frame word or the return address: `w328c` (the words' pointer to 400),
`w332` (their length to 528), `w333` (to `dot`).
-/

namespace X86.Pilot.WitPWalks

open X86.Sym X86.Code.F.Prove X86.Pilot.WitPWalksKit

@[expose] public section

/-- The cuts: `cuts324` with 332 and 333. -/
def cuts328 : List Nat := [10, 162, 250, 280, 281, 308, 317, 328, 332, 333, 357, 423, 509, 520, 525, 549, 579, 663,
  672, 737, 816, 824, 903, 1017, 1030, 1059, 1097, 1124, 1129, 1167, 1192, 1222, 1232, 1313, 1331, 1361, 1368, 1411,
  1454, 1502, 1526, 1566, 1642, 1681, 1723, 1739, 1832, 1850, 1864, 1881, 1979, 2012, 2104, 2175, 2195, 2400, 2412,
  2446, 2459, 2479, 2503, 2645, 2796, 2884, 2925, 2938, 3051, 3163]

/-- The frame, R15 its 8256. -/
def SF328 : SState := (init [87936] [(.r15, .ptr 0 8256), (.rsp, .ptr 0 32)]).withAlign 0 5
sym_walk w328c := run code jumps cuts328 328 SF328

theorem w328c_ok : (keeps w328c.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w328c.S0.reg .rdi == some (.load 0 8264 8) && w328c.S0.reg .rsi == some (.load 0 8272 8) &&
    w328c.S0.reg .rsp == some (.ptr 0 32) && w328c.S0.reg .r15 == some (.ptr 0 8256) &&
    loadSym w328c.S0.mem 0 432 8 == .load 0 8264 8 && writesWithin w328c.S0 [(0, 432, 440)] &&
    w328c.S0.regions == [87936]) = true := by
  decide +kernel

sym_walk w332 := run code jumps cuts328 332 SF328

theorem w332_ok : (keeps w332.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w332.S0.reg .rsp == some (.ptr 0 32) && w332.S0.reg .r15 == some (.ptr 0 8256) &&
    loadSym w332.S0.mem 0 560 8 == .reg .rsi && writesWithin w332.S0 [(0, 560, 568)] &&
    w332.S0.regions == [87936]) = true := by
  decide +kernel

sym_walk w333 := run code jumps cuts328 333 SF328

theorem w333_ok : (keeps w333.S0 [.rax, .rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w333.S0.reg .rdx == some (.load 0 160 8) && w333.S0.reg .rcx == some (.load 0 456 8) &&
    w333.S0.reg .rsp == some (.ptr 0 24) && w333.S0.reg .r15 == some (.ptr 0 8256) &&
    loadSym w333.S0.mem 0 24 8 == .retAddr && writesWithin w333.S0 [(0, 24, 32)] &&
    w333.S0.regions == [87936]) = true := by
  decide +kernel

end

end X86.Pilot.WitPWalks
