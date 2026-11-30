module

public import X86.Pilot.WitPWalksKit
public import X86.Code.F.Prove
public meta import X86.Code.F.Prove
public meta import X86.Sym

/-!
# `Witness::prove`'s walks from 265 to 324 with 280, 281 and 317 cuts

The chunks' slices split so each walk writes one frame word, the return address or one slice: `w265c` (the count
check, frame 416), `w280` (frame 120), `w281` (to `malloc`; the empty case to 308 or 317), `w287c` (the null check,
frame 424, to the loop's head 308), `w308c` (one slice, back to 308 or to 317), `w317` (to `eq_sums`).
-/

namespace X86.Pilot.WitPWalks

open X86.Sym X86.Code.F.Prove X86.Pilot.WitPWalksKit

@[expose] public section

/-- The cuts: walkgen's, with 280, 281 and 317. -/
def cuts265 : List Nat := [10, 162, 250, 280, 281, 308, 317, 357, 423, 509, 520, 525, 549, 579, 663, 672, 737, 816,
  824, 903, 1017, 1030, 1059, 1097, 1124, 1129, 1167, 1192, 1222, 1232, 1313, 1331, 1361, 1368, 1411, 1454, 1502,
  1526, 1566, 1642, 1681, 1723, 1739, 1832, 1850, 1864, 1881, 1979, 2012, 2104, 2175, 2195, 2400, 2412, 2446, 2459,
  2479, 2503, 2645, 2796, 2884, 2925, 2938, 3051, 3163]

/-- The frame alone. -/
def SF265 : SState := (init [87936] [(.rsp, .ptr 0 32)]).withAlign 0 5
sym_walk w265c := run code jumps cuts265 265 SF265

theorem w265c_ok : (keeps w265c.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w265c.S0.reg .rax == some (.bin .add .W64 (.reg .r14) (.lit 18446744073709551615)) &&
    w265c.S0.reg .rcx == some (.bin .shl .W64 (.lit 1) (.reg .rbx)) && w265c.S0.reg .rdx == some (.reg .r12) &&
    w265c.S0.reg .rsp == some (.ptr 0 32) &&
    w265c.S0.reg .r12 == some (.bin .shr .W64 (.bin .and .W64 (.un .neg .W64 (.bin .shl .W64 (.lit 1) (.reg .rbx)))
      (.load 0 224 8)) (.reg .rbx)) &&
    w265c.S0.reg .r15 == some (.bin .and .W64 (.un .neg .W64 (.bin .shl .W64 (.lit 1) (.reg .rbx)))
      (.load 0 224 8)) &&
    loadSym w265c.S0.mem 0 448 8 == .reg .r13 && writesWithin w265c.S0 [(0, 448, 456)] &&
    w265c.S0.regions == [87936]) = true := by
  decide +kernel

sym_walk w280 := run code jumps cuts265 280 SF265

theorem w280_ok : (keeps w280.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
    .r15] && w280.S0.reg .rsp == some (.ptr 0 32) && loadSym w280.S0.mem 0 152 8 == .reg .rcx &&
    writesWithin w280.S0 [(0, 152, 160)] && w280.S0.regions == [87936]) = true := by
  decide +kernel

sym_walk w281 := run code jumps cuts265 281 SF265

theorem w281_ok : (keeps w281.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w281.S2.reg .rdi == some (.bin .shl .W64 (.reg .r12) (.lit 4)) && w281.S2.reg .rsp == some (.ptr 0 24) &&
    w281.S2.reg .r14 == some (.reg .rdx) && loadSym w281.S2.mem 0 24 8 == .retAddr &&
    writesWithin w281.S2 [(0, 24, 32)] && w281.S2.regions == [87936]) = true := by
  decide +kernel

sym_walk w287c := run code jumps cuts265 287 SF265

theorem w287c_ok : (keeps w287c.S1 [.rsi, .rdi, .rbp, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w287c.S1.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 8)) && w287c.S1.reg .rbx == some (.load 0 152 8) &&
    w287c.S1.reg .rcx == some (.bin .mul .W64 (.load 0 152 8) (.lit 8)) &&
    w287c.S1.reg .rdx == some (.load 0 240 8) && w287c.S1.reg .rsp == some (.ptr 0 32) &&
    w287c.S1.reg .r8 == some (.lit 0) && w287c.S1.reg .r13 == some (.reg .rax) &&
    loadSym w287c.S1.mem 0 456 8 == .reg .r14 && writesWithin w287c.S1 [(0, 456, 464)] &&
    w287c.S1.regions == [87936]) = true := by
  decide +kernel

/-- Region 1 the slice (RAX at its 8). -/
def S308c : SState := ((init [87936, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rax) 1 8
sym_walk w308c := run code jumps cuts265 308 S308c

theorem w308c_ok : (keeps w308c.S0 [.rbx, .rcx, .rsi, .rdi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w308c.S0.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    w308c.S0.reg .rdx == some (.bin .add .W64 (.reg .rcx) (.reg .rdx)) && w308c.S0.reg .rsp == some (.ptr 0 32) &&
    w308c.S0.reg .r8 == some (.bin .add .W64 (.reg .r8) (.lit 1)) &&
    w308c.S0.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.reg .rbx)) &&
    loadSym w308c.S0.mem 1 0 8 == .reg .rdx && loadSym w308c.S0.mem 1 8 8 == .reg .rbx &&
    writesWithin w308c.S0 [(1, 0, 16)] && w308c.S0.regions == [87936, 16]) = true := by
  decide +kernel

/-- Region 1 the saved RBP, the return address and the stack argument (RBP). -/
def S317 : SState := ((init [87936, 24] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rbp) 1 0
sym_walk w317 := run code jumps cuts265 317 S317

theorem w317_ok : (keeps w317.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w317.S0.reg .rcx == some (.reg .r13) && w317.S0.reg .rdx == some (.load 1 16 8) &&
    w317.S0.reg .rsi == some (.load 0 192 8) && w317.S0.reg .rdi == some (.ptr 0 8256) &&
    w317.S0.reg .rsp == some (.ptr 0 24) && w317.S0.reg .r15 == some (.ptr 0 8256) &&
    loadSym w317.S0.mem 0 24 8 == .retAddr && writesWithin w317.S0 [(0, 24, 32)] &&
    w317.S0.regions == [87936, 24]) = true := by
  decide +kernel

end

end X86.Pilot.WitPWalks
