module

public import X86.Pilot.WitPWalksKit
public import X86.Code.F.Prove
public meta import X86.Code.F.Prove
public meta import X86.Sym

/-!
# `Witness::prove`'s walks from 219 to 265 with 240, 259 and 266 cuts

The word weights' copy split so each walk writes either the frame or one block: `w219c` (to `malloc`, or 259 when
`slot_weights` is empty), `w236c` (the null check, the first entry's copy, to 240), `w240` (the block at frame 128,
to the loop's head 250 or to 259), `w250c` (one entry, back to 250 or to 259), `w259` (`free(slot_weights)`, or 266
when its capacity is zero).
-/

namespace X86.Pilot.WitPWalks

open X86.Sym X86.Code.F.Prove X86.Pilot.WitPWalksKit

@[expose] public section

/-- The cuts: walkgen's, with 240, 259 and 266. -/
def cuts219 : List Nat := [10, 162, 240, 250, 259, 266, 308, 357, 423, 509, 520, 525, 549, 579, 663, 672, 737, 816,
  824, 903, 1017, 1030, 1059, 1097, 1124, 1129, 1167, 1192, 1222, 1232, 1313, 1331, 1361, 1368, 1411, 1454, 1502,
  1526, 1566, 1642, 1681, 1723, 1739, 1832, 1850, 1864, 1881, 1979, 2012, 2104, 2175, 2195, 2400, 2412, 2446, 2459,
  2479, 2503, 2645, 2796, 2884, 2925, 2938, 3051, 3163]

/-- The frame alone. -/
def S219c : SState := (init [87936] [(.rsp, .ptr 0 32)]).withAlign 0 5
sym_walk w219c := run code jumps cuts219 219 S219c

theorem w219c_ok : (keeps w219c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11] &&
    w219c.S0.reg .rdi == some (.bin .shl .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .sub .W64 (.load 0 8272 8)
      (.lit 1)) (.lit 6)) (.lit 1)) (.lit 4)) && w219c.S0.reg .rsp == some (.ptr 0 24) &&
    w219c.S0.reg .r12 == some (.load 0 8272 8) &&
    w219c.S0.reg .r13 == some (.bin .add .W64 (.bin .shr .W64 (.bin .sub .W64 (.load 0 8272 8) (.lit 1)) (.lit 6))
      (.lit 1)) && w219c.S0.reg .r14 == some (.lit 576460752303423488) &&
    w219c.S0.reg .r15 == some (.load 0 8264 8) && loadSym w219c.S0.mem 0 24 8 == .retAddr &&
    writesWithin w219c.S0 [(0, 24, 32)] && w219c.S0.regions == [87936]) = true := by
  decide +kernel

/-- Region 1 `slot_weights`' first entry (R15), region 2 the new block's (RAX). -/
def S236c : SState := (((init [87936, 16, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r15) 1
  0).withAlias (.reg .rax) 2 0
sym_walk w236c := run code jumps cuts219 236 S236c

theorem w236c_ok : (keeps w236c.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15] && w236c.S1.reg .rsp == some (.ptr 0 32) && loadSym w236c.S1.mem 2 0 8 == .load 1 0 8 &&
    loadSym w236c.S1.mem 2 8 8 == .load 1 8 8 && writesWithin w236c.S1 [(2, 0, 16)] &&
    w236c.S1.regions == [87936, 16, 16]) = true := by
  decide +kernel

/-- The frame alone. -/
def S240 : SState := (init [87936] [(.rsp, .ptr 0 32)]).withAlign 0 5
sym_walk w240 := run code jumps cuts219 240 S240

theorem w240_ok0 : (keeps w240.S0 [.rax, .rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w240.S0.reg .rdx == some (.lit 1) && w240.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w240.S0.mem 0 160 8 == .reg .rax && writesWithin w240.S0 [(0, 160, 168)] &&
    w240.S0.regions == [87936]) = true := by
  decide +kernel

theorem w240_ok1 : (keeps w240.S1 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w240.S1.reg .rax == some (.bin .add .W64 (.lit 24) (.reg .rax)) &&
    w240.S1.reg .rcx == some (.bin .add .W64 (.reg .r15) (.lit 1032)) && w240.S1.reg .rdx == some (.lit 1) &&
    w240.S1.reg .rsp == some (.ptr 0 32) &&
    w240.S1.reg .r12 == some (.bin .add .W64 (.lit 18446744073709551600) (.bin .shl .W64 (.reg .r12) (.lit 4))) &&
    loadSym w240.S1.mem 0 160 8 == .reg .rax && writesWithin w240.S1 [(0, 160, 168)] &&
    w240.S1.regions == [87936]) = true := by
  decide +kernel

/-- Region 1 `slot_weights`' entry (RCX at its 8), region 2 the new block's (RAX at its 8). -/
def S250c : SState := (((init [87936, 16, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rcx) 1
  8).withAlias (.reg .rax) 2 8
sym_walk w250c := run code jumps cuts219 250 S250c

theorem w250c_ok : (keeps w250c.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w250c.S0.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    w250c.S0.reg .rcx == some (.bin .add .W64 (.lit 1024) (.reg .rcx)) &&
    w250c.S0.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && w250c.S0.reg .rsp == some (.ptr 0 32) &&
    w250c.S0.reg .r12 == some (.bin .add .W64 (.lit 18446744073709550592) (.reg .r12)) &&
    loadSym w250c.S0.mem 2 0 8 == .load 1 0 8 && loadSym w250c.S0.mem 2 8 8 == .load 1 8 8 &&
    writesWithin w250c.S0 [(2, 0, 16)] && w250c.S0.regions == [87936, 16, 16]) = true := by
  decide +kernel

/-- The frame alone. -/
def S259 : SState := (init [87936] [(.rsp, .ptr 0 32)]).withAlign 0 5
sym_walk w259 := run code jumps cuts219 259 S259

theorem w259_ok : (keeps w259.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w259.S1.reg .rdi == some (.reg .r15) && w259.S1.reg .rsp == some (.ptr 0 24) &&
    w259.S1.reg .r12 == some (.reg .rdx) && loadSym w259.S1.mem 0 24 8 == .retAddr &&
    writesWithin w259.S1 [(0, 24, 32)] && w259.S1.regions == [87936]) = true := by
  decide +kernel

end

end X86.Pilot.WitPWalks
