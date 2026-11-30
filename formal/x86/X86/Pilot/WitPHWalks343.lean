module

public import X86.Pilot.WitPHWalks336
public meta import X86.Pilot.WitPHWalks336
public meta import X86.Code.F.Prove
public meta import X86.Sym

/-!
# `Witness::prove`'s walks from 343 to 423 (the tables, the claim's copy)

Cuts added at 368 (past the zero value's store), 380, 384 (past the closure's), 400, 405, 410 (between the tables'
word copies) and 419, so each walk writes one frame range. The table loop's walks are per turn (`a`, `b`): the
length's cell (RBX) and the header's (R15) are frame pointers.
-/

namespace X86.Pilot.WitPWalks

open X86.Sym X86.Code.F.Prove X86.Pilot.WitPWalksKit

@[expose] public section

/-- The cuts: `cuts336` with 368, 380, 384, 400, 405, 410 and 419. -/
def cuts343 : List Nat := [10, 162, 250, 280, 281, 308, 317, 328, 332, 333, 338, 343, 357, 368, 380, 384, 400, 405,
  410, 419, 423, 509, 520, 525, 549, 579, 663, 672, 737, 816, 824, 903, 1017, 1030, 1059, 1097, 1124, 1129, 1167,
  1192, 1222, 1232, 1313, 1331, 1361, 1368, 1411, 1454, 1502, 1526, 1566, 1642, 1681, 1723, 1739, 1832, 1850, 1864,
  1881, 1979, 2012, 2104, 2175, 2195, 2400, 2412, 2446, 2459, 2479, 2503, 2645, 2796, 2884, 2925, 2938, 3051, 3163]

/-- The frame. -/
def SF343 : SState := (init [87936] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- The frame, RBX the length's cell of turn 0 or 1. -/
def S357a : SState := (init [87936] [(.rbx, .ptr 0 3072), (.rsp, .ptr 0 32)]).withAlign 0 5
def S357b : SState := (init [87936] [(.rbx, .ptr 0 3080), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- The frame, R15 the header's cell of turn 0 or 1, RBP's 24 bytes. -/
def S388a : SState :=
  ((init [87936, 24] [(.r15, .ptr 0 8256), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rbp) 1 0
def S388b : SState :=
  ((init [87936, 24] [(.r15, .ptr 0 8280), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rbp) 1 0

/-- Zero lanes. -/
def zL : VSym := .lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)

sym_walk w343c := run code jumps cuts343 343 SF328

theorem w343c_ok : (keeps w343c.S0 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w343c.S0.reg .rbx == some (.ptr 0 3072) && w343c.S0.reg .rcx == some (.lit 9223372036854775800) &&
    w343c.S0.reg .rdx == some (.lit 1152921504606846975) && w343c.S0.reg .rsp == some (.ptr 0 32) &&
    w343c.S0.reg .r12 == some (.bin .merge .W8 (.reg .r12) (.lit 1)) && w343c.S0.reg .r15 == some (.ptr 0 8256) &&
    loadSym w343c.S0.mem 0 3080 8 == .bin .shr .W64 (.bin .shl .W64 (.bin .mul .W64 (.bin .shr .W64 (.reg .rbx)
      (.lit 9)) (.lit 3200)) (.load 0 64 8)) (.lit 1) &&
    loadSym w343c.S0.mem 0 3072 8 == .bin .shl .W64 (.bin .mul .W64 (.bin .shr .W64 (.reg .rbx) (.lit 9)) (.lit 3200))
      (.load 0 64 8) && writesWithin w343c.S0 [(0, 3072, 3088)] && w343c.S0.regions == [87936] &&
    w343c.S0.vreg .mm0 == some zL) = true := by
  decide +kernel

sym_walk w357a := run code jumps cuts343 357 S357a

theorem w357a_ok : (keeps w357a.S0 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w357a.S0.reg .rbx == some (.ptr 0 3072) && w357a.S0.reg .rsp == some (.ptr 0 32) &&
    w357a.S0.reg .rdi == some (.bin .shl .W64 (.load 0 3072 8) (.lit 4)) &&
    w357a.S0.reg .r14 == some (.load 0 3072 8) &&
    loadSym w357a.S0.mem 0 59496 8 == .vlane (.un .low .W128 (.reg .mm0)) 1 &&
    loadSym w357a.S0.mem 0 59488 8 == .vlane (.un .low .W128 (.reg .mm0)) 0 &&
    writesWithin w357a.S0 [(0, 59488, 59504)] && w357a.S0.regions == [87936]) = true := by
  decide +kernel

sym_walk w357b := run code jumps cuts343 357 S357b

theorem w357b_ok : (keeps w357b.S0 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w357b.S0.reg .rbx == some (.ptr 0 3080) && w357b.S0.reg .rsp == some (.ptr 0 32) &&
    w357b.S0.reg .rdi == some (.bin .shl .W64 (.load 0 3080 8) (.lit 4)) &&
    w357b.S0.reg .r14 == some (.load 0 3080 8) &&
    loadSym w357b.S0.mem 0 59496 8 == .vlane (.un .low .W128 (.reg .mm0)) 1 &&
    loadSym w357b.S0.mem 0 59488 8 == .vlane (.un .low .W128 (.reg .mm0)) 0 &&
    writesWithin w357b.S0 [(0, 59488, 59504)] && w357b.S0.regions == [87936]) = true := by
  decide +kernel

sym_walk w368 := run code jumps cuts343 368 SF343

theorem w368_ok : (keeps w368.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] && w368.S1.reg .rsp == some (.ptr 0 24) && loadSym w368.S1.mem 0 24 8 == .retAddr &&
    writesWithin w368.S1 [(0, 24, 32)] && w368.S1.regions == [87936]) = true := by
  decide +kernel

sym_walk w371c := run code jumps cuts343 371 SF343

theorem w371c_ok : (keeps w371c.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14,
      .r15] && w371c.S1.reg .rsp == some (.ptr 0 32) && w371c.S1.reg .r13 == some (.reg .rax) &&
    loadSym w371c.S1.mem 0 56 8 == .reg .r14 && writesWithin w371c.S1 [(0, 56, 64)] &&
    w371c.S1.regions == [87936]) = true := by
  decide +kernel

sym_walk w380 := run code jumps cuts343 380 SF343

theorem w380_ok : (keeps w380.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w380.S0.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w380.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w380.S0.mem 0 33888 8 == .ptr 0 59488 && loadSym w380.S0.mem 0 33896 8 == .reg .r13 &&
    writesWithin w380.S0 [(0, 33888, 33904)] && w380.S0.regions == [87936]) = true := by
  decide +kernel

sym_walk w384 := run code jumps cuts343 384 SF343

theorem w384_ok : (keeps w384.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w384.S0.reg .rdx == some (.ptr 0 33888) && w384.S0.reg .rdi == some (.reg .r14) &&
    w384.S0.reg .rsp == some (.ptr 0 24) && loadSym w384.S0.mem 0 24 8 == .retAddr &&
    writesWithin w384.S0 [(0, 24, 32)] && w384.S0.regions == [87936]) = true := by
  decide +kernel

theorem w384_rsi : (w384.S0.reg .rsi == some (.un .trunc .W32 (.label lab0))) = true := by
  decide +kernel

sym_walk w388a := run code jumps cuts343 388 S388a

theorem w388a_ok : (keeps w388a.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w388a.S0.reg .rcx == some (.lit 9223372036854775800) && w388a.S0.reg .rdx == some (.lit 1152921504606846975) &&
    w388a.S0.reg .rsp == some (.ptr 0 32) && w388a.S0.reg .r12 == some (.lit 0) &&
    w388a.S0.reg .r15 == some (.ptr 0 8280) && loadSym w388a.S0.mem 0 8256 8 == .load 0 56 8 &&
    loadSym w388a.S0.mem 0 8264 8 == .reg .r13 && loadSym w388a.S0.mem 0 8272 8 == .reg .r14 &&
    writesWithin w388a.S0 [(0, 8256, 8280)] && w388a.S0.regions == [87936, 24] &&
    w388a.S0.vreg .mm0 == some zL) = true := by
  decide +kernel

sym_walk w388b := run code jumps cuts343 388 S388b

theorem w388b_ok : (keeps w388b.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w388b.S0.reg .rsp == some (.ptr 0 32) && loadSym w388b.S0.mem 0 8280 8 == .load 0 56 8 &&
    loadSym w388b.S0.mem 0 8288 8 == .reg .r13 && loadSym w388b.S0.mem 0 8296 8 == .reg .r14 &&
    writesWithin w388b.S0 [(0, 8280, 8304)] && w388b.S0.regions == [87936, 24]) = true := by
  decide +kernel

sym_walk w400 := run code jumps cuts343 400 SF343

theorem w400_ok : (keeps w400.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w400.S0.reg .rsp == some (.ptr 0 32) && w400.S0.reg .r15 == some (.load 0 8256 8) &&
    loadSym w400.S0.mem 0 336 8 == .load 0 8264 8 && loadSym w400.S0.mem 0 328 8 == .load 0 8272 8 &&
    writesWithin w400.S0 [(0, 328, 344)] && w400.S0.regions == [87936]) = true := by
  decide +kernel

sym_walk w405 := run code jumps cuts343 405 SF343

theorem w405_ok : (keeps w405.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w405.S0.reg .rsp == some (.ptr 0 32) && w405.S0.reg .r12 == some (.load 0 8280 8) &&
    loadSym w405.S0.mem 0 400 8 == .load 0 8288 8 && loadSym w405.S0.mem 0 392 8 == .load 0 8296 8 &&
    writesWithin w405.S0 [(0, 392, 408)] && w405.S0.regions == [87936]) = true := by
  decide +kernel

sym_walk w410 := run code jumps cuts343 410 SF343

theorem w410_ok : (keeps w410.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w410.S0.reg .rdi == some (.ptr 0 912) && w410.S0.reg .rsi == some (.ptr 0 1472) &&
    w410.S0.reg .rdx == some (.lit 304) && w410.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w410.S0.mem 0 24 8 == .retAddr && writesWithin w410.S0 [(0, 24, 32)] &&
    w410.S0.regions == [87936]) = true := by
  decide +kernel

sym_walk w414c := run code jumps cuts343 414 SF343

theorem w414c_ok : (keeps w414c.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w414c.S1.reg .rsp == some (.ptr 0 32) && w414c.S1.reg .r14 == some (.load 0 112 8) &&
    loadSym w414c.S1.mem 0 424 8 == .bin .add .W64 (.load 0 112 8) (.lit 24) &&
    writesWithin w414c.S1 [(0, 424, 432)] && w414c.S1.regions == [87936]) = true := by
  decide +kernel

sym_walk w419 := run code jumps cuts343 419 SF343

theorem w419_ok : (keeps w419.S0 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w419.S0.reg .rcx == some (.lit 0) && w419.S0.reg .rdi == some (.ptr 0 592) &&
    w419.S0.reg .rsp == some (.ptr 0 32) && loadSym w419.S0.mem 0 552 8 == .bin .add .W64 (.reg .r14) (.lit 232) &&
    writesWithin w419.S0 [(0, 552, 560)] && w419.S0.regions == [87936]) = true := by
  decide +kernel

end

end X86.Pilot.WitPWalks
