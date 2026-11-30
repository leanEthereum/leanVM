module

public import X86.Spec.Kit
public import X86.Code.F.New_call_35
public meta import X86.Code.F.New_call_35
public meta import X86.Sym
public import X86.Pilot.NC35BodyWalks
public meta import X86.Pilot.NC35BodyWalks
public import X86.Pilot.NC35Body

/-!
# `Terms::project`'s pool task (`New_call_35`): the `h` loop's turn's walks

Cut at the turn's cuts (`NC35TurnDefs`) and its inner loops' heads. Region 0 is the frame from 32 below RSP (5920
bytes), so RSP-relative `n` is region offset `n + 32`; regions at labels hold `transpose_bits`' constants.
-/

namespace X86.Pilot.NC35TurnWalks

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35BodyWalks X86.Pilot.NC35Body

@[expose] public section

def tcuts : List Nat := [134, 165, 212, 234, 238, 251, 262, 284, 297, 315, 349, 457, 471, 493, 511, 542, 547, 592, 600]

/-- From 262: the constants (1 to 4), `Terms` (5). -/
def S262 : SState := ((init [5920, 16, 16, 8, 8, 72] [(.rsp, .ptr 0 32)] [(k4L, 1), (k5L, 2), (k6L, 3),
  (k7L, 4)]).withAlign 0 5).withAlias (.load 0 48 8) 5 0
/-- From 457: `Terms` (1). -/
def S457 : SState := ((init [5920, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 48 8) 1 0

/-- The equality loop's head: the frame's first 80 bytes (0), `last`'s and `words`' word `rcx` (1, 600 past
`RSP + 8 rcx`). -/
def S238 : SState := ((init [80, 592] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias
  (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.reg .rcx) (.lit 8))) 1 (-600)

sym_walk w592 := run code jumps tcuts 592 SF
sym_walk w234 := run code jumps tcuts 234 SF
sym_walk w238 := run code jumps tcuts 238 S238
sym_walk w251 := run code jumps tcuts 251 SF
sym_walk w255 := run code jumps tcuts 255 SF
sym_walk w259 := run code jumps tcuts 259 SF
sym_walk w262 := run code jumps tcuts 262 S262
sym_walk w457 := run code jumps tcuts 457 S457

/-- The vector registers holding `transpose_bits`' constants kept. -/
def vkp (S : SState) : Bool := [RegMm.mm4, .mm5, .mm6, .mm7].all fun r => S.vreg r == some (.reg r)

/-- The rings' count as 457 computes it: `min` of the `Projection`'s and `Terms`'. -/
def r8S : Sym := .ite (SBool.cmp .ult .W64 (.load 0 64 8) (.load 1 64 8)) (.load 0 64 8) (.load 1 64 8)

theorem w457_ok : (w457.S0.reg .rdi == some (.load 0 56 8) && w457.S0.reg .rsi == some (.load 0 64 8) &&
    w457.S0.reg .rsp == some (.ptr 0 32) && kps w457.S0 [.rbp, .r12, .r15] && writesWithin w457.S0 [] &&
    w457.S1.reg .rdi == some (.load 0 56 8) && w457.S1.reg .rsi == some (.load 0 64 8) &&
    w457.S1.reg .rbx == some (.lit 0) && w457.S1.reg .r8 == some r8S && w457.S1.reg .r9 == some (.load 1 56 8) &&
    w457.S1.reg .rsp == some (.ptr 0 32) && kps w457.S1 [.rbp, .r11, .r12, .r15] && vkp w457.S1 &&
    loadSym w457.S1.mem 0 128 8 == r8S && loadSym w457.S1.mem 0 160 8 == .load 1 56 8 &&
    writesWithin w457.S1 [(0, 128, 136), (0, 160, 168)] && w457.S1.regions == [5920, 72]) = true := by
  decide +kernel

/-- `transpose_bits`' constants as 266 to 269 load them (regions 1 to 4). -/
def v4S : VSym := .un .broadcast128 .W256 (.lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0) (.lit 0))
def v5S : VSym := .un .broadcast128 .W256 (.lanes4 (.load 2 0 8) (.load 2 8 8) (.lit 0) (.lit 0))
def v6S : VSym := .un (.pmovx true 32) .W256 (.lanes4 (.load 3 0 8) (.lit 0) (.lit 0) (.lit 0))
def v7S : VSym := .lanes4 (.load 4 0 8) (.load 4 0 8) (.load 4 0 8) (.load 4 0 8)
/-- The constants loaded. -/
def vkS (S : SState) : Bool :=
  S.vreg .mm4 == some v4S && S.vreg .mm5 == some v5S && S.vreg .mm6 == some v6S && S.vreg .mm7 == some v7S
/-- The patterns' end (`Terms` region 5). -/
def r10S : Sym := .bin .add .W64 (.load 5 32 8) (.bin .mul .W64 (.load 5 40 8) (.lit 1048))

theorem w262_ok : (w262.S0.reg .rsp == some (.ptr 0 32) && kps w262.S0 [.rbp, .r12, .r15] && vkS w262.S0 &&
    w262.S0.reg .r11 == some (.ptr 0 224) && loadSym w262.S0.mem 0 208 8 == .reg .r12 &&
    writesWithin w262.S0 [(0, 208, 216)] && w262.S0.regions == [5920, 16, 16, 8, 8, 72] &&
    w262.S1.reg .rax == some (.lit 0) && w262.S1.reg .rbx == some (.load 5 32 8) && w262.S1.reg .r10 == some r10S &&
    w262.S1.reg .rsp == some (.ptr 0 32) && kps w262.S1 [.rbp, .r12, .r15] && vkS w262.S1 &&
    w262.S1.reg .r11 == some (.ptr 0 224) && loadSym w262.S1.mem 0 208 8 == .reg .r12 &&
    loadSym w262.S1.mem 0 408 8 == .bin .add .W64 (.reg .r12) (.lit 18446744073709551615) &&
    loadSym w262.S1.mem 0 416 8 == r10S && loadSym w262.S1.mem 0 424 8 == .bin .sub .W64 (.reg .r12) (.load 0 96 8) &&
    writesWithin w262.S1 [(0, 208, 216), (0, 408, 432)] && w262.S1.regions == [5920, 16, 16, 8, 8, 72] &&
    w262.S1.reg .r14 == some (.bin .add .W64 (.reg .r12) (.lit 18446744073709551615))) = true := by
  decide +kernel

theorem w234_ok : (w234.S0.reg .rsp == some (.ptr 0 32) && kps w234.S0 [.rbp, .r12, .r15] &&
    writesWithin w234.S0 [] && w234.S1.reg .rcx == some (.lit 0) && w234.S1.reg .rsp == some (.ptr 0 32) &&
    kps w234.S1 [.rbp, .r12, .r15] && writesWithin w234.S1 []) = true := by
  decide +kernel

/-- The equality's flag `movl %ecx, 44(%rsp)` stores at the loop's end (`cl` set to 1). -/
def f44S : Sym := .un .trunc .W32 (.bin .merge .W8 (.bin .add .W64 (.reg .rcx) (.lit 1)) (.lit 1))

theorem w238_ok : (w238.S0.reg .rsp == some (.ptr 0 32) && kps w238.S0 [.rbp, .r12, .r15] &&
    writesWithin w238.S0 [(0, 76, 80)] && w238.S0.regions == [80, 592] &&
    w238.S1.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w238.S1.reg .rsp == some (.ptr 0 32) &&
    kps w238.S1 [.rbp, .r12, .r15] && writesWithin w238.S1 [] &&
    w238.S2.reg .rsp == some (.ptr 0 32) && kps w238.S2 [.rbp, .r12, .r15] &&
    writesWithin w238.S2 [(0, 76, 80)] && findWrite 0 76 w238.S2.mem == some (f44S, 0)) = true := by
  decide +kernel

theorem w251_ok : (w251.S0.reg .rdi == some (.load 0 56 8) && w251.S0.reg .rsi == some (.load 0 64 8) &&
    w251.S0.reg .rsp == some (.ptr 0 24) && csOk w251.S0 && writesWithin w251.S0 [(0, 24, 32)] &&
    w251.S0.regions == [5920]) = true := by
  decide +kernel

theorem w255_ok : (w255.S0.reg .rdi == some (.ptr 0 632) && w255.S0.reg .rsi == some (.ptr 0 1216) &&
    w255.S0.reg .rdx == some (.lit 512) && w255.S0.reg .rsp == some (.ptr 0 24) && csOk w255.S0 &&
    writesWithin w255.S0 [(0, 24, 32)] && w255.S0.regions == [5920]) = true := by
  decide +kernel

theorem w259_ok : (w259.S0.reg .rsp == some (.ptr 0 32) && kps w259.S0 [.rbp, .r12, .r15] &&
    loadSym w259.S0.mem 0 200 8 == .lit 1 && findWrite 0 76 w259.S0.mem == some (.lit 0, 0) &&
    writesWithin w259.S0 [(0, 76, 80), (0, 200, 208)] && w259.S0.regions == [5920]) = true := by
  decide +kernel

theorem w592_ok : (w592.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w592.S0.reg .r8 == some (.bin .merge .W8 (.reg .r8) (.lit 1)) && w592.S0.reg .rsp == some (.ptr 0 32) &&
    kps w592.S0 [.rbp, .r15, .rdi, .rsi] && writesWithin w592.S0 [] &&
    w592.S1.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) && w592.S1.reg .rbx == some (.load 0 48 8) &&
    w592.S1.reg .rsp == some (.ptr 0 32) && kps w592.S1 [.rbp, .r15, .rdi, .rsi] &&
    writesWithin w592.S1 [(0, 624, 632)]) = true := by
  decide +kernel

end

end X86.Pilot.NC35TurnWalks
