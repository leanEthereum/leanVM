module

public import X86.Spec.Kit
public import X86.Code.F.New_call_77bcc9ac
public meta import X86.Code.F.New_call_77bcc9ac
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

open X86.Sym X86.Code.F.New_call_77bcc9ac X86.Pilot.NC35BodyWalks X86.Pilot.NC35Body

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

/-- The vector registers holding `transpose_bits`' constants kept. -/
def vkp (S : SState) : Bool := [RegMm.mm4, .mm5, .mm6, .mm7].all fun r => S.vreg r == some (.reg r)

/-- The rings' count as 457 computes it: `min` of the `Projection`'s and `Terms`'. -/
def r8S : Sym := .ite (SBool.cmp .ult .W64 (.load 0 64 8) (.load 1 64 8)) (.load 0 64 8) (.load 1 64 8)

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

/-- The equality's flag `movl %ecx, 44(%rsp)` stores at the loop's end (`cl` set to 1). -/
def f44S : Sym := .un .trunc .W32 (.bin .merge .W8 (.bin .add .W64 (.reg .rcx) (.lit 1)) (.lit 1))

end

end X86.Pilot.NC35TurnWalks
