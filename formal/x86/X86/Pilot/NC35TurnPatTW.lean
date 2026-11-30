module

public import X86.Spec.Kit
public import X86.Code.F.New_call_77bcc9ac
public meta import X86.Code.F.New_call_77bcc9ac
public meta import X86.Sym
public import X86.Pilot.NC35TurnWalks
public meta import X86.Pilot.NC35TurnWalks
public import X86.Pilot.ReduceMap

/-!
# `Terms::project`'s pool task (`New_call_35`): a pattern's turn, the walks

Cut at the patterns' loop head (284), the claim scans' heads (297 for `h`, 315 for `h - 1`) and their bodies past the
end test (300, 318), `dot_block`'s loop head (349) and the patterns' exit (457). A scan's body places the claim index
(region 1, at `RAX + RDI`) and its claim (region 2); the copy places `q[i - 1]` and `q[i]` (regions 3 and 4, at the
frame's `q` pointer plus `16 (i - 1)` and `16 i`). `dot_block`'s turn reads `pi`'s eight elements at `R13 + 2 RBX + 24`
(region 1), `words`' eight at frame `1184 + RBX` (an index below 449); after `mul_base_unreduced` (371) the turn
accumulates the products and, at the last, reduces both limbs and stores them at `q[i]` (region 5).
-/

namespace X86.Pilot.NC35TurnPatTW

open X86.Sym X86.Code.F.New_call_77bcc9ac X86.Pilot.NC35Body X86.Pilot.NC35BodyWalks X86.Pilot.NC35TurnWalks
open X86.Pilot.ReduceMap (vS)

@[expose] public section

def pcuts : List Nat := [284, 297, 300, 315, 318, 349, 457]

/-- From 284: the pattern (1), `Terms` (2). -/
def S284 : SState := (((init [5920, 24, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rbx) 1 0).withAlias
  (.load 0 48 8) 2 0
/-- The claim index times five, as 303 computes it. -/
def L5 : Sym := .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.load 1 0 8) (.lit 4))
/-- `q[i]` and `q[i - 1]`'s addresses. -/
def qiS : Sym := .bin .add .W64 (.load 0 88 8) (.bin .shl .W64 (.load 0 216 8) (.lit 4))
def qjS : Sym := .bin .add .W64 (.load 0 88 8)
  (.bin .shl .W64 (.bin .add .W64 (.load 0 216 8) (.lit 18446744073709551615)) (.lit 4))
/-- A scan's body: the claim index (1), the claim (2). -/
def S300 : SState := (((init [5920, 8, 40] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias
  (.bin .add .W64 (.reg .rax) (.reg .rdi)) 1 0).withAlias (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 L5 (.lit 8))) 2 0
/-- The second scan's body: also `q[i - 1]` (3) and `q[i]` (4). -/
def S318 : SState := (((((init [5920, 8, 40, 16, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias
  (.bin .add .W64 (.reg .rax) (.reg .rdi)) 1 0).withAlias (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 L5 (.lit 8))) 2 0
  ).withAlias qjS 3 0).withAlias qiS 4 0
/-- `dot_block`'s turn: `pi`'s eight elements (1). -/
def S349 : SState := (((init [5920, 128] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias
  (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .rbx) (.lit 2))) 1 (-24)).withBound (.reg .rbx) 449
/-- After `mul_base_unreduced`: the constants (1 to 4), `q[i]` (5). -/
def S371 : SState := ((init [5920, 16, 16, 8, 8, 16] [(.rsp, .ptr 0 32)] [(k4L, 1), (k5L, 2), (k6L, 3),
  (k7L, 4)]).withAlign 0 5).withAlias qiS 5 0

/-- Every register but RSP and R8 kept. -/
def kAll : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r9, .r10, .r11, .r12, .r13, .r14, .rbp, .r15]
/-- Every register but RSP, R8 and RDI kept. -/
def kNoDi : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .r9, .r10, .r11, .r12, .r13, .r14, .rbp, .r15]

/-- The eight accumulators: the products' 32-byte chunk `u` goes to `accR u`. -/
def accR (u : Nat) : RegMm := [RegMm.mm0, .mm2, .mm1, .mm3, .mm5, .mm4, .mm7, .mm6].getD u .mm0
/-- Where 351 to 358 spill `accR u` (region offsets). -/
def spO (u : Nat) : Nat := [128, 160, 448, 256, 544, 288, 480, 512].getD u 0
/-- Lane `L` of chunk `u` accumulated: the spill's and the product's. -/
def xu (u L : Nat) : Sym := .bin .xor .W64 (.load 0 (spO u + 8 * L) 8) (.load 0 (1728 + 32 * u + 8 * L) 8)
/-- The accumulators of limb 0 (`c0`) and 1 (`c1`) folded (390 to 395), then their 128-bit halves (396, 397, 416,
417). -/
def c0 (L : Nat) : Sym := .bin .xor .W64 (.bin .xor .W64 (xu 2 L) (xu 0 L)) (.bin .xor .W64 (xu 4 L) (xu 6 L))
def c1 (L : Nat) : Sym := .bin .xor .W64 (.bin .xor .W64 (xu 3 L) (xu 1 L)) (.bin .xor .W64 (xu 5 L) (xu 7 L))
def hv (c : Nat → Sym) : VSym :=
  .bin .xor .W128 (.lanes4 (c 2) (c 3) (.lit 0) (.lit 0)) (.lanes4 (c 0) (c 1) (c 2) (c 3))
/-- The reduction of `hi:lo` as 400 to 415 compute it. -/
def redA (lo hi : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shl .W64 (vS hi) (.lit 4)) (.bin .mul .W64 (vS hi) (.lit 8)))
    (.bin .xor .W64 (.bin .add .W64 (vS hi) (vS hi)) lo)) (vS hi)
def r0S : Sym := redA (.vlane (hv c0) 0) (.vlane (hv c0) 1)
def r1S : Sym := redA (.vlane (hv c1) 0) (.vlane (hv c1) 1)

end

end X86.Pilot.NC35TurnPatTW
