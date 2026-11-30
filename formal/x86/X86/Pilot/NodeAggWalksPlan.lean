module

public import X86.Pilot.NodeAggWalks
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node_aggregate_with`: the walks of the plans (383 on)

RBP holds the leanXMSS claims' block (no frame pointer); region 0 is the frame from `G - 32`. The plans' error exits
(492, 496) and the empty coverage's error (724) are cuts, refuted where reached.
-/

namespace X86.Pilot.NodeAggWalks

open X86.Sym X86.Code.F.Node_aggregate_with

@[expose] public section

/-- The plans' cuts: the error tail, both plans' returns, the coverage checked (474), the errors, `dispatch`'s
setup (691). -/
def cutsP : List Nat := [28, 398, 432, 474, 492, 496, 691, 724]

def P383 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk wP383 := run code jumps cutsP 383 P383

theorem wP383_ok : (keeps wP383.S0 [.rbp, .r10, .r11, .r12, .r13] &&
    wP383.S0.reg .rax == some (.load 0 960 8) && wP383.S0.reg .rbx == some (.load 0 48 8) &&
    wP383.S0.reg .rcx == some (.reg .rbx) && wP383.S0.reg .rdx == some (.reg .rbp) &&
    wP383.S0.reg .rsi == some (.lit 0) && wP383.S0.reg .rdi == some (.ptr 0 416) &&
    wP383.S0.reg .rsp == some (.ptr 0 24) && wP383.S0.reg .r8 == some (.load 0 40 8) &&
    wP383.S0.reg .r9 == some (.load 0 48 8) && wP383.S0.reg .r14 == some (.ptr 0 416) &&
    wP383.S0.reg .r15 == some (.load 0 40 8) && loadSym wP383.S0.mem 0 24 8 == .retAddr &&
    loadSym wP383.S0.mem 0 104 8 == .reg .r8 && loadSym wP383.S0.mem 0 192 8 == .load 0 960 8 &&
    writesWithin wP383.S0 [(0, 24, 32), (0, 104, 112), (0, 192, 200)] && wP383.S0.regions == [1424]) = true := by
  decide +kernel

end

end X86.Pilot.NodeAggWalks
