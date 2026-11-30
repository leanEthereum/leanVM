module

public import X86.Pilot.NC35TurnRingTW
public meta import X86.Pilot.NC35TurnRingTW

/-!
# `Terms::project`'s pool task (`New_call_35`): the rings' turn's tail walks

From 568 to `memcpy(G + 1727, G + 3744, 1024)`; from 572 (run `b` at R13, region 1) the tag byte, then
`memcpy(run + 1, G + 1696, 1055)`; from 578 (`transpose_bits`' constants at their labels, regions 1 to 4) the
constants and the registers reloaded, to the merge (588).
-/

namespace X86.Pilot.NC35TurnRingTW6

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35Body X86.Pilot.NC35BodyWalks X86.Pilot.NC35TurnWalks
open X86.Pilot.NC35TurnRingTW

@[expose] public section

def tcuts6 : List Nat := [588]

def S568 : SState := (init [5920] [(.rsp, .ptr 0 32), (.r14, .ptr 0 3776)]).withAlign 0 5
def S572 : SState := (init [5920, 3136] [(.rsp, .ptr 0 32), (.r13, .ptr 1 0), (.r12, .ptr 0 1728)]).withAlign 0 5
def S578 : SState :=
  (init [5920, 16, 16, 8, 8] [(.rsp, .ptr 0 32)] [(k4L, 1), (k5L, 2), (k6L, 3), (k7L, 4)]).withAlign 0 5

sym_walk w568 := run code jumps tcuts6 568 S568
sym_walk w572 := run code jumps tcuts6 572 S572
sym_walk w578 := run code jumps tcuts6 578 S578

theorem w568_ok : (w568.S0.reg .rdi == some (.ptr 0 1759) && w568.S0.reg .rsi == some (.ptr 0 3776) &&
    w568.S0.reg .rdx == some (.lit 1024) && w568.S0.reg .rsp == some (.ptr 0 24) &&
    kps w568.S0 [.rbx, .rbp, .r12, .r13, .r15] && writesWithin w568.S0 [(0, 24, 32)] &&
    w568.S0.regions == [5920]) = true := by
  decide +kernel

theorem w572_ok : (w572.S0.reg .rdi == some (.ptr 1 1) && w572.S0.reg .rsi == some (.ptr 0 1728) &&
    w572.S0.reg .rdx == some (.lit 1055) && w572.S0.reg .rsp == some (.ptr 0 24) &&
    w572.S0.reg .r12 == some (.ptr 0 1728) && kps w572.S0 [.rbx, .rbp, .r15] &&
    loadSym w572.S0.mem 1 0 1 == .lit 1 && writesWithin w572.S0 [(0, 24, 32), (1, 0, 1)] &&
    w572.S0.regions == [5920, 3136]) = true := by
  decide +kernel

theorem w578_ok : (w578.S0.reg .rdi == some (.load 0 56 8) && w578.S0.reg .rsi == some (.load 0 64 8) &&
    w578.S0.reg .r8 == some (.load 0 128 8) && w578.S0.reg .r9 == some (.load 0 160 8) &&
    w578.S0.reg .r11 == some (.ptr 0 224) && w578.S0.reg .r12 == some (.load 0 208 8) &&
    w578.S0.reg .rsp == some (.ptr 0 32) && kps w578.S0 [.rbx, .rbp, .r15] && vkS w578.S0 &&
    writesWithin w578.S0 [] && w578.S0.regions == [5920, 16, 16, 8, 8]) = true := by
  decide +kernel

end

end X86.Pilot.NC35TurnRingTW6
