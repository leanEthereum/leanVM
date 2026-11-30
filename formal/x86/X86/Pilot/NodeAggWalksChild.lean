module

public import X86.Pilot.NodeAggWalksPlan3
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node_aggregate_with`: the walks of the children's loop, 564 to 595

Cut at each callee's return (`cutsC`), so each walk reaches at most one call. `wC564`: child `i` (region 1, 160 bytes
at `RSI + 2 RBP`), `bytecode_sums(336, table, point)` (back at 574), `2 i` to 64. `wC574`: `clone` of the point into
928 (back at 579). `wC579`: `from_sums(384, 928, sums)` (back at 587), the sums' block to 24. `wC587`: the count left
at 16 decremented (zero: 322), `statement_digest(928, guest, lists, root, claim)` (back at 595).
-/

namespace X86.Pilot.NodeAggWalks

open X86.Sym X86.Code.F.Node_aggregate_with

@[expose] public section

/-- The children's loop's cuts. -/
def cutsC : List Nat := [28, 564, 574, 579, 587, 595, 600, 616, 631, 647, 653, 663, 671, 691]

/-- The frame alone. -/
def C0 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4

/-- The frame and child `i` (160 bytes at `RSI + 2 RBP`, RBP being `80 i`). -/
def C564 : SState := ((init [1424, 160] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rbp) (.lit 2))) 1 0

sym_walk wC564 := run code jumps cutsC 564 C564
sym_walk wC574 := run code jumps cutsC 574 C0
sym_walk wC579 := run code jumps cutsC 579 C0
sym_walk wC587 := run code jumps cutsC 587 C0

theorem wC564_ok : (keeps wC564.S0 [.rax, .rbx, .rbp, .r9, .r10, .r11, .r12, .r13] &&
    wC564.S0.reg .rcx == some (.load 1 96 8) && wC564.S0.reg .rdx == some (.load 0 272 8) &&
    wC564.S0.reg .rsi == some (.load 0 280 8) && wC564.S0.reg .rdi == some (.ptr 0 368) &&
    wC564.S0.reg .rsp == some (.ptr 0 24) && wC564.S0.reg .r8 == some (.load 1 104 8) &&
    wC564.S0.reg .r14 == some (.load 1 96 8) && wC564.S0.reg .r15 == some (.load 1 104 8) &&
    loadSym wC564.S0.mem 0 24 8 == .retAddr && loadSym wC564.S0.mem 0 96 8 == .reg .r14 &&
    writesWithin wC564.S0 [(0, 24, 32), (0, 96, 104)] && wC564.S0.regions == [1424, 160]) = true := by
  decide +kernel

theorem wC574_ok : (keeps wC574.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wC574.S0.reg .rbx == some (.ptr 0 960) && wC574.S0.reg .rdx == some (.reg .r15) &&
    wC574.S0.reg .rsi == some (.reg .r14) && wC574.S0.reg .rdi == some (.ptr 0 960) &&
    wC574.S0.reg .rsp == some (.ptr 0 24) && loadSym wC574.S0.mem 0 24 8 == .retAddr &&
    writesWithin wC574.S0 [(0, 24, 32)] && wC574.S0.regions == [1424]) = true := by
  decide +kernel

theorem wC579_ok : (keeps wC579.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    wC579.S0.reg .rcx == some (.load 0 384 8) && wC579.S0.reg .rdx == some (.load 0 376 8) &&
    wC579.S0.reg .rsi == some (.reg .rbx) && wC579.S0.reg .rdi == some (.ptr 0 416) &&
    wC579.S0.reg .rsp == some (.ptr 0 24) && wC579.S0.reg .r13 == some (.load 0 384 8) &&
    wC579.S0.reg .r14 == some (.ptr 0 416) && loadSym wC579.S0.mem 0 24 8 == .retAddr &&
    loadSym wC579.S0.mem 0 56 8 == .load 0 376 8 &&
    writesWithin wC579.S0 [(0, 24, 32), (0, 56, 64)] && wC579.S0.regions == [1424]) = true := by
  decide +kernel

theorem wC587_ok : (keeps wC587.S1 [.rax, .rbx, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wC587.S1.reg .rcx == some (.load 0 72 8) && wC587.S1.reg .rdx == some (.load 0 40 8) &&
    wC587.S1.reg .rsi == some (.load 0 216 8) && wC587.S1.reg .rdi == some (.reg .rbx) &&
    wC587.S1.reg .rsp == some (.ptr 0 24) && wC587.S1.reg .r8 == some (.reg .r14) &&
    loadSym wC587.S1.mem 0 24 8 == .retAddr &&
    loadSym wC587.S1.mem 0 48 8 == .bin .sub .W64 (.load 0 48 8) (.lit 1) &&
    writesWithin wC587.S1 [(0, 24, 32), (0, 48, 56)] && wC587.S1.regions == [1424]) = true := by
  decide +kernel

end

end X86.Pilot.NodeAggWalks
