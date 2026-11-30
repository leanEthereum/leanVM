module

public import X86.Pilot.NodeAggWalksPlan2
public meta import X86.Code.F.Node_aggregate_with_457a6d33
public meta import X86.Sym

/-!
# `Node_aggregate_with`: the walks of the children's loop, 564 to 595

Cut at each callee's return (`cutsC`), so each walk reaches at most one call. `wC564`: child `i` (region 1, 160 bytes
at `RSI + 2 RBP`), `bytecode_sums(336, table, point)` (back at 574), `2 i` to 64. `wC574`: `clone` of the point into
928 (back at 579). `wC579`: `from_sums(384, 928, sums)` (back at 587), the sums' block to 24. `wC587`: the count left
at 16 decremented (zero: 322), `statement_digest(928, guest, lists, root, claim)` (back at 595).
-/

namespace X86.Pilot.NodeAggWalks

open X86.Sym X86.Code.F.Node_aggregate_with_457a6d33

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

end

end X86.Pilot.NodeAggWalks
