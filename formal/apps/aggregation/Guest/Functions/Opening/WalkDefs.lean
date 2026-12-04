/-
  Guest.Functions.Opening.WalkDefs

  The walk obligations' definitions: the windows a query of `opening_queries` dispatches on, and
  their walk along the loop.
-/

module

public import Guest.Functions.Bits.QueryWindowsT
public import Guest.WalkWindows

/-!
# The walk obligations, definitions (lean_ethereum.py at 40f877dc)

`WinsAt`, `WinWalk`, `WinWalk2`, `OqMainWins`, over the windows' shape `qwN`, `qwWin`, are
defined in `Guest/WalkWindows.lean`, apart from the function level, since the certificates' checker (`Glob`) and
the decoder's table checks read them; this module re-exports them with `QueryWindowsT`. Their
facts are `QueriesWalk`'s.
-/
