/-
  LeanVM.Guest.QueryRecord

  The cells of a query's record in `open_stacked`'s `queries` buffer.
-/

module

public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# A query's record

`open_stacked` (`lean_ethereum.py`) keeps a level's queries in one buffer, query `j`'s cells
`LIG_POS_CAP` apart from `queries·g^j`: its position at offset `0` and its windows' pointer at
`qWins` (`decode_query_windows`), the mark of what opened it at `qMark` (`open_query`,
`level_repeats`) and its row's fold at `qFold` (`level0_row`, `opening_query`).

Defined here, apart from B1's proofs, so that the check context reads the offsets without them.
-/

namespace LeanVM.Guest.B1

@[expose] public section

/-- `Q_WINS`: a query's windows' pointer, past its position. -/
abbrev qWins : Nat := guest_const% Q_WINS

/-- `Q_MARK`: a query's mark. -/
abbrev qMark : Nat := guest_const% Q_MARK

/-- `Q_FOLD`: a query's row's fold. -/
abbrev qFold : Nat := guest_const% Q_FOLD

end
end LeanVM.Guest.B1
