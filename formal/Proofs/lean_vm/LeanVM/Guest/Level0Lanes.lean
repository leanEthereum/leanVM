/-
  LeanVM.Guest.Level0Lanes

  Level 0's lanes and the bound on those its commitment leaves out.
-/

module

public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# Level 0's lanes

A level-0 row of the stacked opening has `LANES_0` lanes; its commitment holds the first ones and
leaves out fewer than `ZERO_LANES_CAP` (`LeanVM/Guest/Program/Config.lean`). Defined here, apart from
B1's proofs, so that `open_stacked`'s template and `level0_row`'s read them alike.
-/

namespace LeanVM.Guest.B1

@[expose] public section

/-- `LANES_0`: level 0's lanes. -/
abbrev lanes0 : Nat := guest_const% LANES_0

/-- `ZERO_LANES_CAP`: the commitment leaves out fewer of level 0's lanes than this, the arms of the
dispatch on `zeros`. -/
abbrev zeroLanesCap : Nat := guest_const% ZERO_LANES_CAP

end
end LeanVM.Guest.B1
