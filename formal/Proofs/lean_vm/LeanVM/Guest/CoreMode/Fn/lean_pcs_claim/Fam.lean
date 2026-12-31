/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_claim.Fam

  `lean_pcs_claim`'s own residual family (`CoreMode/FnReg.lean`): the size's bounds, and for an odd size
  the value's read among the elements its pairs' loop wrote.
-/

module

public import LeanVM.Guest.CoreMode.Defs
public import LeanVM.Guest.CoreMode.HeapCSig
public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_claim»

/-!
# The size's bounds and the value's read

At the size `n = 16 + e(nsel)`, `ng = g^n` and `pairs_g = g^((n + 1) / 2)`: `sizeRes` takes the
bounds of `e(nsel)` and `e(ng)`. For an odd `n` the body reads the value at `point[n]`, the second
element of the last pair, and `valueRes` takes that read. For an even `n` the parity's guard is `0`
and the body does not read the cell.
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_claim

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- The value's cell for an odd size, `[point]·[nsel]·g^16`: at the size `n` it is `point[n]`. -/
def valueCell : CCell := ⟨[(val% «lean_pcs_claim» "nsel", 1), (val% «lean_pcs_claim» "point", 1)], 16⟩

/-- The second elements of the pairs, `⟨[point]·g, 2, 0, e(pairs_g)⟩`. -/
def valueRun : CRun :=
  ⟨⟨[(val% «lean_pcs_claim» "point", 1)], 1⟩, 2, .num 0, .val (val% «lean_pcs_claim» "pairs_g")⟩

/-- The size's bounds: `e(nsel) < 17`, `e(ng) < 33`, and `e(nsel·g^16) < b` for a constant
`33 ≤ b < capE`. -/
def sizeRes : CRes → Bool
  | .lt (.val a) (.num b) => (Nat.beq a (val% «lean_pcs_claim» "nsel") && Nat.beq b 17) ||
      (Nat.beq a (val% «lean_pcs_claim» "ng") && Nat.beq b 33)
  | .lt (.mono c) (.num b) =>
      c.eqK ⟨[(val% «lean_pcs_claim» "nsel", 1)], 16⟩ && Nat.ble 33 b && Nat.blt b capE
  | _ => false

/-- The value's read among the pairs' second elements, under conditions with the parity's guard not
`0`. -/
def valueRes (g : List CCond) : CRes → Bool
  | .sub c q => c.eqK valueCell && q.eqK valueRun && g.any fun
      | .nonzero v => Nat.beq v (val% «lean_pcs_claim» "odd_test")
      | _ => false
  | _ => false

/-- **The size's bounds**, bare or under any conditions, and **the value's read** where the size is
odd. -/
def claimFam : CRes → Bool
  | .under g r => sizeRes r || valueRes g r
  | r => sizeRes r

/-- **Its family** (`claimFam`). -/
def fams : List (FnId × (Fn → CRes → Bool)) := [(fn_idx% «lean_pcs_claim», fun _ ↦ claimFam)]

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_claim
