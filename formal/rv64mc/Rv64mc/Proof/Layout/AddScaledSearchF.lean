/-
  Rv64mc.Proof.Layout.AddScaledSearchF

  For `Form::add_scaled`'s search: monomial indices below `2^64` equal as words only when equal (`ofNat_inj`), and the
  search's predicate on `self`'s monomials, below `other`'s monomial (`lessP`).

  ## Main definitions

  * `lessP`

  ## Main results

  * `ofNat_inj`
-/

import Rv64mc.Model.Layout
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Proof.Runtime.DropSliceT
import Rv64mc.Proof.Runtime.CloneT

namespace Rv64mc.Proof.Layout.AddScaledSearchF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

/-! ## Monomials in memory -/

theorem ofNat_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : BitVec.ofNat 64 x = BitVec.ofNat 64 y) :
    x = y := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-! ## The binary search -/

/-- The search's predicate on `self`'s monomials: below `other`'s monomial `mo`. -/
def lessP (mo : List Nat) (m : List Nat) : Bool := decide (m < mo)

end Rv64mc.Proof.Layout.AddScaledSearchF
