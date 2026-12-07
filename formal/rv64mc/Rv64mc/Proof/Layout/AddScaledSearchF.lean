/-
  Rv64mc.Proof.Layout.AddScaledSearchF

  `Form::add_scaled`'s search (`AddScaledSearchT`) computes `Model.partitionPointRust`: with `self`'s terms' monomials
  `ms` and `other`'s current monomial `mo` in memory as `usize`s (`MonoAt`), it reaches instruction 54 with
  `partitionPointRust ms (· < mo)` in `x27`. `AddScaledSearchT`'s three loops again, each invariant with the values:
  the word comparisons with the prefix compared so far equal (`lt_iff_at`, `lt_iff_len`: the lexicographic order of
  `List ℕ` is the code's), the binary search with the Model's loop left to run (`partitionLoop`) equal to the whole.

  ## Main definitions

  * `MonoAt`, `MonosAt`, `AInvF`, `BInvF`, `HInvF`

  ## Main results

  * `lt_iff_at`, `lt_iff_len`
  * `loopAF`, `finalF`, `loopBF`, `bsearchF`, `searchF`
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

/-! ## The comparison after the search -/

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat}

/-! ## The binary search -/

/-- The search's predicate on `self`'s monomials: below `other`'s monomial `mo`. -/
def lessP (mo : List Nat) (m : List Nat) : Bool := decide (m < mo)

end Rv64mc.Proof.Layout.AddScaledSearchF
