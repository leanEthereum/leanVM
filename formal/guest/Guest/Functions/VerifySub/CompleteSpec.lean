/-
  Guest.Functions.VerifySub.CompleteSpec

  What a caller of `verify_sub` holds for its completeness: the exponent tables at `g^sqE`.
-/

module

public import Guest.Functions.VerifySub.Interface
public import Guest.Limits
public import Guest.Hints
public import Guest.Memory.LiftPure
public import Guest.Functions.Bits.QueryWindowsAt
public import Guest.Functions.Bits.Log2Placed
public import Guest.Functions.Bits.Tables
public import Guest.AcceptableChild

/-!
# The caller's exponent tables

`vsExpLin sqE`: the words a caller of `verify_sub` holds at `g^sqE`, the exponent table and its
window section (`expTabAllWords`). `verify_sub`'s completeness is bounded, by its callees' trees
(`Whir/CRecHosPE`'s `verify_sub_completeBTSE`): no statement at every frame size remains.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.B1.Main

@[expose] public section

/-- The caller's exponent tables at `g^sqE`: the exponent table and its window section. -/
def vsExpLin (sqE : ℕ) : Main.Layout := [(sqE, expTabAllWords)]

end
end LeanVM.Guest.B1.VerifySub
