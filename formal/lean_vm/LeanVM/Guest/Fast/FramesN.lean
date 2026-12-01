module

public import LeanVM.Guest.Fast.Main
public import LeanVM.Guest.Located.ReplayFast

/-!
# The replayed frame map, keyed by index

`Located.frameVFast` (`Located/ReplayFast.lean`) looks a call up in the entry table at its
callee's index and reads the frame through that function's certificate.

* `frameVFastN pre states rd j`: the same lookup at `canonIndex j`; `frameVFastN_eq`: it is
  `frameVFast` at `canonIndex j`, for every `j`.

Apart from `Fast/Decode.lean` (the deployed decoder through it), so that the compiled decoder
(`Ram/Decoder/`) imports no soundness proof.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1 LeanVM.Node
open LeanVM.Guest.Located LeanVM.Extraction.Fast LeanVM.Cost.Decoder

attribute [local instance] lexOrd

@[expose] public section

/-- **The replayed frame map, keyed by index** (`frameVFast`): the call of function
`canonIndex j` looked up in the entry table, its frame read by its places. -/
noncomputable def frameVFastN (pre : ℕ → K → Bool) (states : List (Registers K)) (rd : Reader) :
    NFrames :=
  let table := entryTable pre states rd
  fun j args rets ↦ match table.get? (callKey (canonIndex j) args rets) with
    | some fp => fun v ↦ placeWith rd fp ((guestPlaces.getD (canonIndex j) #[]).getD v.idx 0)
    | none => fun _ ↦ 0

/-- **Through `canonIndex`, the replayed frame map is `frameVFast`.** -/
theorem frameVFastN_eq (pre : ℕ → K → Bool) (states : List (Registers K)) (rd : Reader) (j : ℕ) :
    frameVFastN pre states rd j = frameVFast pre states rd (canonIndex j) := by
  rfl

end
end LeanVM.Guest.Fast
