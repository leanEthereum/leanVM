module

public import LeanVM.Ram.Price.Extractor.AsmKit

/-!
# Price models: a Keccak lane

The model (`AsmKit.lean`) of reading a lane of a Keccak state (`Keccak.lane`, an array's entry),
which the sponge's models read (`AsmSponge.lean`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price

@[expose] public section

/-- `Keccak.lane a i`: the call, the entry. -/
def laneM : ℕ := call 2 + get + body

/-- The model at `A = 3`. -/
theorem lane_eq : laneM = 133 := rfl

end

end LeanVM.Ram.Price.Ext
