module

public import X86.Pilot.DRdS129

/-!
# `round`: the contract from the steps not yet proved

The entry, the loop and the first phase (`toA124`, `s124`, `s129`) are proved; `Rest` collects the steps from the
sample (`S139`) to the return (`S213`), and `spec` gives the contract from them.
-/

namespace X86.Pilot.DRd

open X86
open X86.Code.F.Deferred_round_58de4d22 (code)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The steps not yet proved: from `keccak_f`'s return (139) to the return. -/
structure Rest (k K : Nat) : Prop where
  s139 : S139 k K
  s154 : S154 k K
  s167 : S167 k K
  s173 : S173 k K
  s191 : S191 k K
  s196 : S196 k K
  s209 : S209 k K
  s213 : S213 k K

end

end

end X86.Pilot.DRd
