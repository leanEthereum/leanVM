module

public import X86.Pilot.BSNzKit

/-!
# `deferred::bytecode_sums`: the weights, `from_iter`

The walk `w38` (`eq.len() >= 16 ps` by `NZ.cov`, else a trap), `from_iter(eq[3 ps..16 ps])` by its contract: to
`A50` (`nz38`), the weights the table's entries `3 ps..16 ps`.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums_ccb8c562
open X86.Pilot.BSWalks

@[expose] public section

variable [XHostV] [AllocModel]

/-- The weights' slice ends below the top of the address space. `from_iter`'s contract reads the slice's end pointer
as a number above its start (`FromIter4.Pre.le`), which fails only if the eq block ends at `2^64` exactly with
`16 ps = 2^nv`. -/
def EndBelow (k D : Nat) : Prop :=
  ∀ m e st, Pre D m → A38 k D m e st → e.toNat + 16 * (16 * ps m) < 2 ^ 64

end

end X86.Pilot.BS
