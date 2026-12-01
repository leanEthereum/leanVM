module

public import X86.Pilot.BSNz38

/-!
# `deferred::bytecode_sums`: the weights' slice ends below `2^64`

`endBelow`: `EndBelow` from the allocator's top bound (no live block ends at the top of the address space, the
hypothesis `Sd.TopOk` states), since the weights end inside the live eq block (`16 ps <= 2^nv`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel] [XHostV]

/-- **`EndBelow`** from the allocator's top bound. -/
theorem endBelow {k D : Nat} (htop : ∀ d p n, live d p = some n → p.toNat + n < 2 ^ 64) : EndBelow k D :=
  fun m e _ hpre h => by
    have ht := htop _ _ _ h.eq.bk.lv
    have hc := (hpre.nz h.nz).cov
    omega_only [ht, hc]

end

end X86.Pilot.BS
