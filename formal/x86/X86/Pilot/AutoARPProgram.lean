module

public import X86.Auto.ARPStep
public import X86.Pilot.AutoGrindZProgram
public import X86.Pilot.AutoProverStateVProgram
public import X86.Code.Placed

/-!
# `ProverState::add_round_poly` in the program (X86/Auto)

`Add_round_poly_7884dce4`, its contract as views (`Auto.ARP.PreV`/`PostV`); `add_scalar` at its label by its views
contract (`addScalarV`, libc's allocator succeeding), `grind` at zero bits by `grindZeroV` (the binary's: its callers'
constant lengths fold `grinding_bits` to zero).
-/

namespace X86.Pilot

@[expose] public section

/-- **`ProverState::add_round_poly`**, its contract as views. -/
theorem addRoundPolyV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Add_round_poly_7884dce4.offset) Auto.ARP.PreV Auto.ARP.PostV :=
  Auto.ARP.spec (X86.Code.F.Add_round_poly_7884dce4.placed h)
    (fun t xs => Spec.at_entry (X86.Code.F.Add_scalar_364b598d.placed h) X86.Code.F.Add_scalar_364b598d.entry_at
      (addScalarV h hlibc t xs))
    (Spec.at_entry (X86.Code.F.Grind_ce796b59.placed h) X86.Code.F.Grind_ce796b59.entry_at (grindZeroV h))

end

end X86.Pilot
