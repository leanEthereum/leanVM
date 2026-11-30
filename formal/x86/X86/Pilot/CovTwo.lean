module

public import X86.Pilot.CovTo46
public import X86.Pilot.CovPassLoop
public import X86.Pilot.CovDedupLoop
public import X86.Pilot.CovToC40

/-!
# `coverage::sorted_firsts` at `n >= 2`: from the entry to the exit's cut

`twoToExit`: `toC40`, the claims and `out` into the heap (`addCO`), the first pass (`toC46`), the passes
(`passLoop`), the dedup (`dedupRun`): at 238 with the result `Vec { cap: n, ptr: order, len: |sorted_firsts| }`
(`P238`).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.MallocKit
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData}

/-- **`sorted_firsts` at `n >= 2`** to the exit's cut. -/
theorem twoToExit (hp : Placed code k) (hpre : Pre m0) (hn : 2 ≤ nOf m0)
    (hra : Spec (Labels.label CovEntry.raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hfe : Spec (Labels.label feL) FromElemUsize.Pre FromElemUsize.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Eventually stepX (fun st => ∃ g, At2H k m0 176 (allocO m0 176 120) CovDedup.c238 (P238 m0) g st)
      ⟨m0, Host.addrOf k⟩ :=
  X86.Eventually.bind (toC40 hp hpre (by omega) hra hfe) fun _ ⟨_, h40⟩ =>
    X86.Eventually.bind (toC46 hp (addCO hpre h40) hn) fun _ ⟨g46, h46⟩ =>
      X86.Eventually.bind (passLoop hp hpre hfree _ g46 _ rfl h46) fun _ ⟨_, h171⟩ => dedupRun hp h171

end

end

end X86.Pilot.CovPass
