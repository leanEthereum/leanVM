module

public import X86.Auto.MCGPow
public import X86.Pilot.Program
public import X86.Code.Placed

/-!
# `map_collect` for `g_powers` in the program (X86/Auto pool-wrapper template)

`X86.Auto.MCGPow.specI` at `Stable_parallel_map_collect_b9b798d7`'s address: `dispatch`'s single-thread contract
proved of the code (`dispatchSpecI_of`, `144 ≤ D`), `malloc` libc's; the task's program theorem
(`X86.Pilot.gPowersTask`, `Program.lean`).
-/

namespace X86.Pilot

@[expose] public section

/-- **`map_collect(n, |i| F64(g_pow(i as u32)))` on one thread**: the `Vec` of `n` words, word `i` `g_pow(i as u32)`. -/
theorem mapCollectGPowI [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hD : 144 ≤ D) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_b9b798d7.offset) (Auto.MCGPow.PreI D)
      (Auto.MCGPow.Post D) :=
  Auto.MCGPow.specI (X86.Code.F.Stable_parallel_map_collect_b9b798d7.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry (X86.Code.F.New_call_390ccfe5.placed h) X86.Code.F.New_call_390ccfe5.entry_at (gPowersTask h))
    hlibc.mallocOk

end

end X86.Pilot
