module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# The pad tail's dispatch (D2): its walk checks

Each cut's walk ends, its every leaf an edge (`leafOkD`: `leafOkB`'s, or one of the inline loop's `div`s, walked on
from the state `step_div` leaves, `afterDiv2`). Each walk's check is its own declaration, by the kernel in the
fast form (`walkOkD_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem w1038_ok : walkOkD c1038 tgt1038 = true :=
  walkOkD_of_F (by decide +kernel)
theorem wMS_ok : walkOkD cMS tgtMS = true :=
  walkOkD_of_F (by decide +kernel)
theorem wMR_ok : walkOkD cMR tgtMR = true :=
  walkOkD_of_F (by decide +kernel)
theorem wS2_ok : walkOkD cS2 tgtS2 = true :=
  walkOkD_of_F (by decide +kernel)
theorem wJ2_ok : walkOkD cJ2 tgtJ2 = true :=
  walkOkD_of_F (by decide +kernel)
theorem wWH2_ok : walkOkD cWH2 tgtWH2 = true :=
  walkOkD_of_F (by decide +kernel)
theorem wWP2_ok : walkOkD cWP2 tgtWP2 = true :=
  walkOkD_of_F (by decide +kernel)
theorem wWF2_ok : walkOkD cWF2 tgtWF2 = true :=
  walkOkD_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build
