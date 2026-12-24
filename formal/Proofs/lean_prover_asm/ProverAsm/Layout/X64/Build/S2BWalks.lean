module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements: the single cuts' walk checks

Each cut's walk ends, its every leaf an edge (`leafOkB`); the windows' loops' and the placement loop's are
`S2BWalksV`'s, `S2BWalksW`'s and `S2BWalksWin`'s.

Each walk is its own declaration (`sym_walk`), its leaves checked by the kernel in the fast form (`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `c829P`'s walk, with the scan's start's check `f829` (`walkOkBG`). -/
theorem w829P_ok : walkOkBG c829P tgt829 f829 = true := by
  decide +kernel
theorem w907_ok : walkOkB c907 tgt907 = true :=
  walkOkB_of_F (by decide +kernel)
theorem wSort_ok : walkOkB cSort tgtSort = true :=
  walkOkB_of_F (by decide +kernel)
theorem w7873_ok : walkOkB c7873 tgt7873 = true :=
  walkOkB_of_F (by decide +kernel)
theorem wO_ok : walkOkB cO tgtO = true :=
  walkOkB_of_F (by decide +kernel)
theorem wI_ok : walkOkB cI tgtI = true :=
  walkOkB_of_F (by decide +kernel)
theorem wI2_ok : walkOkB cI2 tgtI2 = true :=
  walkOkB_of_F (by decide +kernel)
theorem w1418_ok : walkOkB c1418 tgt1418 = true :=
  walkOkB_of_F (by decide +kernel)
theorem w916_ok : walkOkB c916 tgt916 = true :=
  walkOkB_of_F (by decide +kernel)
theorem w919_ok : walkOkB c919 tgt919 = true :=
  walkOkB_of_F (by decide +kernel)
theorem wL2_ok : walkOkB cL2 tgtL2 = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build
