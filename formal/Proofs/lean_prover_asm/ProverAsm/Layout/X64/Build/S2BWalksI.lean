module

public import ProverAsm.Layout.X64.Build.S2BChkI

/-!
# `split_stack` (S2), its placements' insertion sort: the walk checks with the leaves' checks

`cO`'s, `cI`'s, `cI2`'s and `c1418`'s walks checked by the kernel for their leaves' edges and `fO`, `fI`, `fI2`,
`f1418` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wOG_ok : walkOkBG cO tgtO fO = true := by
  decide +kernel
theorem wIG_ok : walkOkBG cI tgtI fI = true := by
  decide +kernel
theorem wI2G_ok : walkOkBG cI2 tgtI2 fI2 = true := by
  decide +kernel
theorem w1418G_ok : walkOkBG c1418 tgt1418 f1418 = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
