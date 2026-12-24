module

public import ProverAsm.Layout.X64.Build.S2BChkW

/-!
# `split_stack` (S2), the windows' vectorized loop, turns 8 to 11: the walk checks with the leaves' checks

`wWinV8_ok`, `wWinV9_ok`, `wWinV10_ok`, `wWinV11_ok` by the kernel (`walkOkBG`), a few turns to a module.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wWinV8_ok : walkOkBG (cWinV 8) (tgtWinV 8) (fWinV 8) = true := by
  decide +kernel
theorem wWinV9_ok : walkOkBG (cWinV 9) (tgtWinV 9) (fWinV 9) = true := by
  decide +kernel
theorem wWinV10_ok : walkOkBG (cWinV 10) (tgtWinV 10) (fWinV 10) = true := by
  decide +kernel
theorem wWinV11_ok : walkOkBG (cWinV 11) (tgtWinV 11) (fWinV 11) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
