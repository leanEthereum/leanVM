module

public import ProverAsm.Layout.X64.Build.S2BChkW

/-!
# `split_stack` (S2), the windows' vectorized loop, turns 0 to 3: the walk checks with the leaves' checks

`w941G_ok`, `wWinV0_ok`, `wWinV1_ok`, `wWinV2_ok`, `wWinV3_ok` by the kernel (`walkOkBG`), a few turns to a module.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem w941G_ok : walkOkBG c941 tgt941 f941 = true := by
  decide +kernel
theorem wWinV0_ok : walkOkBG (cWinV 0) (tgtWinV 0) (fWinV 0) = true := by
  decide +kernel
theorem wWinV1_ok : walkOkBG (cWinV 1) (tgtWinV 1) (fWinV 1) = true := by
  decide +kernel
theorem wWinV2_ok : walkOkBG (cWinV 2) (tgtWinV 2) (fWinV 2) = true := by
  decide +kernel
theorem wWinV3_ok : walkOkBG (cWinV 3) (tgtWinV 3) (fWinV 3) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
