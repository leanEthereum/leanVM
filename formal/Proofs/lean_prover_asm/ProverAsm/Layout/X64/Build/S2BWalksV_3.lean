module

public import ProverAsm.Layout.X64.Build.S2BChkW

/-!
# `split_stack` (S2), the windows' vectorized loop, turn 12: the walk checks with the leaves' checks

`wWinV12_ok` by the kernel (`walkOkBG`), a few turns to a module.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wWinV12_ok : walkOkBG (cWinV 12) (tgtWinV 12) (fWinV 12) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
