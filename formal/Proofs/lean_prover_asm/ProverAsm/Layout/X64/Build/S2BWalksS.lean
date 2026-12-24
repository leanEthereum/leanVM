module

public import ProverAsm.Layout.X64.Build.S2BChkS

/-!
# `split_stack` (S2), its placements' sort: the walk checks with the leaves' checks

`cSort`'s and `c7873`'s walks checked by the kernel for their leaves' edges and `fSort`, `f7873` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wSortG_ok : walkOkBG cSort tgtSort fSort = true := by
  decide +kernel
theorem w7873G_ok : walkOkBG c7873 tgt7873 f7873 = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
