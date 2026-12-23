module

public import ProverAsm.Layout.X64.Build.S2BChkW

/-!
# `split_stack` (S2), a pair's window in the placement loop: the walk check with the leaves' checks

`wWinG_ok` by the kernel (`walkOkBG`), one heavy walk check to a module.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wWinG_ok : walkOkBG cW tgtW fWin = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
