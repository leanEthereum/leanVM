module

public import ProverAsm.Layout.X64.Build.S2BChkW

/-!
# `split_stack` (S2), its windows set to the empty slice: the walk check with the leaves' checks

`w941G_ok` by the kernel (`walkOkBG`), one heavy walk check to a module.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem w941G_ok : walkOkBG c941 tgt941 f941 = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
