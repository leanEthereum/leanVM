module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its allocations: the single cuts' walk checks

Each cut's walk ends, its every leaf an edge (`leafOkS`).

Each walk is its own declaration (`sym_walk`), its leaves checked by the kernel in the fast form (`walkOkS_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem w574_ok : walkOkS c574 tgt574 98 = true :=
  walkOkS_of_F (by decide +kernel)
theorem w578_ok : walkOkS c578 tgt578 0 = true :=
  walkOkS_of_F (by decide +kernel)
theorem w580_ok : walkOkS c580 tgt580 0 = true :=
  walkOkS_of_F (by decide +kernel)
theorem w622_ok : walkOkS c622 tgt622 0 = true :=
  walkOkS_of_F (by decide +kernel)
theorem w625_ok : walkOkS c625 tgt625 137 = true :=
  walkOkS_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build
