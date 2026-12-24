module

public import ProverAsm.Layout.X64.Build.WalkFast
public import ProverAsm.Heavy
public meta import ProverAsm.Layout.X64.Build.S2BCuts

/-!
# `split_stack` (S2), its placements: the windows' loops' and the placement loop's walk checks

`c941`'s walk sets all `210` windows to the empty slice (the vectorized loops, 942 to 988; the one instruction the
executor does not run, `vbroadcasti128` at 940, is between `c940` and `c941`); `cW`'s places a pair's window. These two
checks are still compiled (`heavy_decide`): the kernel's check of either does not fit in 14 GiB, and the leaf-by-leaf
form (`walkOkBF_of_idx`) does not fit in 9 GiB.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem w941_ok : walkOkB c941 tgt941 = true := by heavy_decide
theorem wW_ok : walkOkB cW tgtW = true := by heavy_decide

end

end ProverAsm.Layout.X64.Build
