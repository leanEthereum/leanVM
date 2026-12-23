module

public import ProverAsm.Layout.X64.Build.S2BWalksV941_0
public import ProverAsm.Layout.X64.Build.S2BWalksV941_1
public import ProverAsm.Layout.X64.Build.S2BWalksV941_2
public import ProverAsm.Layout.X64.Build.S2BWalksVW_0
public import ProverAsm.Layout.X64.Build.S2BWalksVW_1
public import ProverAsm.Layout.X64.Build.S2BWalksVW_2

/-!
# `split_stack` (S2), its placements: the windows' loops' and the placement loop's walk checks

`c941`'s walk sets all `210` windows to the empty slice (the vectorized loops, 942 to 988; the one instruction the
executor does not run, `vbroadcasti128` at 940, is between `c940` and `c941`); `cW`'s places a pair's window. Each
walk has three leaves, each checked by the kernel in its own module (`S2BWalksV941_j`, `S2BWalksVW_j`), which re-runs
the walk; the checks here put them together (`walkOkBF_of_idx`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

theorem w941_ok : walkOkB c941 tgt941 = true :=
  walkOkB_of_F (walkOkBF_of_idx k941_0w fun i hi => by
    have hi3 : i < 3 := hi
    rcases i with _ | _ | _ | i
    · exact k941_0 _ k941_0w
    · exact k941_1 _ k941_0w
    · exact k941_2 _ k941_0w
    · omega)

theorem wW_ok : walkOkB cW tgtW = true :=
  walkOkB_of_F (walkOkBF_of_idx kW_0w fun i hi => by
    have hi3 : i < 3 := hi
    rcases i with _ | _ | _ | i
    · exact kW_0 _ kW_0w
    · exact kW_1 _ kW_0w
    · exact kW_2 _ kW_0w
    · omega)

end

end ProverAsm.Layout.X64.Build
