module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the schedule's walk from `c2411`, without a source

Its leaves checked by one Boolean; `TailS2411` uses it. One walk a module, so that each module's
kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wT2411n := run code jtT (cutsFor 0) (tlCut 2411 false y2411 f2411).i
    (tlCut 2411 false y2411 f2411).S

theorem kT2411n : ((run code jtT (cutsFor 0) (tlCut 2411 false y2411 f2411).i
    (tlCut 2411 false y2411 f2411).S).getD []).all (fun lf => retB (tlCut 2411 false y2411 f2411) lf.stop &&
      outLive false [] lf) = true := by
  rw [wT2411n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
