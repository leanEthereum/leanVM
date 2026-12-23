module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the schedule's walk from `c2238`, without a source

Its leaves checked by one Boolean; `TailS2238` uses it. One walk a module, so that each module's
kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wT2238n := run code jtT (cutsFor 0) (tlCut 2238 false y2238 f2238).i
    (tlCut 2238 false y2238 f2238).S

theorem kT2238n : ((run code jtT (cutsFor 0) (tlCut 2238 false y2238 f2238).i
    (tlCut 2238 false y2238 f2238).S).getD []).all (fun lf => retB (tlCut 2238 false y2238 f2238) lf.stop &&
      tlLive false 2238 y2238 f2238 [4] [(2411, y2411, f2411, [])] lf) = true := by
  rw [wT2238n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
