module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the schedule's walk from `c2349`, without a source

Its leaves checked by one Boolean; `TailS2349` uses it. One walk a module, so that each module's
kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wT2349n := run code jtT (cutsFor 0) (tlCut 2349 false y2200 f2200).i
    (tlCut 2349 false y2200 f2200).S

theorem kT2349n : ((run code jtT (cutsFor 0) (tlCut 2349 false y2200 f2200).i
    (tlCut 2349 false y2200 f2200).S).getD []).all (fun lf => retB (tlCut 2349 false y2200 f2200) lf.stop &&
      tlLive false 2349 y2200 f2200 [3] [(2238, y2238, f2238, [4]), (2360, y2360, f2238, [])] lf) = true := by
  rw [wT2349n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
