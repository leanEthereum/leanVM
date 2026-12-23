module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the schedule's walk from `c2045`, without a source

Its leaves checked by one Boolean; `TailS2045` uses it. One walk a module, so that each module's
kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wT2045n := run code jtT (cutsFor 0) (tlCut 2045 false y2045 f2045).i
    (tlCut 2045 false y2045 f2045).S

theorem kT2045n : ((run code jtT (cutsFor 0) (tlCut 2045 false y2045 f2045).i
    (tlCut 2045 false y2045 f2045).S).getD []).all (fun lf => retB (tlCut 2045 false y2045 f2045) lf.stop &&
      tlLive false 2045 y2045 f2045 [] [(2102, y2102, f2102, [])] lf) = true := by
  rw [wT2045n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
