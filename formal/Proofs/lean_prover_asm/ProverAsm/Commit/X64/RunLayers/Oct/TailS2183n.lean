module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the schedule's walk from `c2183`, without a source

Its leaves checked by one Boolean; `TailS2183` uses it. One walk a module, so that each module's
kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wT2183n := run code jtT (cutsFor 0) (tlCut 2183 false y2183 f2183).i
    (tlCut 2183 false y2183 f2183).S

theorem kT2183n : ((run code jtT (cutsFor 0) (tlCut 2183 false y2183 f2183).i
    (tlCut 2183 false y2183 f2183).S).getD []).all (fun lf => retB (tlCut 2183 false y2183 f2183) lf.stop &&
      tlLive false 2183 y2183 f2183 [] [(2200, y2200, f2200, []), (2349, y2200, f2200, [3])] lf) = true := by
  rw [wT2183n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
