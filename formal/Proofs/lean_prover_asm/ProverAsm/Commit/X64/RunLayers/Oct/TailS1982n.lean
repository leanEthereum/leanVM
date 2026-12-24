module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the schedule's walk from `c1982`, without a source

Its leaves checked by one Boolean; `TailS1982` uses it. One walk a module, so that each module's
kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wT1982n := run code jtT (cutsFor 0) (tlCut 1982 false yIn (halfF 15)).i
    (tlCut 1982 false yIn (halfF 15)).S

theorem kT1982n : ((run code jtT (cutsFor 0) (tlCut 1982 false yIn (halfF 15)).i
    (tlCut 1982 false yIn (halfF 15)).S).getD []).all (fun lf => retB (tlCut 1982 false yIn (halfF 15)) lf.stop &&
      tlLive false 1982 yIn (halfF 15) [] [(2045, y2045, f2045, []), (2102, y2102, f2102, [])] lf) = true := by
  rw [wT1982n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
