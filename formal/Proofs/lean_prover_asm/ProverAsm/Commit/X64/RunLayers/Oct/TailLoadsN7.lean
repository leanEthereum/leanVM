module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the loads' walk without a source from `cL false 7`

Each leaf checked refuted or handled (`ldLive`); `TailLoadsN` puts the walks together. One walk a
module, so that each module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wL7n := run code jtT (cutsFor (cL false 7).ret) (cL false 7).i (cL false 7).S

theorem kL7n : ((run code jtT (cutsFor (cL false 7).ret) (cL false 7).i
    (cL false 7).S).getD []).all (fun lf => retB (cL false 7) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      ldLive false (cL false 7) (c2937 false) 9 (σL false 7) (σL false 7) (a84 (rowV false 4)) (.var 114) [] (List.range 8) lf)) = true := by
  rw [wL7n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
