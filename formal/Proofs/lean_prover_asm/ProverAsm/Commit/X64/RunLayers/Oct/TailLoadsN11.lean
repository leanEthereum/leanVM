module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the loads' walk without a source from `cL false 11`

Each leaf checked refuted or handled (`ldLive`); `TailLoadsN` puts the walks together. One walk a
module, so that each module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wL11n := run code jtT (cutsFor (cL false 11).ret) (cL false 11).i (cL false 11).S

theorem kL11n : ((run code jtT (cutsFor (cL false 11).ret) (cL false 11).i
    (cL false 11).S).getD []).all (fun lf => retB (cL false 11) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      ldLive false (cL false 11) (c2937 false) 13 (σL false 11) (σL false 11) (a84 (rowV false 6)) (.var 114) [] (List.range 8) lf)) = true := by
  rw [wL11n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
