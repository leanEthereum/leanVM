module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the loads' walk with a source from `cW`

Each leaf checked refuted or handled (`ldLive`); `TailLoadsS` puts the walks together. One walk a
module, so that each module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wWs := run code jtT (cutsFor (cW true).ret) (cW true).i (cW true).S

theorem kWs : ((run code jtT (cutsFor (cW true).ret) (cW true).i (cW true).S).getD []).all
    (fun lf => retB (cW true) lf.stop && (Dead true [4, 5, 6, 7] lf.conds ||
      ldLive true (cW true) (c1982 true) 1 (σWhole true 0) (σIn true) (a84 (rowV true 0)) (.var 114)
        [0, 1, 2, 3, 4] [0, 1, 2, 3, 5, 6, 7] lf)) = true := by
  rw [wWs]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
