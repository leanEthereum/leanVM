module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the loads' walk without a source from `cW`

Each leaf checked refuted or handled (`ldLive`); `TailLoadsN` puts the walks together. One walk a
module, so that each module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wWn := run code jtT (cutsFor (cW false).ret) (cW false).i (cW false).S

theorem kWn : ((run code jtT (cutsFor (cW false).ret) (cW false).i (cW false).S).getD []).all
    (fun lf => retB (cW false) lf.stop && (Dead false [4, 5, 6, 7] lf.conds ||
      ldLive false (cW false) (c1982 false) 1 (σWhole false 0) (σIn false) (a84 (rowV false 0)) (.var 114)
        [0, 1, 2, 3, 4] [0, 1, 2, 3, 5, 6, 7] lf)) = true := by
  rw [wWn]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
