module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the loads' walk with a source from `cL true 8`

Each leaf checked refuted or handled (`ldLive`); `TailLoadsS` puts the walks together. One walk a
module, so that each module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wL8s := run code jtT (cutsFor (cL true 8).ret) (cL true 8).i (cL true 8).S

theorem kL8s : ((run code jtT (cutsFor (cL true 8).ret) (cL true 8).i
    (cL true 8).S).getD []).all (fun lf => retB (cL true 8) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      ldLive true (cL true 8) (c1982 true) 10 (σL true 8) (σL true 8) (a8 (rowV true 5)) (.var 111) [] (List.range 8) lf)) = true := by
  rw [wL8s]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
