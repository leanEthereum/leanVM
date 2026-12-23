module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the loads' walk with a source from `cL true 2`

Each leaf checked refuted or handled (`ldLive`); `TailLoadsS` puts the walks together. One walk a
module, so that each module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wL2s := run code jtT (cutsFor (cL true 2).ret) (cL true 2).i (cL true 2).S

theorem kL2s : ((run code jtT (cutsFor (cL true 2).ret) (cL true 2).i
    (cL true 2).S).getD []).all (fun lf => retB (cL true 2) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      ldLive true (cL true 2) (c1982 true) 4 (σL true 2) (σL true 2) (a8 (rowV true 2)) (.var 111) [] (List.range 8) lf)) = true := by
  rw [wL2s]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
