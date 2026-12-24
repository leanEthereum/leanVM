module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the loads' walk with a source from `cL true 12`

Each leaf checked refuted or handled (`ldLive`); `TailLoadsS` puts the walks together. One walk a
module, so that each module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wL12s := run code jtT (cutsFor (cL true 12).ret) (cL true 12).i (cL true 12).S

theorem kL12s : ((run code jtT (cutsFor (cL true 12).ret) (cL true 12).i
    (cL true 12).S).getD []).all (fun lf => retB (cL true 12) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      ldLive true (cL true 12) (c1982 true) 14 (σL true 12) (σL true 12) (a8 (rowV true 7)) (.var 111) [] (List.range 8) lf)) = true := by
  rw [wL12s]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
