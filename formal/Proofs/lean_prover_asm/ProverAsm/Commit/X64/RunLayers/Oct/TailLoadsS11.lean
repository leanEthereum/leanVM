module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the loads' walk with a source from `cL true 11`

Each leaf checked refuted or handled (`ldLive`); `TailLoadsS` puts the walks together. One walk a
module, so that each module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wL11s := run code jtT (cutsFor (cL true 11).ret) (cL true 11).i (cL true 11).S

theorem kL11s : ((run code jtT (cutsFor (cL true 11).ret) (cL true 11).i
    (cL true 11).S).getD []).all (fun lf => retB (cL true 11) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      ldLive true (cL true 11) (c2937 true) 13 (σL true 11) (σL true 11) (a84 (rowV true 6)) (.var 114) [] (List.range 8) lf)) = true := by
  rw [wL11s]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
