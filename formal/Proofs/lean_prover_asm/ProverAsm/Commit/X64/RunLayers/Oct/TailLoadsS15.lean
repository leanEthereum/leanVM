module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the loads' walk with a source from `cL true 15`

Each leaf checked refuted or handled (`ldLive`); `TailLoadsS` puts the walks together. One walk a
module, so that each module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wL15s := run code jtT (cutsFor (cL true 15).ret) (cL true 15).i (cL true 15).S

theorem kL15s : ((run code jtT (cutsFor (cL true 15).ret) (cL true 15).i
    (cL true 15).S).getD []).all (fun lf => retB (cL true 15) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      ldLive true (cL true 15) (c2937 true) 16 (σL true 15) (σL true 15) (a84 (rowV true 8)) (.var 114) (List.range 8) [] lf)) = true := by
  rw [wL15s]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
