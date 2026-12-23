module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the loads' walk with a source from `cL true 9`

Each leaf checked refuted or handled (`ldLive`); `TailLoadsS` puts the walks together. One walk a
module, so that each module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wL9s := run code jtT (cutsFor (cL true 9).ret) (cL true 9).i (cL true 9).S

theorem kL9s : ((run code jtT (cutsFor (cL true 9).ret) (cL true 9).i
    (cL true 9).S).getD []).all (fun lf => retB (cL true 9) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      ldLive true (cL true 9) (c2937 true) 11 (σL true 9) (σL true 9) (a84 (rowV true 5)) (.var 114) [] (List.range 8) lf)) = true := by
  rw [wL9s]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
