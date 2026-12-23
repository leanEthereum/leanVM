module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the loads' walk without a source from `cL false 0`

Each leaf checked refuted or handled (`ldLive`); `TailLoadsN` puts the walks together. One walk a
module, so that each module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wL0n := run code jtT (cutsFor (cL false 0).ret) (cL false 0).i (cL false 0).S

theorem kL0n : ((run code jtT (cutsFor (cL false 0).ret) (cL false 0).i
    (cL false 0).S).getD []).all (fun lf => retB (cL false 0) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 0) (c1982 false) 2 (σL false 0) (σL false 0) (a8 (rowV false 1)) (.var 111) [] (List.range 8) lf)) = true := by
  rw [wL0n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
