module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the loads' walk without a source from `cL false 2`

Each leaf checked refuted or handled (`ldLive`); `TailLoadsN` puts the walks together. One walk a
module, so that each module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wL2n := run code jtT (cutsFor (cL false 2).ret) (cL false 2).i (cL false 2).S

theorem kL2n : ((run code jtT (cutsFor (cL false 2).ret) (cL false 2).i
    (cL false 2).S).getD []).all (fun lf => retB (cL false 2) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 2) (c1982 false) 4 (σL false 2) (σL false 2) (a8 (rowV false 2)) (.var 111) [] (List.range 8) lf)) = true := by
  rw [wL2n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
