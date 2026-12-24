module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the loads' walk without a source from `cL false 6`

Each leaf checked refuted or handled (`ldLive`); `TailLoadsN` puts the walks together. One walk a
module, so that each module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wL6n := run code jtT (cutsFor (cL false 6).ret) (cL false 6).i (cL false 6).S

theorem kL6n : ((run code jtT (cutsFor (cL false 6).ret) (cL false 6).i
    (cL false 6).S).getD []).all (fun lf => retB (cL false 6) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 6) (c1982 false) 8 (σL false 6) (σL false 6) (a8 (rowV false 4)) (.var 111) [] (List.range 8) lf)) = true := by
  rw [wL6n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
