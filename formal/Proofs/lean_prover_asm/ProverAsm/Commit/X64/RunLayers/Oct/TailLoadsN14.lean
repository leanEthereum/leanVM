module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the loads' walk without a source from `cL false 14`

Each leaf checked refuted or handled (`ldLive`); `TailLoadsN` puts the walks together. One walk a
module, so that each module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wL14n := run code jtT (cutsFor (cL false 14).ret) (cL false 14).i (cL false 14).S

theorem kL14n : ((run code jtT (cutsFor (cL false 14).ret) (cL false 14).i
    (cL false 14).S).getD []).all (fun lf => retB (cL false 14) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 14) (c1982 false) 16 (σL false 14) (σL false 14) (a8 (rowV false 8)) (.var 111) (List.range 8) [] lf)) = true := by
  rw [wL14n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
