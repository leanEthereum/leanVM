module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the stores' walk from `cS 13`, without a source

Its leaves checked by one Boolean (`stLive`); `TailStores` uses it. One walk a module, so that each
module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wS13n := run code jtT (cutsFor (cS false 13).ret) (cS false 13).i (cS false 13).S

theorem kS13n : ((run code jtT (cutsFor (cS false 13).ret) (cS false 13).i (cS false 13).S).getD []).all
    (fun lf => retB (cS false 13) lf.stop && (DeadT (tS false) false [5, 6, 7] lf.conds ||
      stLive (tS false) false (cS false 13) 15 [] (.var 114) [] [] (List.range 8) lf)) = true := by
  rw [wS13n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
