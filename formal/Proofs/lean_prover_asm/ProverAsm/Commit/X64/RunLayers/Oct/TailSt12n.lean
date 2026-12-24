module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the stores' walk from `cS 12`, without a source

Its leaves checked by one Boolean (`stLive`); `TailStores` uses it. One walk a module, so that each
module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wS12n := run code jtT (cutsFor (cS false 12).ret) (cS false 12).i (cS false 12).S

theorem kS12n : ((run code jtT (cutsFor (cS false 12).ret) (cS false 12).i (cS false 12).S).getD []).all
    (fun lf => retB (cS false 12) lf.stop && (DeadT (tS false) false [1, 2, 3] lf.conds ||
      stLive (tS false) false (cS false 12) 14 [] len4 [] [] (List.range 8) lf)) = true := by
  rw [wS12n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
