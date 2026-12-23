module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the stores' walk from `cS 9`, without a source

Its leaves checked by one Boolean (`stLive`); `TailStores` uses it. One walk a module, so that each
module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wS9n := run code jtT (cutsFor (cS false 9).ret) (cS false 9).i (cS false 9).S

theorem kS9n : ((run code jtT (cutsFor (cS false 9).ret) (cS false 9).i (cS false 9).S).getD []).all
    (fun lf => retB (cS false 9) lf.stop && (DeadT (tS false) false [5, 6, 7] lf.conds ||
      stLive (tS false) false (cS false 9) 11 [] (.var 114) [] [] (List.range 8) lf)) = true := by
  rw [wS9n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
