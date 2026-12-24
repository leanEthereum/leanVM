module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the stores' walk from `c2454B`, without a source

Its leaves checked by one Boolean (`stLive`); `TailStores` uses it. One walk a module, so that each
module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wOBn := run code jtT (cutsFor (c2454B false).ret) (c2454B false).i (c2454B false).S

theorem kOBn : ((run code jtT (cutsFor (c2454B false).ret) (c2454B false).i (c2454B false).S).getD []).all
    (fun lf => retB (c2454B false) lf.stop && (DeadT (tA false) false [4, 5, 6, 7] lf.conds ||
      stLive (tA false) false (c2454B false) 1 σS (.var 114) [4] (List.range 8) [5, 6, 7] lf)) = true := by
  rw [wOBn]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
