module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the stores' walk from `c2454B`, with a source

Its leaves checked by one Boolean (`stLive`); `TailStores` uses it. One walk a module, so that each
module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wOBs := run code jtT (cutsFor (c2454B true).ret) (c2454B true).i (c2454B true).S

theorem kOBs : ((run code jtT (cutsFor (c2454B true).ret) (c2454B true).i (c2454B true).S).getD []).all
    (fun lf => retB (c2454B true) lf.stop && (DeadT (tA true) true [4, 5, 6, 7] lf.conds ||
      stLive (tA true) true (c2454B true) 1 σS (.var 114) [4] (List.range 8) [5, 6, 7] lf)) = true := by
  rw [wOBs]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
