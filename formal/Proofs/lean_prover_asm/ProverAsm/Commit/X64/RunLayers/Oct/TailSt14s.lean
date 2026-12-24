module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the stores' walk from `cS 14`, with a source

Its leaves checked by one Boolean (`stLive`); `TailStores` uses it. One walk a module, so that each
module's kernel check stays well below the memory cap.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wS14s := run code jtT (cutsFor (cS true 14).ret) (cS true 14).i (cS true 14).S

theorem kS14s : ((run code jtT (cutsFor (cS true 14).ret) (cS true 14).i (cS true 14).S).getD []).all
    (fun lf => retB (cS true 14) lf.stop && (DeadT (tS true) true [1, 2, 3] lf.conds ||
      stLive (tS true) true (cS true 14) 16 [] len2 (List.range 8) [] [] lf)) = true := by
  rw [wS14s]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Oct
