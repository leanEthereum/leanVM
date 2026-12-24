module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailStoreKit
public meta import ProverAsm.Commit.X64.RunLayers.Quad.TailStoreKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: a group's last lanes, the stores with a source

The walks of the stores' cuts, `c1181 true big` and `cS true k`, each leaf checked refuted or handled
(`stLive`): the `memcpy` of the next output half-row, or the group's end.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section
sym_walk w1181ns := run code (jumpTable code) (cutsFor (c1181 true false).ret) (c1181 true false).i (c1181 true false).S
sym_walk w1181bs := run code (jumpTable code) (cutsFor (c1181 true true).ret) (c1181 true true).i (c1181 true true).S
sym_walk wS0s := run code (jumpTable code) (cutsFor (cS true 0).ret) (cS true 0).i (cS true 0).S
sym_walk wS1s := run code (jumpTable code) (cutsFor (cS true 1).ret) (cS true 1).i (cS true 1).S
sym_walk wS2s := run code (jumpTable code) (cutsFor (cS true 2).ret) (cS true 2).i (cS true 2).S
sym_walk wS3s := run code (jumpTable code) (cutsFor (cS true 3).ret) (cS true 3).i (cS true 3).S
sym_walk wS4s := run code (jumpTable code) (cutsFor (cS true 4).ret) (cS true 4).i (cS true 4).S
sym_walk wS5s := run code (jumpTable code) (cutsFor (cS true 5).ret) (cS true 5).i (cS true 5).S
sym_walk wS6s := run code (jumpTable code) (cutsFor (cS true 6).ret) (cS true 6).i (cS true 6).S
sym_walk wS7s := run code (jumpTable code) (cutsFor (cS true 7).ret) (cS true 7).i (cS true 7).S

theorem k1181ns : ((run code (jumpTable code) (cutsFor (c1181 true false).ret) (c1181 true false).i (c1181 true false).S).getD []).all
    (fun lf => retB (c1181 true false) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      stLive true (c1181 true false) 0 σS len0 [] [] (List.range 8) lf)) = true := by
  rw [w1181ns]
  decide +kernel

theorem k1181bs : ((run code (jumpTable code) (cutsFor (c1181 true true).ret) (c1181 true true).i (c1181 true true).S).getD []).all
    (fun lf => retB (c1181 true true) lf.stop && (Dead true [4, 5, 6, 7] lf.conds ||
      stLive true (c1181 true true) 1 σS (.var 78) [4] [0, 1, 2, 3] [5, 6, 7] lf)) = true := by
  rw [w1181bs]
  decide +kernel

theorem kS0s : ((run code (jumpTable code) (cutsFor (cS true 0).ret) (cS true 0).i (cS true 0).S).getD []).all
    (fun lf => retB (cS true 0) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      stLive true (cS true 0) 2 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS0s]
  decide +kernel

theorem kS1s : ((run code (jumpTable code) (cutsFor (cS true 1).ret) (cS true 1).i (cS true 1).S).getD []).all
    (fun lf => retB (cS true 1) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      stLive true (cS true 1) 3 [] (.var 78) [] [] (List.range 8) lf)) = true := by
  rw [wS1s]
  decide +kernel

theorem kS2s : ((run code (jumpTable code) (cutsFor (cS true 2).ret) (cS true 2).i (cS true 2).S).getD []).all
    (fun lf => retB (cS true 2) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      stLive true (cS true 2) 4 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS2s]
  decide +kernel

theorem kS3s : ((run code (jumpTable code) (cutsFor (cS true 3).ret) (cS true 3).i (cS true 3).S).getD []).all
    (fun lf => retB (cS true 3) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      stLive true (cS true 3) 5 [] (.var 78) [] [] (List.range 8) lf)) = true := by
  rw [wS3s]
  decide +kernel

theorem kS4s : ((run code (jumpTable code) (cutsFor (cS true 4).ret) (cS true 4).i (cS true 4).S).getD []).all
    (fun lf => retB (cS true 4) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      stLive true (cS true 4) 6 [] len4 [] [] (List.range 8) lf)) = true := by
  rw [wS4s]
  decide +kernel

theorem kS5s : ((run code (jumpTable code) (cutsFor (cS true 5).ret) (cS true 5).i (cS true 5).S).getD []).all
    (fun lf => retB (cS true 5) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      stLive true (cS true 5) 7 [] (.var 78) [] [] (List.range 8) lf)) = true := by
  rw [wS5s]
  decide +kernel

theorem kS6s : ((run code (jumpTable code) (cutsFor (cS true 6).ret) (cS true 6).i (cS true 6).S).getD []).all
    (fun lf => retB (cS true 6) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      stLive true (cS true 6) 8 [] len2 (List.range 8) [] [] lf)) = true := by
  rw [wS6s]
  decide +kernel

theorem kS7s : ((run code (jumpTable code) (cutsFor (cS true 7).ret) (cS true 7).i (cS true 7).S).getD []).all
    (fun lf => retB (cS true 7) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      stLive true (cS true 7) 8 [] (.var 78) (List.range 8) [] [] lf)) = true := by
  rw [wS7s]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Quad
