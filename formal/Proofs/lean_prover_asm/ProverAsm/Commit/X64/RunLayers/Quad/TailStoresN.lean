module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailStoreKit
public meta import ProverAsm.Commit.X64.RunLayers.Quad.TailStoreKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: a group's last lanes, the stores without a source

The walks of the stores' cuts, `c1181 false big` and `cS false k`, each leaf checked refuted or handled
(`stLive`): the `memcpy` of the next output half-row, or the group's end.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section
sym_walk w1181nn := run code (jumpTable code) (cutsFor (c1181 false false).ret) (c1181 false false).i (c1181 false false).S
sym_walk w1181bn := run code (jumpTable code) (cutsFor (c1181 false true).ret) (c1181 false true).i (c1181 false true).S
sym_walk wS0n := run code (jumpTable code) (cutsFor (cS false 0).ret) (cS false 0).i (cS false 0).S
sym_walk wS1n := run code (jumpTable code) (cutsFor (cS false 1).ret) (cS false 1).i (cS false 1).S
sym_walk wS2n := run code (jumpTable code) (cutsFor (cS false 2).ret) (cS false 2).i (cS false 2).S
sym_walk wS3n := run code (jumpTable code) (cutsFor (cS false 3).ret) (cS false 3).i (cS false 3).S
sym_walk wS4n := run code (jumpTable code) (cutsFor (cS false 4).ret) (cS false 4).i (cS false 4).S
sym_walk wS5n := run code (jumpTable code) (cutsFor (cS false 5).ret) (cS false 5).i (cS false 5).S
sym_walk wS6n := run code (jumpTable code) (cutsFor (cS false 6).ret) (cS false 6).i (cS false 6).S
sym_walk wS7n := run code (jumpTable code) (cutsFor (cS false 7).ret) (cS false 7).i (cS false 7).S

theorem k1181nn : ((run code (jumpTable code) (cutsFor (c1181 false false).ret) (c1181 false false).i (c1181 false false).S).getD []).all
    (fun lf => retB (c1181 false false) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      stLive false (c1181 false false) 0 σS len0 [] [] (List.range 8) lf)) = true := by
  rw [w1181nn]
  decide +kernel

theorem k1181bn : ((run code (jumpTable code) (cutsFor (c1181 false true).ret) (c1181 false true).i (c1181 false true).S).getD []).all
    (fun lf => retB (c1181 false true) lf.stop && (Dead false [4, 5, 6, 7] lf.conds ||
      stLive false (c1181 false true) 1 σS (.var 78) [4] [0, 1, 2, 3] [5, 6, 7] lf)) = true := by
  rw [w1181bn]
  decide +kernel

theorem kS0n : ((run code (jumpTable code) (cutsFor (cS false 0).ret) (cS false 0).i (cS false 0).S).getD []).all
    (fun lf => retB (cS false 0) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      stLive false (cS false 0) 2 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS0n]
  decide +kernel

theorem kS1n : ((run code (jumpTable code) (cutsFor (cS false 1).ret) (cS false 1).i (cS false 1).S).getD []).all
    (fun lf => retB (cS false 1) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      stLive false (cS false 1) 3 [] (.var 78) [] [] (List.range 8) lf)) = true := by
  rw [wS1n]
  decide +kernel

theorem kS2n : ((run code (jumpTable code) (cutsFor (cS false 2).ret) (cS false 2).i (cS false 2).S).getD []).all
    (fun lf => retB (cS false 2) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      stLive false (cS false 2) 4 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS2n]
  decide +kernel

theorem kS3n : ((run code (jumpTable code) (cutsFor (cS false 3).ret) (cS false 3).i (cS false 3).S).getD []).all
    (fun lf => retB (cS false 3) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      stLive false (cS false 3) 5 [] (.var 78) [] [] (List.range 8) lf)) = true := by
  rw [wS3n]
  decide +kernel

theorem kS4n : ((run code (jumpTable code) (cutsFor (cS false 4).ret) (cS false 4).i (cS false 4).S).getD []).all
    (fun lf => retB (cS false 4) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      stLive false (cS false 4) 6 [] len4 [] [] (List.range 8) lf)) = true := by
  rw [wS4n]
  decide +kernel

theorem kS5n : ((run code (jumpTable code) (cutsFor (cS false 5).ret) (cS false 5).i (cS false 5).S).getD []).all
    (fun lf => retB (cS false 5) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      stLive false (cS false 5) 7 [] (.var 78) [] [] (List.range 8) lf)) = true := by
  rw [wS5n]
  decide +kernel

theorem kS6n : ((run code (jumpTable code) (cutsFor (cS false 6).ret) (cS false 6).i (cS false 6).S).getD []).all
    (fun lf => retB (cS false 6) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      stLive false (cS false 6) 8 [] len2 (List.range 8) [] [] lf)) = true := by
  rw [wS6n]
  decide +kernel

theorem kS7n : ((run code (jumpTable code) (cutsFor (cS false 7).ret) (cS false 7).i (cS false 7).S).getD []).all
    (fun lf => retB (cS false 7) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      stLive false (cS false 7) 8 [] (.var 78) (List.range 8) [] [] lf)) = true := by
  rw [wS7n]
  decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Quad
