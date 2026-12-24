module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailStageKit
public meta import ProverAsm.Commit.X64.RunLayers.Quad.TailStageKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: a group's last lanes, the second stage (`c1098`, twiddle `1`)

Its walks, two leaves each (the stage skipped or multiplied), and their edges.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure3 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

sym_walk w1098s := run code (jumpTable code) (cutsFor (c1098 true).ret) (c1098 true).i (c1098 true).S
sym_walk w1098n := run code (jumpTable code) (cutsFor (c1098 false).ret) (c1098 false).i (c1098 false).S

theorem e1098sk : edgeOkF 18 (σ2 false) (c1098 true) (c1145 true) 13 w1098s.S0 frL = true := by
  decide +kernel
theorem v1098sk : (frD ++ frL).all (covered (σ2 false) [] (c1098 true) (c1145 true)) = true := by
  decide +kernel
theorem e1098sm : edgeOkF 18 (σ2 true) (c1098 true) (c1145 true) 13 w1098s.S1 frL = true := by
  decide +kernel
theorem v1098sm : (frD ++ frL).all (covered (σ2 true) [] (c1098 true) (c1145 true)) = true := by
  decide +kernel
theorem e1098nk : edgeOkF 18 (σ2 false) (c1098 false) (c1145 false) 13 w1098n.S0 frL = true := by
  decide +kernel
theorem v1098nk : (frD ++ frL).all (covered (σ2 false) [] (c1098 false) (c1145 false)) = true := by
  decide +kernel
theorem e1098nm : edgeOkF 18 (σ2 true) (c1098 false) (c1145 false) 13 w1098n.S1 frL = true := by
  decide +kernel
theorem v1098nm : (frD ++ frL).all (covered (σ2 true) [] (c1098 false) (c1145 false)) = true := by
  decide +kernel

/-- The second stage's half-rows. -/
theorem lan2 (mul : Bool) :
    L2.all (entryOk 120 radix4Schedule 4 L1 (ghS 120) (σ2 mul) twQ (fq 1 mul)) = true := by
  cases mul <;> decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Quad
