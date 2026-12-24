module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailStageKit
public meta import ProverAsm.Commit.X64.RunLayers.Quad.TailStageKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: a group's last lanes, the first stage (`c1043`, twiddle `0`)

Its walks, two leaves each (the stage skipped or multiplied), and their edges.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure3 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

sym_walk w1043s := run code (jumpTable code) (cutsFor (c1043 true).ret) (c1043 true).i (c1043 true).S
sym_walk w1043n := run code (jumpTable code) (cutsFor (c1043 false).ret) (c1043 false).i (c1043 false).S

theorem e1043sk : edgeOkF 18 (σ1 false) (c1043 true) (c1098 true) 13 w1043s.S0 frL = true := by
  decide +kernel
theorem v1043sk : (frD ++ frL).all (covered (σ1 false) [] (c1043 true) (c1098 true)) = true := by
  decide +kernel
theorem e1043sm : edgeOkF 18 (σ1 true) (c1043 true) (c1098 true) 13 w1043s.S1 frL = true := by
  decide +kernel
theorem v1043sm : (frD ++ frL).all (covered (σ1 true) [] (c1043 true) (c1098 true)) = true := by
  decide +kernel
theorem e1043nk : edgeOkF 18 (σ1 false) (c1043 false) (c1098 false) 13 w1043n.S0 frL = true := by
  decide +kernel
theorem v1043nk : (frD ++ frL).all (covered (σ1 false) [] (c1043 false) (c1098 false)) = true := by
  decide +kernel
theorem e1043nm : edgeOkF 18 (σ1 true) (c1043 false) (c1098 false) 13 w1043n.S1 frL = true := by
  decide +kernel
theorem v1043nm : (frD ++ frL).all (covered (σ1 true) [] (c1043 false) (c1098 false)) = true := by
  decide +kernel

/-- The first stage's half-rows. -/
theorem lan1 (mul : Bool) :
    L1.all (entryOk 120 radix4Schedule 4 (halfL 8) (ghS 120) (σ1 mul) twQ (fq 0 mul)) = true := by
  cases mul <;> decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Quad
