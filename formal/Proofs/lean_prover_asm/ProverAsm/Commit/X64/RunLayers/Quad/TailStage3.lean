module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailStageKit
public meta import ProverAsm.Commit.X64.RunLayers.Quad.TailStageKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: a group's last lanes, the third stage (`c1145`, twiddle `2`), into `c1181 s false`, or with `r ≥ 4` into `c1181 s true`

Its walks, two leaves each (the stage skipped or multiplied), and their edges.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure3 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

sym_walk w1145s := run code (jumpTable code) (cutsFor (c1145 true).ret) (c1145 true).i (c1145 true).S
sym_walk w1145n := run code (jumpTable code) (cutsFor (c1145 false).ret) (c1145 false).i (c1145 false).S

theorem e1145sk : edgeOkF 18 (σ3 false) (c1145 true) (c1181 true false) 13 w1145s.S0 frL = true := by
  decide +kernel
theorem v1145sk : (frD ++ frL).all (covered (σ3 false) [] (c1145 true) (c1181 true false)) = true := by
  decide +kernel
theorem b1145sk : edgeOkF 18 (σ3 false ++ chσ) (c1145 true) (c1181 true true) 13 w1145s.S0 frL = true := by
  decide +kernel
theorem u1145sk : (frD ++ frL).all (covered (σ3 false ++ chσ) [] (c1145 true) (c1181 true true)) = true := by
  decide +kernel
theorem e1145sm : edgeOkF 18 (σ3 true) (c1145 true) (c1181 true false) 13 w1145s.S1 frL = true := by
  decide +kernel
theorem v1145sm : (frD ++ frL).all (covered (σ3 true) [] (c1145 true) (c1181 true false)) = true := by
  decide +kernel
theorem b1145sm : edgeOkF 18 (σ3 true ++ chσ) (c1145 true) (c1181 true true) 13 w1145s.S1 frL = true := by
  decide +kernel
theorem u1145sm : (frD ++ frL).all (covered (σ3 true ++ chσ) [] (c1145 true) (c1181 true true)) = true := by
  decide +kernel
theorem e1145nk : edgeOkF 18 (σ3 false) (c1145 false) (c1181 false false) 13 w1145n.S0 frL = true := by
  decide +kernel
theorem v1145nk : (frD ++ frL).all (covered (σ3 false) [] (c1145 false) (c1181 false false)) = true := by
  decide +kernel
theorem b1145nk : edgeOkF 18 (σ3 false ++ chσ) (c1145 false) (c1181 false true) 13 w1145n.S0 frL = true := by
  decide +kernel
theorem u1145nk : (frD ++ frL).all (covered (σ3 false ++ chσ) [] (c1145 false) (c1181 false true)) = true := by
  decide +kernel
theorem e1145nm : edgeOkF 18 (σ3 true) (c1145 false) (c1181 false false) 13 w1145n.S1 frL = true := by
  decide +kernel
theorem v1145nm : (frD ++ frL).all (covered (σ3 true) [] (c1145 false) (c1181 false false)) = true := by
  decide +kernel
theorem b1145nm : edgeOkF 18 (σ3 true ++ chσ) (c1145 false) (c1181 false true) 13 w1145n.S1 frL = true := by
  decide +kernel
theorem u1145nm : (frD ++ frL).all (covered (σ3 true ++ chσ) [] (c1145 false) (c1181 false true)) = true := by
  decide +kernel

/-- The third stage's half-rows. -/
theorem lan3 (mul : Bool) :
    L3.all (entryOk 120 radix4Schedule 4 L2 (ghS 120) (σ3 mul) twQ (fq 2 mul)) = true := by
  cases mul <;> decide +kernel
theorem lan3B (mul : Bool) :
    L3.all (entryOk 120 radix4Schedule 4 L2 (ghS 120) (σ3 mul ++ chσ) twQ (fq 2 mul)) = true := by
  cases mul <;> decide +kernel

/-- The stages' edges' ghosts. -/
theorem keys_st (mul : Bool) : (∀ q ∈ σ1 mul, 120 ≤ q.1) ∧ (∀ q ∈ σ2 mul, 120 ≤ q.1) ∧
    (∀ q ∈ σ3 mul, 120 ≤ q.1) ∧ (∀ q ∈ σ3 mul ++ chσ, (64 ≤ q.1 ∧ q.1 < 68) ∨ 120 ≤ q.1) ∧
    (∀ j < 4, sv (σ3 mul ++ chσ) (64 + j) = a8 (42 + j)) := by
  cases mul <;> decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Quad
