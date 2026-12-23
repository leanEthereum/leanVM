module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.PathB
public import ProverX64V3Clmul.Mle.MleEval.PathC

/-!
# `mle_eval`'s contract (x86-64)

`mleEval_spec`: `MleEvalSpec`, from `mle_eval`'s entry (`head`) through its three paths, no
coordinate (`pathA`), one or two (`pathB`), three or more (`pathC`), under its callees' contracts
(`malloc`, `free`, `fold_ladder`, and `packed_eq` for every worker's dispatch), with
`evalStack Sc` bytes of stack, from a runtime state whose live blocks have a byte (`LivePos`).
`RtPre` gives `LivePos` once `LiveMapped` states `0 < b.2` (lane A's item A1); until then the
contract is stated for those states (`mleEval_spec`), not as `MleEvalSpec` itself.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalPre MleEvalParPost)
open ProverX64V3Clmul.Field.MultilinearMleEval (code)
open ProverX64V3Clmul.Mle.FillTab (mleDisp)
open ProverX64V3Clmul.Mle.FoldLadder (FoldLadderSpec)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqSpec)

public section

variable [Host] {k : Nat}

/-- **`mle_eval`'s contract**: `MleEvalSpec`'s, from a runtime state whose live blocks have a byte. -/
theorem mleEval_spec (hp : Placed code k) {rt : Runtime} {S Sc : Nat} {cell : BitVec 64}
    (hPE : ∀ T pool wp w0 (sc : Scratches), PackedEqSpec rt Sc (mleDisp T pool wp cell w0 sc))
    (hmal : MallocSpec rt Sc) (hfold : FoldLadderSpec rt Sc) (hfree : FreeSpec rt Sc)
    (hS : evalStack Sc ≤ S) (hSc : 160 ≤ Sc) :
    ∀ σ T pool wp (sc : Scratches) table point, LivePos σ →
      SpecOrStop (Kraken.label! ProverAsm.Contract.Commit.MleEvalPar.mleEvalLabel)
        (MleEvalPre rt S σ T pool wp cell sc table point)
        (MleEvalParPost rt S σ T pool wp cell sc table point) := by
  intro σ T pool wp sc table point hpos m0 hpre
  have hpre0 := hpre
  obtain ⟨-, hal, hrt, -, -, -, -, hpl, hle, -⟩ := hpre0
  unfold evalStack at hS
  have hst := hrt.1
  have hst160 : StackOk m0 160 := ⟨by have := hst.1; omega, hst.2.1, fun i hi ↦ by
    have := hst.2.2 (S - 160 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 160 + i) =
      rspOf m0 - BitVec.ofNat 64 160 + BitVec.ofNat 64 i by bv_omega] at this⟩
  obtain ⟨w0, hw0, hlt⟩ := hpre.parts.worker
  exact head hp hst160 hal (by rw [hpl]; exact hle) (fun _ h ↦ .inr h)
    (fun _ H h0 ↦ pathA hp (by omega) hpre H h0)
    (fun _ H h1 h2 ↦ pathB hp hmal hfold (by omega) hpre H h1 h2)
    (fun _ H h3 ↦ pathC hp (hPE T pool wp w0 sc) hmal hfold hfree hS hSc hpos hpre hw0 hlt H h3)

end

#guard_axioms ProverX64V3Clmul.Mle.MleEval.mleEval_spec

end ProverX64V3Clmul.Mle.MleEval
