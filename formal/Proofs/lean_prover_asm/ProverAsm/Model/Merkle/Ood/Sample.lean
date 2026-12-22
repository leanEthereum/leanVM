module

public import ProverAsm.Model.RingSwitch.Prove
public import Spec.Prover.Prove

/-!
# The level-0 commitment's OOD sample, as the Rust takes it

`ood_sample(ps, stack, log_n)` (`crates/prover/pcs/src/ood.rs`): sample the point's `log_n`
coordinates (`sample_vec`), evaluate the stack's multilinear there (`mle_eval_par`), send the value
(`add_scalar`), and return the claim `StackClaim::Point { offset: 0, low_point, value }`. The stack
is the committed lanes only, a prefix of the `2^log_n`-word stack, which is zero past it.

`oodSample` is that function as a script (the transcript's moves, `Script.sampleN` and
`Script.sendE`), over the evaluation `mle` it calls. `oodSample_eq` proves it the specification's
`oodFast` on the whole stack, given that `mle` is the multilinear extension of the stack padded with
zeros to `2^|point|` words: lane B's `ProverAsm.Mle.mleEvalPar_eq` proves it for
`mle = ProverAsm.Mle.mleEvalPar threads`, in that shape (its `padTable stack point.length` is the
`Array.ofFn` of the hypothesis).
-/

@[expose] public section

namespace ProverAsm.Model.Merkle

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.RingSwitch

/-- `StackClaim::Point`: the claim's offset in the stack, its point and its value. -/
structure PointClaim where
  offset : Nat
  lowPoint : List E
  value : E

/-- `ood_sample(ps, stack, log_n)`, `mle` the evaluation `mle_eval_par`: the point, the stack's
value there sent, and the claim at offset `0`. -/
def oodSample (mle : Array K → List E → E) (stack : Array K) (logN : Nat) : Script PointClaim :=
  (Script.sampleN logN).bind fun lowPoint ↦
  let value := mle stack lowPoint
  (Script.sendE value).bind fun _ ↦ .ret ⟨0, lowPoint, value⟩

/-- **The OOD sample is the specification's `oodFast`** on the whole stack `full` of `2^μ` words,
of which `stack` holds a prefix (zero past it), when `mle` evaluates the zero-padded stack. -/
theorem oodSample_eq (mle : Array K → List E → E) (stack full : Array K) (μ : Nat)
    (hfull : full.size = 2 ^ μ) (hprefix : ∀ i, full.getD i 0 = stack.getD i 0)
    (hmle : ∀ z : List E, z.length = μ →
      mle stack z = mleK (Array.ofFn (n := 2 ^ z.length) fun i ↦ stack.getD i 0) z) :
    oodSample mle stack μ = (oodFast μ full).bind fun r ↦ .ret ⟨0, r.1, r.2⟩ := by
  rw [oodSample, oodFast, Script.bind_assoc]
  refine sampleN_bind_congr _ _ _ fun z hz ↦ ?_
  have hpad : (Array.ofFn (n := 2 ^ z.length) fun i ↦ stack.getD i 0) = full := by
    refine Array.ext (by rw [Array.size_ofFn, hfull, hz]) fun i h1 h2 ↦ ?_
    rw [Array.getElem_ofFn, ← hprefix, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2,
      Option.getD_some]
  show Script.send _ (Script.ret _) = Script.send _ (Script.ret _)
  rw [hmle z hz, hpad]

end ProverAsm.Model.Merkle

end
