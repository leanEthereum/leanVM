module

public import X86.Pilot.StackOpenModel

/-!
# `pcs::stack_open::commit`'s out-of-domain sample: the model

`commit(ps, stack, log_n, log_inv_rate)` (`crates/stable_prover/pcs/src/stack_open.rs`) after `add_root`:
`grind(OOD_GRINDING_BITS)`, `low_point = sample_vec(log_n)`, `add_scalar(eq_sums(&low_point, &[stack])[0])`, then
the `Committed` holding `StackClaim { offset: 0, low_point }`. `eqSums` is `eq_sums`'s model, `mk` builds the
`Committed` from the point (its `prover_data` is `whir::commit`'s of the same arguments, fixed by the caller).
-/

namespace X86.Model.Pcs.StackOpen

open X86.Model X86.Pilot.StackOpenModel

@[expose] public section

/-- `OOD_GRINDING_BITS`. -/
def oodBits : Nat := 15

/-- **`commit`'s out-of-domain sample**, `stack` the committed words, `logN` the stack's variables. -/
def ood {Cm : Type} (eqSums : List V → List (List (BitVec 64)) → List V) (mk : List V → Cm)
    (stack : List (BitVec 64)) (logN : Nat) : Mv Cm :=
  (Mv.grindE oodBits).bind fun _ => (Mv.sampleN logN).bind fun z =>
    (Mv.sendE ((eqSums z [stack]).getD 0 0)).bind fun _ => .ret (mk z)

end

end X86.Model.Pcs.StackOpen
