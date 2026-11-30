module

public import Pcs.Statement.Parameters
public import Common.Statement.Verifier.Script

/-!
# A sumcheck prover

The prover's language (`Script`) is `Common.Statement.Verifier.Script`'s; a sumcheck prover in it,
with the wire format and the grinds of the deployed transcript.
-/

@[expose] public section

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Protocol.Compile

/-- The coefficients the wire carries, as the verifier's `sumcheckRoundPoly` rebuilds them: all but
the linear one in plain mode (`none`), all but the constant one in equality mode (`some r`). -/
def wire : Option E → List E → List E
  | none, c => c.headD 0 :: c.drop 2
  | some _, c => c.drop 1

/-- The grind after a round polynomial of these coefficients in the round's mode, for its degree,
the equality factor included (`add_round_poly`, `crates/fiat_shamir_prover/src/transcript.rs`). -/
def roundGrind (mode : Option E) (c : List E) : ℕ :=
  grindingBits (c.length - 1 + if mode.isSome then 1 else 0)

/-- **A stateful sumcheck prover**: per round the coefficients `round st` (constant first) on the
wire in the round's mode and the grind for their degree, then the challenge `c`, the state
becoming `fold st c`; the challenges in order, and the last state. -/
def sumcheckBy {σ : Type} (round : σ → List E) (fold : σ → E → σ) :
    List (Option E) → σ → Script (List E × σ)
  | [], st => .ret ([], st)
  | mode :: modes, st =>
    (Script.sendList (wire mode (round st))).bind fun _ ↦
    (Script.grindBits (roundGrind mode (round st))).bind fun _ ↦ Script.sampleE.bind fun c ↦
      (sumcheckBy round fold modes (fold st c)).bind fun r ↦ .ret (c :: r.1, r.2)

end LeanVM.Prover

end
