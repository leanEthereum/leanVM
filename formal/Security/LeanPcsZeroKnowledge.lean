module

public import Security.LeanPcsCompleteness

/-!
# leanPCS: zero knowledge

The end statement on the zero knowledge of leanPCS's honest prover in the zero-knowledge layout
(`Prover.Zk`, `Spec/Schemes/LeanPcsProver.lean`) in the random-permutation model
(`Probability.lean`), `LeanPcs.ZeroKnowledge`.

A distinguisher chooses the data, sees the honest commitment to it in the layout, chooses a data
point, sees the honest opening there, and outputs a bit; it queries `π` and `π⁻¹` throughout. In
the ideal world a simulator answers every one of its calls of `π` and `π⁻¹`, and makes the
commitment and the proof without the data: it is given the size of the data, the rate exponent,
the point and the claim's value, which the data fixes. The two worlds' probabilities of the bit
`true` differ by at most the bound. The statement covers one opening of a commitment.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The distinguisher -/

/-- **A distinguisher's choice**: the number of variables of the data, a rate exponent and the
data; from the commitment, the data point and how to decide from the opening, `none` when the
honest prover made no proof. -/
structure ZeroKnowledgeChoice where
  n : Nat
  logInvRate : Nat
  data : Vector K (2 ^ n)
  choosePoint : Commitment → Rpm.Comp (Vector E n × (Option Proof → Rpm.Comp Bool))

/-- A distinguisher in the random-permutation model: a computation of the model that outputs its
choice. -/
abbrev ZeroKnowledgeDistinguisher : Type := Rpm.Comp ZeroKnowledgeChoice

/-- **The distinguisher makes at most `Q` calls of `π` and `π⁻¹` on every path**, over its three
phases together: its choice, the choice of the point, and the decision. -/
def ZeroKnowledgeDistinguisher.CallsAtMost (distinguisher : ZeroKnowledgeDistinguisher)
    (Q : Nat) : Prop :=
  distinguisher.QueryCostWithin Rpm.permutationCallCost Q fun choice rest ↦
    ∀ commitment, (choice.choosePoint commitment).QueryCostWithin Rpm.permutationCallCost rest
      fun (_, decide) left ↦ ∀ proof, (decide proof).QueryCostAtMost Rpm.permutationCallCost left

/-! ## The real world -/

/-- **The real world**: the distinguisher's choice; if the layout is admitted (`ZkValid`), the
honest commitment to the data with fresh uniform tables (`Prover.Zk.commit`), the distinguisher's
point, the honest opening there (`Prover.Zk.prove`), and the distinguisher's bit, all over `π`
(`Rpm.queryPermutation`). False if the layout is not admitted or no commitment is made. -/
def realWorld (distinguisher : ZeroKnowledgeDistinguisher) : Rpm.Comp Bool := do
  let choice ← distinguisher
  if ZkValid choice.n choice.logInvRate then
    let masks ← Rpm.liftCoins (draws zkAttempts (uniformTable (choice.n + 2)))
    match ← Prover.Zk.commit Rpm.queryPermutation choice.logInvRate choice.data masks with
    | none => pure false
    | some committed =>
      let (p, decide) ← choice.choosePoint committed.commitment
      decide (← Prover.Zk.prove Rpm.queryPermutation committed p proverFuel)
  else
    pure false

/-! ## The ideal world -/

/-- **A simulator**: its state, from `start`; how it answers a call of `π` or `π⁻¹`; the
commitment to data of `2^n` words at a rate exponent; and the opening proof of the claim that the
data takes a value at a point, or none. Each step flips coins and updates the state. It never sees
the data. -/
structure Simulator where
  State : Type
  start : State
  answer : State → Rpm.PermutationQuery → Rpm.Coins (KeccakState × State)
  commit : State → (n logInvRate : Nat) → Rpm.Coins (Commitment × State)
  prove : State → (n logInvRate : Nat) → Commitment → Vector E n → E →
    Rpm.Coins (Option Proof × State)

/-- The ideal world's queries: a coin flipped, a call of `π` or `π⁻¹` answered by the simulator. -/
def Simulator.handle (simulator : Simulator) :
    (q : Rpm.Query) → StateT simulator.State Rpm.Coins q.Answer
  | .coin n => StateT.lift (Rpm.coin n)
  | .permutation q => fun state ↦ simulator.answer state q

/-- **The ideal world**: the distinguisher's choice, its calls of `π` and `π⁻¹` answered by the
simulator; if the layout is admitted, the simulator's commitment, the distinguisher's point, the
simulator's proof of the claim of the data's value there, and the distinguisher's bit. False if
the layout is not admitted. -/
def idealWorld (simulator : Simulator) (distinguisher : ZeroKnowledgeDistinguisher) :
    Rpm.Coins Bool :=
  let run : StateT simulator.State Rpm.Coins Bool := do
    let choice ← distinguisher.interp simulator.handle
    if ZkValid choice.n choice.logInvRate then
      let commitment ← fun state ↦ simulator.commit state choice.n choice.logInvRate
      let (p, decide) ← (choice.choosePoint commitment).interp simulator.handle
      let value := multilinearEval (choice.data.toList.map ofK) p.toList
      let proof ← fun state ↦
        simulator.prove state choice.n choice.logInvRate commitment p value
      (decide proof).interp simulator.handle
    else
      pure false
  run.run' simulator.start

/-! ## Zero knowledge -/

/-- **The zero-knowledge bound** for `Q` calls of `π` and `π⁻¹`: `2^-128` for each call of the
distinguisher and each of the at most `2^52` calls of the honest prover, and `(Q + 2^82)² · 2^-508`
for building Keccak-256, SHAKE256-320 and Keccak-f[1600] from one permutation:
`(Q + 2^52) / 2^128 + (Q + 2^82)² / 2^508`. -/
def zeroKnowledgeBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 52) / 2 ^ 128 + ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508

/-- **Zero knowledge in the random-permutation model**, for the simulator `simulator`: for a
distinguisher of at most `Q` calls of `π` and `π⁻¹` on every path (`CallsAtMost`, its coins free),
the probabilities that it outputs `true` in the real world, against the lazily sampled permutation,
and in the ideal world differ by at most `zeroKnowledgeBound Q`. -/
def ZeroKnowledge (simulator : Simulator) : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat),
    distinguisher.CallsAtMost Q →
    Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true) -
        Rpm.Pr (idealWorld simulator distinguisher) (· = true) ≤ zeroKnowledgeBound Q ∧
      Rpm.Pr (idealWorld simulator distinguisher) (· = true) -
        Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true) ≤ zeroKnowledgeBound Q

end LeanPcs

end
