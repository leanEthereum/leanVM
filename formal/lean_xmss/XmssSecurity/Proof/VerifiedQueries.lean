module

public import XmssSecurity.Proof.TableHashGame
public import XmssSecurity.Proof.HashVerifierCost

/-!
# The forgery and its verification on one hash-query transcript

The verifier uses the same hash oracle as the adversary. Moving its queries inside the
logged phase leaves the signing log intact, and increases the budget for direct hash queries
by at most 103.
-/

public section
namespace LeanXmss.DerivationTable

open OracleComp OracleSpec Common Common.SufCma Verification

private abbrev Calls := World + (SigningRequest →ₒ Option Signature)
private abbrev Log := QueryLog (SigningRequest →ₒ Option Signature)
private def forwardHash : QueryImpl HashSpec (OracleComp Calls) :=
  fun t ↦ liftM (Calls.query (.inl (.inr t)))

/-- Run the adversary and verify its submitted bytes, returning the forgery and the verifier bit. -/
def submitAndVerify (a : HashAdversary) (pk : PublicKey) :
    OracleComp (World + (SigningRequest →ₒ Option Signature)) (Forgery × Bool) := do
  let f ← a pk
  let ok ← simulateQ forwardHash (verifyWithHash pk.fields f.message f.signature.fields)
  return (f, ok)

/-- Charge direct hash queries according to their physical header. Coins and
signing requests cost zero in both domain counts. -/
noncomputable def directFee (p : PublicParameter) (msg other : Nat) : (World + (SigningRequest →ₒ Option Signature)).Domain → Nat
  | .inl (.inr t) => verifierFee p msg other t
  | _ => 0

/-- A weighted budget for the adversary extends to its submitted forgery with
one message fee and 102 structural fees. The leaf can depend on all prior answers. -/
theorem submitAndVerify_weighted (a : HashAdversary) (pk : PublicKey) (q msg other : Nat)
    (bound : QueryCostAtMost (a pk) (directFee pk.fields.parameter msg other) q) :
    QueryCostAtMost (submitAndVerify a pk) (directFee pk.fields.parameter msg other) (q + (msg + 102*other)) := by
  apply bound.bind
  intro f
  rw [bind_pure_comp]
  apply isWeightBound_map
  apply isWeightBound_simulateQ forwardHash (verifierFee pk.fields.parameter msg other)
  · exact fun t ↦ isWeightBound_query (directFee pk.fields.parameter msg other) (.inl (.inr t))
  · exact verifyWithHash_weighted ..

/-- Under the ordinary direct-query budget, the submitted execution has at
most `q+1` message-header queries and at most `q+102` other direct hashes. -/
theorem submitAndVerify_partition (a : HashAdversary) (pk : PublicKey) (q : Nat)
    (direct : QueryCostAtMost (a pk) advHashCalls q) :
    QueryCostAtMost (submitAndVerify a pk) (directFee pk.fields.parameter 1 0) (q+1) ∧
    QueryCostAtMost (submitAndVerify a pk) (directFee pk.fields.parameter 0 1) (q+102) := by
  have bound (m n : Nat) (hm : m ≤ 1) (hn : n ≤ 1) :
      QueryCostAtMost (a pk) (directFee pk.fields.parameter m n) q := by
    apply direct.mono_weight
    rintro ((coin | x) | req)
    · exact le_rfl
    · exact verifierFee_le _ _ _ _ 1 hm hn
    · exact le_rfl
  exact ⟨submitAndVerify_weighted _ _ _ 1 0 (bound 1 0 le_rfl (by decide)),
    submitAndVerify_weighted _ _ _ 0 1 (bound 0 1 (by decide) le_rfl)⟩

/-- Every path pays for at most the adversary budget and 103 verification hashes. -/
theorem submitAndVerify_cost (a : HashAdversary) (pk : PublicKey) (q : Nat)
    (h : QueryCostAtMost (a pk) advHashCalls q) :
    QueryCostAtMost (submitAndVerify a pk) advHashCalls (q+103) := by
  apply h.bind
  intro f
  rw [bind_pure_comp]
  apply isWeightBound_map
  apply isWeightBound_simulateQ forwardHash (fun _ ↦ 1) advHashCalls
  · exact fun t ↦ isWeightBound_query advHashCalls (.inl (.inr t))
  · exact verifyWithHash_cost ..

/-- Supply the shared hash and record the table signer's requests and replies. -/
abbrev logging (v : Values) :=
  QueryImpl.ofLift World (WriterT (QueryLog (SigningRequest →ₒ Option Signature)) (OracleComp World)) +
    signingOracle (hashScheme v) ()

private theorem forward_run (v : Values) {α : Type} (x : OracleComp HashSpec α) :
    (simulateQ (logging v) (simulateQ forwardHash x)).run =
      (·, (∅ : Log)) <$> (liftM x : OracleComp World α) := by
  rw [← QueryImpl.simulateQ_compose]
  exact run_simulateQ_writer_of_run (L := Log) (spec := HashSpec) _
    (fun t ↦ (liftM (World.query (.inr t)) : OracleComp World HashSig.HashOutput)) (fun _ ↦ rfl) x

/-- Moving the verifier into the logged phase preserves the game, including the check on failed
and repeated signing requests. -/
theorem romGame_eq_submitAndVerify (v : Values) (a : HashAdversary) :
    romGame (hashScheme v) a = (do
      let seed ← liftM (hashScheme v).sample
      let (pk, _) ← liftM ((hashScheme v).keygen seed)
      let ((f, ok), log) ← (simulateQ (logging v) (submitAndVerify a pk)).run
      return (hashScheme v).win log f && ok) := by
  unfold romGame
  congr 1
  funext seed
  congr 1
  funext pair
  rcases pair with ⟨pk, ⟨⟩⟩
  simp only [submitAndVerify, simulateQ_bind, WriterT.run_bind', bind_assoc]
  apply bind_congr
  rintro ⟨f,log⟩
  simp only [forward_run, bind_map_left, simulateQ_pure, WriterT.run_pure, pure_bind,
    bind_assoc, hashScheme_verify]
  apply bind_congr
  intro ok
  simp [Prod.map]

end LeanXmss.DerivationTable
end
