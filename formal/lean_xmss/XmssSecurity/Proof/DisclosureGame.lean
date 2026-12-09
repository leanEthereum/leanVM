module

public import XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.VisibleChains
import all XmssSecurity.Proof.VerifiedQueries
import LeanXmss.Codec

/-!
# A stateful caller for the hidden chain experiment

The signer and ordinary hash calls share one backing oracle. The caller retains the
complete signing log and the smallest disclosed depth of each chain. The adversary's
direct calls and final verification share a single blind-probe budget.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation Verification VerifierWitness OracleComp OracleSpec
open Common Common.SufCma DerivationTable

structure DisclosureState where
  depths : Depths
  log : QueryLog (SigningRequest →ₒ Option Signature)

/-- Interpret a single adversary or verifier hash call. The blind cell operation
can select an ordinary hash action, which is then run against the shared cache. -/
noncomputable def maskedHash (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (depth : Depths) (x : HashInput) : OracleComp DisclosureSpec HashOutput := do
  let act ← simulateQ (fun t ↦ liftM (DisclosureSpec.query (.inr t)) :
    QueryImpl (CellAccess Position) (OracleComp DisclosureSpec)) (physicalProbe p ends high depth x)
  simulateQ backingHash act

theorem maskedHash_cost (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (depth : Depths) (x : HashInput) : QueryCostAtMost (maskedHash p ends high depth x) disclosureCost 1 := by
  unfold maskedHash
  apply QueryCostAtMost.bind (a := 1) (b := 0)
  · apply isWeightBound_simulateQ _ probeCost disclosureCost _ (physicalProbe_cost ..)
    exact fun t ↦ isWeightBound_query (spec := DisclosureSpec) disclosureCost (.inr t)
  · exact backingHash_zero

/-- A signing response and its depth update are delivered together, including on
repeated requests. Every response, including failure, is appended to the signing log. -/
noncomputable def disclosureOracle (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) : QueryImpl (World + (SigningRequest →ₒ Option Signature))
      (StateT DisclosureState (OracleComp DisclosureSpec)) := fun t s ↦ match t with
  | .inl (.inl n) => (fun v ↦ (v,s)) <$> (liftM (DisclosureSpec.query (.inl (.inl n))) : OracleComp _ _)
  | .inl (.inr x) => (fun v ↦ (v,s)) <$> maskedHash p ends high s.depths x
  | .inr r => (fun (v,d) ↦ (v,⟨d,s.log ++ [⟨r,v⟩]⟩)) <$> disclosureSign p ends bases r s.depths

/-- Only a physical chain address can generate a hidden-predecessor probe. -/
noncomputable def chainFee (p : PublicParameter) (x : HashInput) : Nat :=
  if (decodeProbe p x).isSome then 1 else 0

private theorem chainFee_le (p : PublicParameter) (x : HashInput) : chainFee p x ≤ 1 := by
  unfold chainFee
  split <;> decide

private theorem chainFee_domain (p : PublicParameter) (d : HashDomain) (xs : HashInput) :
    chainFee p (thInput p (hashDomainFields d) xs) ≤ domainPrice 0 1 0 0 d := by
  have zero (h : (hashDomainFields d).tag ≠ 1) : chainFee p (thInput p (hashDomainFields d) xs) = 0 := by
    unfold chainFee
    cases dec : decodeProbe p (thInput p (hashDomainFields d) xs) with
    | none => rfl
    | some pair =>
      obtain ⟨a,v⟩ := pair
      exact (chainInput_ne_other_domain _ _ _ _ _ _ _ h ((decodeProbe_eq_some ..).1 dec)).elim
  cases d with
  | chain => exact chainFee_le ..
  | leaf => exact (zero (by decide : (2 : BitVec 5) ≠ 1)).le
  | node => exact (zero (by decide : (3 : BitVec 5) ≠ 1)).le
  | message => exact (zero (by decide : (12 : BitVec 5) ≠ 1)).le

private noncomputable abbrev chainCalls (p : PublicParameter) : (World + (SigningRequest →ₒ Option Signature)).Domain → Nat
  | .inl (.inr x) => chainFee p x
  | _ => 0

private theorem step_cost (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (t) (s : DisclosureState) :
    QueryCostAtMost (((disclosureOracle p ends high bases) t).run s) disclosureCost (chainCalls p t) := by
  rcases t with (n | x) | r
  · exact isWeightBound_map _ (isWeightBound_query (spec := DisclosureSpec) disclosureCost (.inl (.inl n)))
  · apply isWeightBound_map
    change QueryCostAtMost _ disclosureCost (chainFee p x)
    cases dec : decodeProbe p x with
    | some pair => simpa [chainFee,dec] using maskedHash_cost p ends high s.depths x
    | none =>
      unfold maskedHash physicalProbe
      simp only [dec, simulateQ_pure, pure_bind]
      simpa [chainFee, dec] using backingHash_zero (oracleHashWithHash x)
  · exact isWeightBound_map _ (disclosureSign_zero ..)

/-- Full cell caller: key generation, adaptive adversary, logged signer, and the
submitted signature's verification. No hidden predecessor table is an argument. -/
noncomputable def disclosureGame (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) : OracleComp DisclosureSpec Bool := do
  let root ← simulateQ backingHash (endpointTree p ends logLifetime 0)
  let pk := PublicKeyFields.toPublicKey ⟨root,p⟩
  let ((f,ok),s) ← (simulateQ (disclosureOracle p ends high bases)
    (submitAndVerify a pk)).run ⟨initialDepths,[]⟩
  return RandomPermutationModel.sufCmaScheme.winningCondition (s.log.map Rpm.SufCma.logEntry) f && ok

/-- The verifier makes at most 69 chain probes. Its message, leaf and Merkle
calls do not access a concealed predecessor, even on a rejecting path. -/
theorem verifyWithHash_chainFee (pk : PublicKeyFields) (m : Message) (sig : SignatureFields) :
    QueryCostAtMost (spec := HashSpec) (verifyWithHash (m := OracleComp HashSpec) pk m sig)
      (chainFee pk.parameter) 69 :=
  verifyWithHash_prices _ 0 1 0 0 pk m sig (chainFee_domain pk.parameter)

/-- Only chain addresses consume the hidden-probe budget during the adversary
and verifier phases. Honest signing costs zero on every path. -/
theorem disclosureGame_cost (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) (q : Nat)
    (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    QueryCostAtMost (disclosureGame p ends high bases a) disclosureCost (q+69) := by
  unfold disclosureGame
  refine ((backingHash_zero _).bind (b := q+69) ?_).mono (by omega)
  intro root
  rw [bind_pure_comp]
  apply isWeightBound_map
  apply isWeightBound_run_simulateQ _ _ _ (step_cost p ends high bases)
  unfold submitAndVerify
  apply QueryCostAtMost.bind (a := q) (b := 69)
  · apply (direct _).mono_weight
    rintro ((n | x) | r)
    · exact le_rfl
    · exact chainFee_le p x
    · exact le_rfl
  · intro f
    rw [bind_pure_comp]
    apply isWeightBound_map
    apply isWeightBound_simulateQ _ (chainFee p) (chainCalls p)
    · exact fun t ↦ isWeightBound_query (chainCalls p) (.inl (.inr t))
    · rw [PublicKeyFields.toPublicKey_fields]
      exact verifyWithHash_chainFee ⟨root,p⟩ f.message f.signature.fields

end LeanXmss.ProgrammedChains
end
