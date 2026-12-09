module

public import XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.VisibleChains
import XmssSecurity.Proof.ForgeryCases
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
open Common Common.SufCma

structure DisclosureState where
  depths : Depths
  log : QueryLog XmssSecurity.SigningSpec

/-- The independent signing data available after endpoint key generation. -/
structure SigningContext where
  root : Digest
  bases : LeafIndex → Message → Randomizer
  path : LeafIndex → Fin 32 → Digest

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
    (ctx : SigningContext) : QueryImpl (World + XmssSecurity.SigningSpec)
      (StateT DisclosureState (OracleComp DisclosureSpec)) := fun t s ↦ match t with
  | .inl (.inl n) => (fun v ↦ (v,s)) <$> (liftM (DisclosureSpec.query (.inl (.inl n))) : OracleComp _ _)
  | .inl (.inr x) => (fun v ↦ (v,s)) <$> maskedHash p ends high s.depths x
  | .inr r => (fun (v,d) ↦ (v,⟨d,s.log ++ [⟨r,v⟩]⟩)) <$> disclosureSign p ctx.root ends r.leafIndex r.message (ctx.bases r.leafIndex r.message) XmssSecurity.signingAttemptLimit 0 (ctx.path r.leafIndex) s.depths

/-- Only a physical chain address can generate a hidden-predecessor probe. -/
noncomputable def chainFee (p : PublicParameter) (x : HashInput) : Nat :=
  if (decodeProbe p x).isSome then 1 else 0

private theorem chainFee_le (p : PublicParameter) (x : HashInput) : chainFee p x ≤ 1 := by
  unfold chainFee
  split <;> decide

noncomputable abbrev chainCalls (p : PublicParameter) : (World + XmssSecurity.SigningSpec).Domain → Nat
  | .inl (.inr x) => chainFee p x
  | _ => 0

private theorem step_cost (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (ctx : SigningContext) (t) (s : DisclosureState) :
    QueryCostAtMost (((disclosureOracle p ends high ctx) t).run s) disclosureCost (chainCalls p t) := by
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

/-- Run an adaptive client, including verification, from a fresh disclosure state. All
physical queries share one hash interface, and the signing log includes failed requests. -/
noncomputable def disclosureRun {α : Type} (p : PublicParameter) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext)
    (x : OracleComp (World + XmssSecurity.SigningSpec) α) :
    OracleComp DisclosureSpec (α × DisclosureState) :=
  (simulateQ (disclosureOracle p ends high ctx) x).run ⟨initialDepths,[]⟩

/-- The stateful masked run spends at most one blind probe on each charged hash call.
This bound permits arbitrary signing schedules, including repeated leaves. -/
theorem disclosureRun_cost {α : Type} (p : PublicParameter) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext)
    (x : OracleComp (World + XmssSecurity.SigningSpec) α) (q : Nat)
    (h : QueryCostAtMost x (chainCalls p) q) :
    QueryCostAtMost (disclosureRun p ends high ctx x) disclosureCost q :=
  isWeightBound_run_simulateQ _ _ _ (step_cost p ends high ctx) h ⟨initialDepths,[]⟩

end LeanXmss.ProgrammedChains
end
