module

public import XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.PackedOpeningGame

/-!
# Installed oracle for the packed signing transcript

After endpoint key generation, the public root and authentication paths depend only on
the setup cache. Each successful request returns its selected openings on the requested leaf.
-/

public section
namespace XmssSecurity.Bridge
open OracleComp OracleSpec Seeded LeanXmss.ProgrammedChains LeanXmss.VerifierWitness
set_option backward.isDefEq.respectTransparency false

abbrev PackedLog := QueryLog SigningSpec

/-- The authentication siblings are determined before the first signing request. -/
noncomputable def signingContext (p root : PublicParameter) (ends : Ends)
    (rnd : RandomizerOutputs) (c : QueryCache HashSpec) : SigningContext where
  root := root
  bases k m := (rnd ⟨k,m⟩).extractLsb' 0 randomnessBits
  path k h := evalWithAnswerFn (Concrete.replayHash c)
    (endpointNode p ends h.val (Concrete.authenticationPathNode k h))

abbrev backing : QueryImpl HashSpec (OracleComp OracleWorld) := fun t => Common.hq t

/-- The hash-only signer evaluates the packed search and assembles the public path with
the chain values at the signed digits. -/
noncomputable def openingSign (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (ctx : SigningContext) (req : SignRequest) : OracleComp HashSpec (Option Signature) :=
  (Option.map fun (rho,d) => (⟨rho,fun i => opening u ends req.leafIndex i (d i),ctx.path req.leafIndex⟩ : Signature)) <$>
    packedSelection p ctx.root req.leafIndex req.message (ctx.bases req.leafIndex req.message) signingAttemptLimit 0

private theorem installed_signFrom (p root : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (c : QueryCache HashSpec)
    (k : LeafIndex) (m : Message) (base : Randomness) (n t : Nat) :
    simulateQ (installed p u ends high) (tableSignFrom (m := OracleComp HashSpec) base
      (openingKey p root u ends (Concrete.replayHash c)) k m n t) =
      (Option.map fun (rho,d) => Concrete.precomputedSignWithEncoding
        (openingKey p root u ends (Concrete.replayHash c)) k rho d) <$> packedSelection p root k m base n t := by
  induction n generalizing t with
  | zero => simp only [tableSignFrom, packedSelection, simulateQ_pure, map_pure, Option.map_none]
  | succ n ih =>
    rw [tableSignFrom, packedSelection, simulateQ_bind, Concrete.precomputedSignAttempt, simulateQ_bind, map_bind]
    simp only [bind_assoc]
    change (simulateQ (installed p u ends high) (Concrete.encodingHash (m := OracleComp HashSpec) p root k m _) >>= _) = _
    rw [← messageDigest_eq, installed_message, messageDigest_eq]
    apply bind_congr
    intro dig
    cases hd : TargetSum.decodeDigest dig with
    | none => simpa only [hd,simulateQ_pure,pure_bind] using ih (t+1)
    | some d => simp only [simulateQ_pure,pure_bind,map_pure,Option.map_some]

/-- The installed oracle runs signing with its actual packed query inputs and outputs,
including every rejected randomizer before the selected one. -/
theorem installed_sign (p root : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (rnd : RandomizerOutputs) (c : QueryCache HashSpec) (req : SignRequest) :
    simulateQ (installed p u ends high) (tableSign (m := OracleComp HashSpec) rnd
      (openingKey p root u ends (Concrete.replayHash c)) req.leafIndex req.message) =
      openingSign p u ends (signingContext p root ends rnd c) req :=
  installed_signFrom p root u ends high c req.leafIndex req.message _ signingAttemptLimit 0

/-- The writer records signing responses while the installed oracle answers direct queries. -/
noncomputable def openingOracle (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext) :
    QueryImpl (OracleWorld + SigningSpec) (WriterT PackedLog (OracleComp OracleWorld)) :=
  (show QueryImpl OracleWorld (OracleComp OracleWorld) from installedWorld p u ends high).liftTarget (WriterT PackedLog (OracleComp OracleWorld)) +
    QueryImpl.withLogging (spec := SigningSpec) (fun req => simulateQ backing (openingSign p u ends ctx req))

theorem logged_oracles (p root : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (rnd : RandomizerOutputs) (c : QueryCache HashSpec) :
    (installedWorld p u ends high).writerTMapBase (forwardOracles +
      signingOracle (tableScheme rnd) (openingKey p root u ends (Concrete.replayHash c))) =
      openingOracle p u ends high (signingContext p root ends rnd c) := by
  funext t
  apply WriterT.ext
  cases t with
  | inl t =>
    simp only [openingOracle, QueryImpl.writerTMapBase_apply, QueryImpl.add_apply_inl,
      forwardOracles, QueryImpl.liftTarget_apply, WriterT.run_monadLift', Common.SufCma.run_liftM_query_writer, simulateQ_map, simulateQ_spec_query]
    rfl
  | inr req =>
    simp only [openingOracle, QueryImpl.writerTMapBase_apply, QueryImpl.add_apply_inr,
      signingOracle, QueryImpl.run_withLogging_apply, simulateQ_bind, simulateQ_pure]
    change (simulateQ (installedWorld p u ends high) ((liftM (tableSign (m := OracleComp HashSpec) rnd _ _ _)) : OracleComp OracleWorld _) >>= _) = _
    rw [installedWorld_hash, installed_sign]

/-- Evaluation on real chain values erases the disclosure state from each signing reply. -/
theorem signing_reply (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (ctx : SigningContext) (req : SignRequest) (d : Depths) :
    Prod.fst <$> simulateQ (atTable u) (disclosureSign p ctx.root ends req.leafIndex req.message
      (ctx.bases req.leafIndex req.message) signingAttemptLimit 0 (ctx.path req.leafIndex) d) =
      simulateQ backing (openingSign p u ends ctx req) :=
  disclosureSign_reply ..

end XmssSecurity.Bridge
end
