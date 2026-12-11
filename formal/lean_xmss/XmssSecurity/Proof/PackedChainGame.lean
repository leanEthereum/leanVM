module

public import XmssSecurity.Proof.PresampledChains
public import XmssSecurity.Proof.Bridge.Real

/-!
# The packed forgery game with independently sampled chains

The SHAKE table supplies one row of 72 chain starts per leaf. After key generation,
the signer, the adversary and the verifier continue with the same Keccak hash cache.
-/

public section
namespace XmssSecurity.Bridge
open OracleComp OracleSpec Seeded LeanXmss.ProgrammedChains LeanXmss.VerifierWitness
open HashSig.OverPermutation

private def uncurryStarts : (LeafIndex → ChainIndex → Digest) ≃ Starts where
  toFun v j := v j.1 j.2
  invFun u k i := u (k,i)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sampleStarts {α : Type} (client : Starts → ProbComp α) :
    (Concrete.sampleSecret >>= fun v => client (uncurryStarts v)) =ᵈ
      (($ᵗ Starts : ProbComp Starts) >>= client) := by
  let : SampleableType (LeafIndex → ChainIndex → Digest) := SampleableType.ofFintype _
  have h : Concrete.sampleSecret =ᵈ ($ᵗ (LeafIndex → ChainIndex → Digest) : ProbComp _) := by
    unfold Concrete.sampleSecret
    exact EvalDistEq.of_forall_prEvent_eq fun p =>
      SampleableType.prEvent_uniformSample_inst_irrel _ _ p
  refine (h.bind_left _).trans ?_
  rw [← bind_map_left uncurryStarts]
  exact (SampleableType.map_uniformSample_evalDistEq_of_bijective uncurryStarts.bijective).bind_left _

/-- A SHAKE table followed by any start-dependent client has the installed-chain law. -/
theorem run_shake_chains {α : Type} (p : PublicParameter)
    (client : Starts → OracleComp OracleWorld α) :
    (do let g ← $ᵗ Table
        (simulateQ romImpl (client (fun j => startsOf g p j.1 j.2))).run' ∅) =ᵈ
    (do let u ← $ᵗ (Position → Digest)
        let r ← $ᵗ (Chain → ChainRest)
        runWithChainSecrets p client u r) := by
  exact (evalDist_startsOf p _).trans ((sampleStarts _).trans (run_independent_chains p client))

/-- Run the packed signer and verifier using the log of the key-generation queries. -/
noncomputable def packedClient (a : Adversary1) (p : PublicParameter)
    (rnd : RandomizerOutputs) (v : Starts) : OracleComp OracleWorld Bool := do
  let d : Derivations := ⟨p,fun k i => v (k,i),rnd⟩
  let result ← liftM (honestRun d).withQueryLog
  gameRest (tableScheme rnd) (toModelAdversary a) (modelPublicKey d result) (modelSecretKey d result)

private theorem cleanGameAt_eq_client (a : Adversary1) (p : PublicParameter)
    (v : LeafIndex → ChainIndex → Digest) :
    cleanGameAt a p v = (do let rnd ← sampleRandomizerOutputs
                            (simulateQ romImpl (packedClient a p rnd (uncurryStarts v))).run' ∅) := by
  unfold cleanGameAt packedClient
  congr 1
  funext rnd
  rw [simulateQ_bind, lift_hash_romImpl, StateT.run'_eq, StateT.run_bind]
  simp only [StateT.run'_eq, map_bind]
  rfl

/-- The independent-chain law applies to the complete packed forgery game, including
the key-generation log from which the signer reads its chains and authentication paths. -/
theorem cleanGame_installed (a : Adversary1) :
    cleanGame a =ᵈ (do
      let p ← Concrete.samplePublicParameter
      let rnd ← sampleRandomizerOutputs
      let u ← $ᵗ (Position → Digest)
      let r ← $ᵗ (Chain → ChainRest)
      runWithChainSecrets p (packedClient a p rnd) u r) := by
  rw [cleanGame_eq]
  apply EvalDistEq.bind_right
  intro p
  simp_rw [cleanGameAt_eq_client]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro rnd
  exact (sampleStarts _).trans (run_independent_chains p (packedClient a p rnd))

end XmssSecurity.Bridge
end
