module

public import XmssSecurity.Proof.PresampledChains
public import XmssSecurity.Proof.UniformDerivations
public import XmssSecurity.Proof.VerifiedQueries

/-!
# Independent chain coordinates in the ROM forgery game

The lazy oracle draws the same distribution of forgery outcomes as an oracle with
the honest chains installed. After fixing the public parameter and randomizer bases,
all hidden predecessors are independent of all chain endpoints and discarded bits.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation DerivationTable Common Common.SufCma OracleComp OracleSpec VerifierWitness
open scoped BigOperators ENNReal

private noncomputable def forgeryClient (p : PublicParameter) (base : LeafIndex × Message → Digest)
    (a : HashAdversary) (v : Starts) :=
  romGame (hashScheme ⟨p,fun k i ↦ v (k,i),fun k m ↦ base (k,m)⟩) a

/-- The full forgery game with supplied predecessors, endpoints and raw high bits.
The adversary receives the scheme's public key and its ordinary oracle interface. -/
noncomputable def installedForgeryGame (p : PublicParameter) (base : LeafIndex × Message → Digest)
    (a : HashAdversary) (u : Position → Digest) (r : Chain → ChainRest) : ProbComp Bool :=
  runWithChainSecrets p (forgeryClient p base a) u r

private theorem mean_success {A : Type} [SampleableType A] [Fintype A] (f : A → ProbComp Bool) :
    (𝔼 a, (Pr{let b ← f a}[b = true]).toReal) =
    (Pr{let b ← ($ᵗ A) >>= f}[b = true]).toReal := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  have h := congrArg ENNReal.toReal
    (SampleableType.natCast_card_mul_prEvent_uniformSample_bind f (· = true))
  have finite (a : A) : Pr{let b ← f a}[b = true] ≠ ∞ :=
    ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum
    (fun a _ ↦ finite a)] at h
  apply (div_eq_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card A : ℝ) ≠ 0)).mpr
  simpa [mul_comm] using h.symm

/-- The averaged ROM win probability is exactly the mean success of the installed
game over independent uniform choices of parameter, randomizer bases, hidden chain
predecessors, and remaining chain coordinates. -/
theorem averageRomWin_eq_installed (a : HashAdversary) :
    averageRomWin a = 𝔼 p : Digest, 𝔼 base : LeafIndex × Message → Digest,
      𝔼 u : Position → Digest, 𝔼 r : Chain → ChainRest,
        (Pr{let b ← installedForgeryGame p base a u r}[b = true]).toReal := by
  classical
  rw [averageRomWin_eq_independent]
  apply Finset.expect_congr rfl
  intro p _
  let split := Equiv.sumArrowEquivProdArrow Chain (LeafIndex × Message) Digest
  let outcome := fun (v : Starts) (base : LeafIndex × Message → Digest) ↦
    (romWin ⟨p,fun k i ↦ v (k,i),fun k m ↦ base (k,m)⟩ a).toReal
  calc
    _ = 𝔼 z : Starts × (LeafIndex × Message → Digest), outcome z.1 z.2 :=
      Fintype.expect_equiv split _ _ fun _ ↦ rfl
    _ = 𝔼 base, 𝔼 v, outcome v base := by
      rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
    _ = _ := by
      apply Finset.expect_congr rfl
      intro base _
      simp only [outcome, romWin_eq_game]
      simp_rw [mean_success]
      exact congrArg ENNReal.toReal
        ((run_independent_chains p (forgeryClient p base a)).prEvent_eq (· = true))

private abbrev Backing : QueryImpl HashSpec (OracleComp World) := fun t ↦ hq t

/-- The adversary's own hash calls and the verifier use the installed chain oracle.
The logged signer discloses only the openings selected by its codeword. -/
noncomputable def openingOracle (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) :
    QueryImpl (World + (SigningRequest →ₒ Option Signature))
      (WriterT (QueryLog (SigningRequest →ₒ Option Signature)) (OracleComp World)) :=
  (installedWorld p u ends high).liftTarget
    (WriterT (QueryLog (SigningRequest →ₒ Option Signature)) (OracleComp World)) +
    QueryImpl.withLogging (spec := SigningRequest →ₒ Option Signature)
      (fun r ↦ simulateQ Backing (signFromOpenings p u ends bases r))

private theorem logging_eq (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) :
    (installedWorld p u ends high).writerTMapBase (logging (derivations p u bases)) =
      openingOracle p u ends high bases := by
  funext t
  apply WriterT.ext
  cases t with
  | inl t =>
    simp only [openingOracle, logging, QueryImpl.writerTMapBase_apply, QueryImpl.add_apply_inl,
      QueryImpl.ofLift_apply, QueryImpl.liftTarget_apply, WriterT.run_monadLift',
      run_liftM_query_writer, simulateQ_map, simulateQ_spec_query]
    rfl
  | inr r =>
    simp only [openingOracle, logging, QueryImpl.writerTMapBase_apply, QueryImpl.add_apply_inr,
      signingOracle, QueryImpl.run_withLogging_apply, simulateQ_bind, simulateQ_pure,
      installedWorld_hash, signing_eq]

/-- Compute the public key from the endpoints, then run the adversary and its verifier
with a shared hash oracle and a signer that reads its selected openings. -/
noncomputable def openingGame (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :
    OracleComp World Bool := do
  let root ← simulateQ Backing (endpointTree p ends logLifetime 0)
  let pk := PublicKeyFields.toPublicKey ⟨root,p⟩
  let ((f,ok),log) ← (simulateQ (openingOracle p u ends high bases) (submitAndVerify a pk)).run
  return RandomPermutationModel.sufCmaScheme.winningCondition (log.map Rpm.SufCma.logEntry) f && ok

/-- For each fixed choice of honest chain coordinates, the installed game uses only
the endpoints during key generation. Its entire charged phase is the adversary
followed by its verifier. The honest signer is interpreted separately from those reads. -/
theorem installed_romGame (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :
    simulateQ (installedWorld p u ends high) (romGame (hashScheme (derivations p u bases)) a) =
      openingGame p u ends high bases a := by
  unfold openingGame
  rw [romGame_eq_submitAndVerify, hashScheme_sample]
  simp only [liftM_pure, pure_bind, simulateQ_bind, installedWorld_hash, keygen_eq, simulateQ_pure]
  simp only [bind_assoc, pure_bind, QueryImpl.simulateQ_writerTMapBase_run,
    logging_eq, hashScheme_win]

/-- Pointwise in the independent random draws appearing in the averaged success
theorem, the installed forgery game runs the endpoint-and-opening implementation. -/
theorem installedForgeryGame_eq_openings (p : PublicParameter) (base : LeafIndex × Message → Digest)
    (a : HashAdversary) (u : Position → Digest) (r : Chain → ChainRest) :
    installedForgeryGame p base a u r =
      (simulateQ HashSpec.romImpl (openingGame p u (chainEndpoints r) (chainHigh r)
        (fun k m ↦ base (k,m)) a)).run' ∅ := by
  unfold installedForgeryGame runWithChainSecrets forgeryClient
  rw [← installed_romGame]
  rfl

end LeanXmss.ProgrammedChains
end
