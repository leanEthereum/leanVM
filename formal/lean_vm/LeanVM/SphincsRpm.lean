module

public import Statement.LeanSphincs
public import Common.EthLibSufCma
public import EthLib.Cryptography.Proofs.Sphincs.Unforgeability.Permutation

/-!
# leanSPHINCS in the random-permutation model

EthLib's theorem carried to the statement's game: `LeanVM.leanSphincs_rpm_security`.
-/

@[expose] public section

open EthLib.Cryptography.Sphincs in
open EthLib.Cryptography.Sphincs.Unforgeability.Bridge in
/-- **leanSPHINCS is strongly unforgeable in the random-permutation model**: EthLib's theorem
(`stronglyUnforgeable_randomPermutationModel_two_pow_nineteen`), whose scheme runs the statement's
algorithms over leanVM's oracles. -/
theorem LeanVM.leanSphincs_rpm_security :
    LeanSphincs.RandomPermutationModel.LeanSphincsStronglyUnforgeable := by
  -- Answering the queries of the scheme's algorithms keeps `pure` and `bind`.
  have map_pure : ∀ {β : Type} (b : β), simulateQ Common.ethLibOracles (pure b) = pure b :=
    fun b => simulateQ_pure _ b
  have map_bind := fun {β γ : Type} (x : OracleComp _ β) (f : β → OracleComp _ γ) =>
    simulateQ_bind Common.ethLibOracles x f
  -- The hash over EthLib's permutation, answered by leanVM's oracles, is the statement's.
  have hH : (fun x => simulateQ Common.ethLibOracles
      (EthLib.Cryptography.Hash.Keccak.keccak256With
        (EthLib.Cryptography.LazyPermutation.forward (A := EthLib.Cryptography.Hash.Keccak.State))
        x)) = LeanSphincs.sphincsHash Common.queryPermutation := by
    funext x
    rw [EthLib.Cryptography.Hash.Keccak.simulateQ_keccak256With]
    rfl
  refine Common.EthLibGame.stronglyUnforgeable_of_ethLib (scheme := schemeRpm)
    (forgeryOf := fun f => ⟨f.message, f.signature⟩) ⟨?_, fun _ => rfl, fun sk => ?_, ?_, ?_⟩
    stronglyUnforgeable_randomPermutationModel_two_pow_nineteen le_rfl
  · -- Key generation: the seed passes through, and the hash becomes the statement's.
    change simulateQ Common.ethLibOracles (liftM sampleSeed >>= fun seed => Prod.swap <$>
      keyGenWith (EthLib.Cryptography.Hash.Keccak.keccak256With
        (EthLib.Cryptography.LazyPermutation.forward (A := EthLib.Cryptography.Hash.Keccak.State)))
        seed) = _
    rw [simulateQ_bind, Common.EthLibGame.simulateQ_ethLibOracles_liftM]
    refine bind_congr fun seed => ?_
    rw [simulateQ_map]
    erw [Unforgeability.keyGenWith_map_monad _ map_pure map_bind, hH]
    rfl
  · -- The signer keeps its key and signs with the statement's hash.
    refine ⟨_, fun _ => rfl, fun message => ?_⟩
    rw [simulateQ_map]
    erw [Unforgeability.signWith_map_monad _ map_pure map_bind, hH]
    rfl
  · -- The verifier verifies with the statement's hash.
    intro pk forgery
    change simulateQ _ (verifyWith _ _ _ _) = _
    erw [Unforgeability.verifyWith_map_monad _ map_pure map_bind, hH]
    rfl
  · -- At most `2^30` requests, and a forgery the signer did not return.
    intro log forgery
    rfl

/-- info: 'LeanVM.leanSphincs_rpm_security' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.leanSphincs_rpm_security

end
