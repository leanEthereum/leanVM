module

public import XmssSecurity.Proof.PackedKeyReplay
import all XmssSecurity.Proof.PackedChainGame

/-!
# Removing the key-generation log from the packed forgery game

The public tree fixes the root and every authentication sibling. Conditional on its final
hash cache, signing uses the hidden table only to disclose the openings at the selected digits.
-/

public section
namespace XmssSecurity.Bridge
open OracleComp OracleSpec Seeded DeterministicSigning LeanXmss.ProgrammedChains LeanXmss.VerifierWitness
set_option backward.isDefEq.respectTransparency false

/-- The public root, authentication subtrees and chain openings needed by the model signer. -/
noncomputable def openingKey (p root : Digest) (u : Position → Digest) (ends : Ends)
    (f : QueryImpl HashSpec Id) : SecretKey where
  parameter := p
  root := root
  chainStart k i := u (k,i,⟨0,by decide⟩)
  chainValue := opening u ends
  treeValue h j := evalWithAnswerFn f (endpointNode p ends h.val j)

private theorem tableSignFrom_congr {sk sk' : SecretKey} (k : LeafIndex) (m : Message)
    (hp : sk.parameter = sk'.parameter) (hr : sk.root = sk'.root)
    (hs : ∀ rho d, Concrete.precomputedSignWithEncoding sk k rho d =
      Concrete.precomputedSignWithEncoding sk' k rho d)
    (base : Randomness) (n t : Nat) :
    tableSignFrom (m := OracleComp HashSpec) base sk k m n t =
      tableSignFrom base sk' k m n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [tableSignFrom, tableSignFrom]
    simp only [Concrete.precomputedSignAttempt, hp, hr, hs, bind_assoc]
    apply bind_congr
    intro x
    cases TargetSum.decodeDigest x with
    | none => exact ih (t+1)
    | some => rfl

private theorem gameRest_congr (a : Adversary) {sk sk' : SecretKey}
    (rnd : RandomizerOutputs) (pk : PublicKey)
    (hs : ∀ k m, tableSign (m := OracleComp HashSpec) rnd sk k m = tableSign rnd sk' k m) :
    gameRest (tableScheme rnd) a pk sk = gameRest (tableScheme rnd) a pk sk' := by
  have signer : signingOracle (tableScheme rnd) sk = signingOracle (tableScheme rnd) sk' := by
    unfold signingOracle
    congr 1
    funext req
    change liftM (tableSign (m := OracleComp HashSpec) rnd sk _ _) = _
    rw [hs]
    rfl
  unfold gameRest
  rw [signer]

/-- For any supported logged setup, the public tree cache suffices for the continuation
of the game. This is equality of oracle programs, so the adversary can choose its
requests and may repeat them. -/
theorem gameRest_eq_openings (a : Adversary) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (rnd : RandomizerOutputs)
    (result : Digest × QueryLog HashSpec) (c : QueryCache HashSpec)
    (hrun : (result,c) ∈ support ((simulateQ randomOracle (simulateQ (installed p u ends high)
      (honestRun ⟨p,fun k i => u (k,i,⟨0,by decide⟩),rnd⟩).withQueryLog)).run ∅)) :
    let d : Derivations := ⟨p,fun k i => u (k,i,⟨0,by decide⟩),rnd⟩
    gameRest (tableScheme rnd) a (modelPublicKey d result) (modelSecretKey d result) =
      gameRest (tableScheme rnd) a ⟨result.1,p⟩
        (openingKey p result.1 u ends (Concrete.replayHash c)) := by
  dsimp only
  let d : Derivations := ⟨p,fun k i => u (k,i,⟨0,by decide⟩),rnd⟩
  have resolved := resolves_of_run (simulateQ (installed p u ends high) (honestRun d).withQueryLog)
    ∅ (result,c) hrun
  have replay := resolved.eval (Concrete.replayHash c) fun x y hx => by
    change c x = some y at hx
    simp only [Concrete.replayHash, hx,Option.getD_some]
  apply gameRest_congr
  intro k m
  unfold tableSign
  apply tableSignFrom_congr (sk := modelSecretKey d result) (sk' := openingKey p result.1 u ends (Concrete.replayHash c)) k m rfl rfl
  intro rho digits
  have sig := logged_signature p u ends high rnd (Concrete.replayHash c) k rho digits
  dsimp only at sig
  rw [show evalWithAnswerFn (Concrete.replayHash c)
      (simulateQ (installed p u ends high) (honestRun d).withQueryLog) = result from replay] at sig
  exact sig

private theorem setup_cache (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (rnd : RandomizerOutputs) :
    let d : Derivations := ⟨p, fun k i => u (k,i,⟨0,by decide⟩),rnd⟩
    (fun x : (Digest × QueryLog HashSpec) × QueryCache HashSpec => (x.1.1,x.2)) <$>
      (simulateQ randomOracle (simulateQ (installed p u ends high) (honestRun d).withQueryLog)).run ∅ =
      (simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅ := by
  dsimp only
  have erase (x : OracleComp HashSpec Digest) : Prod.fst <$> x.withQueryLog = x :=
    loggingOracle.fst_map_run_simulateQ x
  rw [← StateT.run_map, ← simulateQ_map, ← simulateQ_map, erase]
  exact congrArg (fun x => (simulateQ randomOracle x).run ∅)
    (installed_treeNode p u ends high treeHeight Concrete.rootNode)

/-- The endpoint tree generates the public key and backing cache before the game runs
with a signer that returns the openings at the chosen digits. -/
noncomputable def openingRun (a : Adversary1) (p : PublicParameter) (rnd : RandomizerOutputs)
    (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112) : ProbComp Bool := do
  let (root,c) ← (simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅
  (simulateQ romImpl (simulateQ (installedWorld p u ends high) (gameRest (tableScheme rnd)
    (toModelAdversary a) ⟨root,p⟩ (openingKey p root u ends (Concrete.replayHash c))))).run' c

/-- Discarding the setup log preserves the joint distribution of the public key, backing
cache and continuation for each fixed assignment of chain coordinates. -/
theorem installed_eq_openingRun (a : Adversary1) (p : PublicParameter) (rnd : RandomizerOutputs)
    (u : Position → Digest) (r : Chain → ChainRest) :
    runWithChainSecrets p (packedClient a p rnd) u r =ᵈ
      openingRun a p rnd u (chainEndpoints r) (chainHigh r) := by
  unfold runWithChainSecrets packedClient openingRun
  rw [show LeanXmss.HashSpec.romImpl = romImpl from rfl, simulateQ_bind, simulateQ_bind, installedWorld_hash]
  have lift_hash {α : Type} (x : OracleComp HashSpec α) :
      simulateQ romImpl (simulateQ (fun t => Common.hq t : QueryImpl HashSpec (OracleComp OracleWorld)) x) =
        simulateQ randomOracle x := by
    rw [← QueryImpl.simulateQ_compose]
    apply congrArg (fun f => simulateQ f x)
    funext t
    change simulateQ romImpl (liftM (HashSpec.query t : OracleComp HashSpec _)) = _
    rw [lift_hash_romImpl, simulateQ_spec_query]
  rw [lift_hash, StateT.run'_eq, StateT.run_bind, map_bind,
    ← setup_cache p u (chainEndpoints r) (chainHigh r) rnd, bind_map_left]
  apply EvalDistEq.bind_congr_of_support
  rintro ⟨z,c⟩ hz
  simp only [StateT.run'_eq]
  rw [gameRest_eq_openings _ _ _ _ _ _ z c hz]
  exact EvalDistEq.rfl

/-- The packed model forgery game samples the hidden chains independently of setup.
The adversary and final verifier inherit the same cache as the endpoint tree. -/
theorem cleanGame_openings (a : Adversary1) :
    cleanGame a =ᵈ (do
      let p ← Concrete.samplePublicParameter
      let rnd ← sampleRandomizerOutputs
      let u ← $ᵗ (Position → Digest)
      let r ← $ᵗ (Chain → ChainRest)
      openingRun a p rnd u (chainEndpoints r) (chainHigh r)) := by
  refine (cleanGame_installed a).trans ?_
  apply EvalDistEq.bind_right; intro p
  apply EvalDistEq.bind_right; intro rnd
  apply EvalDistEq.bind_right; intro u
  apply EvalDistEq.bind_right; intro r
  exact
      installed_eq_openingRun a p rnd u r

end XmssSecurity.Bridge
end
