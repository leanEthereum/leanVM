module

public import XmssSecurity.PrunedTwoHash
public import XmssSecurity.PrunedReplay
import XmssSecurity.PrunedSetup
import XmssSecurity.PrunedSigningOracle
import XmssSecurity.Proof.Bridge.Verify
import Mathlib.Tactic.Positivity

/-! # Out-of-range acceptance in the shared-permutation game

Conditioning on SHAKE fixes the public parameter, chain starts, and surrogate nodes.
The Keccak-256 cache produced by key generation already resolves each root and path
recomputation during signing. Erasing these cache hits gives the adversary in
`pr_outside_verify_le`. The sponge comparison transfers the bound to the byte game.
-/

public section
namespace LeanXmss.Pruned
open HashSig HashSig.OverPermutation Verification KeyGenerationAndSigning VerifierWitness
open OracleComp OracleSpec Common
open XmssSecurity.Seeded DeterministicSigning
open XmssSecurity.Bridge (packedSelection)

variable (g : HashInput → ShakeOutput)

private def frozen : QueryImpl LeanXmss.TwoHash (OracleComp HashSpec)
  | .inl x => HashSpec.query x
  | .inr (x,read) => pure (cut read (g x))

private def frozenKeys (r : LeafRange) (sk : SecretKey) :=
  keysOfOutput (cut .keys (g (rangeKeyInput sk r.first r.last)))

private def frozenStarts (p : PublicParameter) (sk : SecretKey) (k : LeafIndex) :=
  digestsOfPayload chainCount (cut .oneTimeKey (g (otsInput p k sk))).toList

private def frozenMissing (p : PublicParameter) (sk : SecretKey) (l j : Nat) :=
  (keysOfOutput (cut .keys (g (thInput p (addressFields 8 0 l j) sk.bytes.toList)))).1

private theorem hash_frozen (x : HashInput) :
    simulateQ (frozen g) (oracleHashWithHash (m := RangeHashComp) x) = HashSpec.query x := by
  rw [oracleHashWithHash,simulateQ_hashQuery]
  rfl

private theorem shake_frozen (x : HashInput) (k : ShakeRead) :
    simulateQ (frozen g) (shakeWithHash (m := RangeHashComp) x k) = pure (cut k (g x)) := by
  rw [shakeWithHash,simulateQ_shakeQuery]
  rfl

private theorem tweak_frozen (p : PublicParameter) (a : AddressFields) (xs : HashInput) :
    simulateQ (frozen g) (thWithHash (m := RangeHashComp) p a xs) =
      thWithHash (m := OracleComp HashSpec) p a xs := by
  simp only [thWithHash,simulateQ_bind,simulateQ_pure,hash_frozen]
  rfl

private theorem walk_frozen (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (s n : Nat) (v : Digest) :
    simulateQ (frozen g) (chainWalkWithHash (m := RangeHashComp) p k i s n v) =
      chainWalkWithHash (m := OracleComp HashSpec) p k i s n v := by
  simp only [chainWalkWithHash, LeanXmss.simulateQ_walkChain,tweakableHashWithHash,tweak_frozen]

private theorem message_frozen (p root : Digest) (k : LeafIndex) (m : Message) (rho : Randomizer) :
    simulateQ (frozen g) (messageDigestWithHash (m := RangeHashComp) p root k m rho) =
      messageDigestWithHash (m := OracleComp HashSpec) p root k m rho := by
  simp only [messageDigestWithHash,simulateQ_bind,simulateQ_pure,hash_frozen]
  rfl

private theorem starts_frozen (p : PublicParameter) (sk : SecretKey) (k : LeafIndex) :
    simulateQ (frozen g)
        (otsSecretsWithHash (m := RangeHashComp) p k sk) = pure (frozenStarts g p sk k) := by
  simp only [otsSecretsWithHash,simulateQ_map,shake_frozen,map_pure,frozenStarts]

private theorem keys_frozen (r : LeafRange) (sk : SecretKey) :
    simulateQ (frozen g) (rangeKeys r sk) = pure (frozenKeys g r sk) := by
  simp only [rangeKeys,simulateQ_map,shake_frozen,map_pure,frozenKeys]

-- Identify the lifted oracle computations with their concrete handlers.
set_option backward.isDefEq.respectTransparency false in
private theorem node_frozen (r : LeafRange) (p : PublicParameter) (sk : SecretKey) (l j : Nat) :
    simulateQ (frozen g) (nodeWithHashes r p sk l j) =
      setupNode r p (frozenStarts g p sk) (frozenMissing g p sk) l j := by
  apply rangeTree_map _ (fun _ _ => simulateQ_bind ..)
  · intro j
    simp only [oneTimePublicKeyWithHash, simulateQ_bind, starts_frozen, pure_bind,
      LeanXmss.simulateQ_sequenceFin, walk_frozen, leafHashWithHash, tweakableHashWithHash,
          tweak_frozen]
    rfl
  · intros
    simp only [tweakableHashWithHash, tweak_frozen]
    rfl
  · intros
    simp only [surrogateWithHash, simulateQ_map, shake_frozen, map_pure, frozenMissing]

set_option backward.isDefEq.respectTransparency false in
private theorem openings_frozen (p root : Digest) (sk : SecretKey) (req : SigningRequest)
    (base : Randomizer) (n t : Nat) :
    simulateQ (frozen g)
        (otsSignFromWithHash (m := RangeHashComp) p root req.leafIndex sk req.message base n t) =
      signedOpenings p root (frozenStarts g p sk) req base n t := by
  induction n generalizing t with
  | zero => rw [otsSignFromWithHash_zero, simulateQ_pure, signedOpenings, packedSelection,
      pure_bind]
  | succ n ih =>
    simp only [otsSignFromWithHash_succ,simulateQ_bind,message_frozen,signedOpenings,
        packedSelection,bind_assoc,
      ← XmssSecurity.Bridge.messageDigest_eq, ← XmssSecurity.Bridge.decode_eq]
    apply bind_congr
    intro d
    cases hd : Codeword.decode d with
    | none => exact ih _
    | some digits =>
      simp only [simulateQ_bind,starts_frozen,pure_bind,LeanXmss.simulateQ_sequenceFin,walk_frozen,
          simulateQ_pure]
      rfl

set_option backward.isDefEq.respectTransparency false in
private theorem sign_erases (r : LeafRange) (sk : SecretKey) (c : HashSpec.QueryCache)
    (root : Digest) (req : SigningRequest) :
    let keys := frozenKeys g r sk
    let p := keys.1
    let starts := frozenStarts g p sk
    let missing := frozenMissing g p sk
    let nodes := fun l j => simulateQ (r := Id)
        (fun x => (c x).getD 0) (setupNode r p starts missing l j)
    Resolves c (setupNode r p starts missing logLifetime 0) root →
      Erases c (simulateQ (frozen g) (signHashes r sk req))
        (rangeSignWithHash r p root keys.2 starts nodes req) := by
  intro keys p starts missing nodes resolved
  unfold signHashes rangeSignWithHash
  dsimp only
  split
  · simp only [simulateQ_bind,keys_frozen,pure_bind,node_frozen]
    apply (erases_pure_of_resolves resolved).bind_known
    simp only [otsSignWithHash,simulateQ_bind,randomizerBaseWithHash,simulateQ_pure,hash_frozen,
      openings_frozen,bind_assoc]
    apply (Erases.refl c _).bind
    intro h
    simp only [pure_bind]
    apply (Erases.refl c _).bind
    rintro (_|⟨rho,opens⟩)
    · exact .refl _ _
    · simp only [simulateQ_bind,LeanXmss.simulateQ_sequenceFin,node_frozen,simulateQ_pure]
      apply (erases_pure_of_resolves
          (setup_resolves_path r p starts missing c root resolved req.leafIndex)).bind_known
      exact .refl _ _
  · simp only [simulateQ_pure]
    exact .refl _ _

private abbrev W := unifSpec + HashSpec
private abbrev Both := Common.TwoHash.World HashOutput ShakeOutput
private abbrev S := Both + SigningOracleSpec

private theorem freeze_honest {α : Type} (x : RangeHashComp α) :
    simulateQ (Common.TwoHash.fixSecond g) (simulateQ (Common.TwoHash.hashW cut) x) =
      (liftM (simulateQ (frozen g) x) : OracleComp W α) := by
  induction x using OracleComp.inductionOn with
  | pure => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,liftM_bind,← ih]
    cases t with
    | inl h => rfl
    | inr call =>
      rcases call with ⟨h, read⟩
      simp only [Common.TwoHash.hashW,simulateQ_map,simulateQ_spec_query,
        Common.TwoHash.fixSecond,map_pure,frozen,liftM_pure]

set_option backward.isDefEq.respectTransparency false in
private theorem freeze_verify (pk : PublicKeyFields) (f : Forgery) :
    simulateQ (frozen g) (verifyWithHash (m := RangeHashComp) pk f.message f.signature.fields) =
      verifyWithHash (m := OracleComp HashSpec) pk f.message f.signature.fields := by
  unfold verifyWithHash otsLeafWithHash
  simp only [simulateQ_bind,message_frozen,bind_assoc]
  apply bind_congr
  intro d
  cases hd : Codeword.decode d with
  | none => simp
  | some digits =>
    simp only [simulateQ_bind,LeanXmss.simulateQ_sequenceFin,recoverChainWithHash,walk_frozen,
      leafHashWithHash,tweakableHashWithHash,tweak_frozen,simulateQ_pure,bind_assoc,pure_bind]
    apply bind_congr
    intro _
    apply bind_congr
    intro _
    simp only [treeFoldWithHash,LeanXmss.simulateQ_foldPath,tweakableHashWithHash,tweak_frozen]

private abbrev clientStep (sign : SigningRequest → OracleComp HashSpec (Option Signature)) :
    QueryImpl S (OracleComp W) :=
  Common.TwoHash.fixSecond (A := HashOutput) g +
      fun (r : SigningRequest) ↦ (liftM (sign r) : OracleComp W _)

private theorem freeze_caller (r : LeafRange) (sk : SecretKey) (a : OracleComp S Forgery) :
    let scheme := twoHashScheme r (fun _ ↦ outsideRange r)
    let logger := QueryImpl.ofLift Both (WriterT (QueryLog SigningOracleSpec) (OracleComp Both)) +
      Common.TwoHash.signingOracle cut scheme sk
    simulateQ (Common.TwoHash.fixSecond g) (Prod.fst <$> (simulateQ logger a).run) =
      simulateQ (clientStep g (fun req ↦ simulateQ (frozen g) (signHashes r sk req))) a := by
  dsimp only
  let logger := QueryImpl.ofLift Both (WriterT (QueryLog SigningOracleSpec) (OracleComp Both)) +
    Common.TwoHash.signingOracle cut (twoHashScheme r (fun _ ↦ outsideRange r)) sk
  let step := clientStep g fun req ↦ simulateQ (frozen g) (signHashes r sk req)
  have each (t : S.Domain) :
      Prod.fst <$> simulateQ (Common.TwoHash.fixSecond g) (logger t).run = step t := by
    rcases t with w | req
    · change Prod.fst <$> simulateQ _ ((fun a ↦ (a,([] : QueryLog SigningOracleSpec))) <$>
        (liftM (Both.query w) : OracleComp Both _)) = _
      simp only [simulateQ_map,Functor.map_map,simulateQ_spec_query]
      exact id_map _
    · simp only [logger,QueryImpl.add_apply_inr,Common.TwoHash.signingOracle,
        QueryImpl.run_withLogging_apply,
        simulateQ_bind,simulateQ_pure,map_bind,map_pure,twoHashScheme,freeze_honest,bind_pure]
      rfl
  change simulateQ _ (Prod.fst <$> (simulateQ logger a).run) = simulateQ step a
  induction a using OracleComp.inductionOn with
  | pure => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,WriterT.run_bind',map_bind,
      Functor.map_map,simulateQ_map] at ih ⊢
    rw [← each,bind_map_left]
    exact bind_congr fun z => ih z.1

set_option backward.isDefEq.respectTransparency false in
private theorem caller_erases (r : LeafRange) (sk : SecretKey) (c : HashSpec.QueryCache)
    (root : Digest) (a : OracleComp S Forgery) :
    let keys := frozenKeys g r sk
    let p := keys.1
    let starts := frozenStarts g p sk
    let missing := frozenMissing g p sk
    let nodes := fun l j => simulateQ (r := Id)
        (fun x => (c x).getD 0) (setupNode r p starts missing l j)
    Resolves c (setupNode r p starts missing logLifetime 0) root →
      Erases (worldKnown c)
        (simulateQ (clientStep g fun req ↦ simulateQ (frozen g) (signHashes r sk req)) a)
        (simulateQ (clientStep g (rangeSignWithHash r p root keys.2 starts nodes)) a) := by
  intro keys p starts missing nodes res
  induction a using OracleComp.inductionOn with
  | pure => exact .pure _
  | query_bind t k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query]
    apply Erases.bind _ _ _ ih
    cases t with
    | inl w => exact .refl _ _
    | inr req => exact (sign_erases g r sk c root req res).lift_hash

private def finish (r : LeafRange) (pk : PublicKey) (f : Forgery) : OracleComp W Bool := do
  let b ← (liftM
      (verifyWithHash (m := OracleComp HashSpec) pk.fields f.message f.signature.fields)
      : OracleComp W Bool)
  return outsideRange r f && b

private def seededGame (r : LeafRange) (a : PublicKey → OracleComp S Forgery) (sk : SecretKey) :
    OracleComp W Bool := do
  let keys := frozenKeys g r sk
  let root ← (liftM (setupNode r keys.1 (frozenStarts g keys.1 sk) (frozenMissing g keys.1 sk)
    logLifetime 0) : OracleComp W Digest)
  let pk := PublicKeyFields.toPublicKey ⟨root,keys.1⟩
  let f ← simulateQ (clientStep g (fun req ↦ simulateQ (frozen g) (signHashes r sk req))) (a pk)
  finish r pk f

private theorem fixed_coins {α : Type} (p : ProbComp α) :
    simulateQ (Common.TwoHash.fixSecond (A := HashOutput) g) (liftM p : OracleComp Both α) =
      (liftM p : OracleComp W α) := by
  induction p using OracleComp.inductionOn with
  | pure => simp
  | query_bind t k ih =>
    simp only [liftM_bind,simulateQ_bind,ih]
    rfl

private theorem freeze_game (r : LeafRange) (a : PublicKey → OracleComp S Forgery) :
    simulateQ (Common.TwoHash.fixSecond g)
      (Common.TwoHash.romGame cut (twoHashScheme r (fun _ ↦ outsideRange r)) a) =
      (liftM sampleSecretKeyVcv : OracleComp W SecretKey) >>= seededGame g r a := by
  unfold Common.TwoHash.romGame
  rw [simulateQ_bind,fixed_coins]
  apply bind_congr
  intro sk
  simp only [seededGame,twoHashScheme,simulateQ_bind,simulateQ_pure,freeze_honest,
    keys_frozen,pure_bind,node_frozen,liftM_pure,bind_assoc]
  apply bind_congr
  intro root
  let pk := PublicKeyFields.toPublicKey ⟨root,(frozenKeys g r sk).1⟩
  rw [← freeze_caller g r sk (a pk)]
  simp only [simulateQ_map,bind_map_left,freeze_verify,finish]
  rfl

private theorem finish_probability (r : LeafRange) (p : PublicParameter) (root : Digest)
    (caller : OracleComp W Forgery)
    (c : HashSpec.QueryCache) :
    Pr{let z ← (simulateQ HashSpec.romImpl
        (caller >>= finish r (PublicKeyFields.toPublicKey ⟨root, p⟩))).run c}[z.1 = true] =
      Pr{let z ← (simulateQ HashSpec.romImpl (outsideGame r ⟨root,p⟩ caller)).run c}[z.1 =
          true] := by
  simp only [outsideGame,checkedPathGame,simulateQ_bind,StateT.run_bind]
  rw [OracleComp.prEvent_bind_eq_tsum,OracleComp.prEvent_bind_eq_tsum]
  congr 1
  funext z
  congr 1
  by_cases inside : r.Contains z.1.signature.fields.leafIndex
  · rw [ite_eq_left inside]
    simp [finish, outsideRange, inside]
  · simp only [finish,outsideRange,ite_eq_right inside,decide_eq_false inside,Bool.not_false,
      Bool.true_and,bind_pure]
    simp only [PublicKeyFields.toPublicKey_fields]

private theorem masked_cost (r : LeafRange) (p root : Digest) (key : List UInt8)
    (size : key.length = prfKeyByteCount) (starts : LeafIndex → ChainIndex → Digest)
    (nodes : NodeTable) (a : OracleComp S Forgery) (q : Nat)
    (cost : QueryCostAtMost a Common.TwoHash.advHashCalls q) :
    QueryCostAtMost (simulateQ (clientStep g (rangeSignWithHash r p root key starts nodes)) a)
      (pathFee r p nodes) q := by
  apply isWeightBound_simulateQ _ Common.TwoHash.advHashCalls _ _ cost
  rintro ((n|x|y)|req)
  · exact isWeightBound_query ..
  · apply (isWeightBound_query ..).mono
    classical
    change (if _ then 1 else 0) ≤ 1
    split <;> decide
  · exact isWeightBound_pure ..
  · exact isWeightBound_simulateQ _ _ _ (fun x => isWeightBound_query (spec := W) _ (.inr x))
      (sign_free r p _ key size starts nodes req)

set_option backward.isDefEq.respectTransparency false in
private theorem per_seed (r : LeafRange) (a : PublicKey → OracleComp S Forgery)
    (sk : SecretKey) (q : Nat)
        (budget : ∀ pk, QueryCostAtMost (a pk) Common.TwoHash.advHashCalls q) :
    Pr{let z ← (simulateQ HashSpec.romImpl (seededGame g r a sk)).run ∅}[z.1 = true] ≤
      ((q+33 : Nat) : ENNReal)/2^144 := by
  let keys := frozenKeys g r sk
  let p := keys.1
  let starts := frozenStarts g p sk
  let missing := frozenMissing g p sk
  unfold seededGame
  rw [simulateQ_bind,StateT.run_bind]
  apply prEvent_bind_le_of_forall_le_of_support
  rintro ⟨root,c⟩ hc
  let h : Hash := fun x => (c x).getD 0
  let nodes := fun n j => simulateQ h (setupNode r p starts missing n j)
  let pk := PublicKeyFields.toPublicKey ⟨root,p⟩
  let actual := simulateQ (clientStep g (fun req ↦ simulateQ (frozen g) (signHashes r sk req)))
      (a pk)
  let caller := simulateQ (clientStep g (rangeSignWithHash r p root keys.2 starts nodes)) (a pk)
  have supported : (root,c) ∈ support ((simulateQ randomOracle
      (setupNode r p starts missing logLifetime 0)).run ∅) := by
    rw [← XmssSecurity.simulate_lift_hash]
    exact hc
  have resolved := resolves_of_run _ _ _ supported
  have same : Erases (worldKnown c) actual caller := caller_erases g r sk c root (a pk) resolved
  have finished := same.bind (finish r pk) (finish r pk) fun f => Erases.refl _ _
  change Pr{let z ← (simulateQ HashSpec.romImpl (actual >>= finish r pk)).run c}[z.1 = true] ≤ _
  calc
    _ = Pr{let z ← (simulateQ HashSpec.romImpl (caller >>= finish r pk)).run c}[z.1 = true] :=
      (finished.evalDist_run c le_rfl).prEvent_eq _
    _ = _ := finish_probability r p root caller c
    _ ≤ _ := ?_
  have size : keys.2.length = prfKeyByteCount := by
    simp [keys,frozenKeys,keysOfOutput,ShakeRead.bytes,prfKeyByteCount,chainCount]
  have rootEq : nodes logLifetime 0 = root := resolved.eval h fun x w hw => by
    change c x = some w at hw
    simp [h,hw]
  have bound := pr_outside_verify_le r p nodes caller c q (setup_clean r p starts missing (root,
      c) hc)
    (masked_cost g r p root keys.2 size starts nodes (a pk) q (budget pk))
  rwa [rootEq] at bound

/-- In the two-hash model, any accepted signature outside the key's inclusive range
costs at most one 144-bit digest match per direct query, plus the final leaf and its
32 parents. Adaptive signing and private coins share both oracles with the verifier. -/
theorem rom_exterior_bound (r : LeafRange)
    (a : PublicKey → OracleComp (Common.TwoHash.World HashOutput ShakeOutput +
        SigningOracleSpec) Forgery)
    (q : Nat) (budget : ∀ pk, QueryCostAtMost (a pk) Common.TwoHash.advHashCalls q) :
    Pr{let z ← Common.TwoHash.romExperiment cut (twoHashScheme r (fun _ ↦ outsideRange r)) a}[z.1 =
        true] ≤
      ((q+33 : Nat) : ENNReal)/2^144 := by
  apply romExterior_le_of_fixed_shake
  intro g
  dsimp only
  rw [freeze_game,StateT.run'_eq,prEvent_map,simulateQ_bind,StateT.run_bind,
    simulateQ_romImpl_liftM_run,bind_map_left]
  apply prEvent_bind_le_of_forall_le_of_support
  exact fun sk _ => per_seed g r a sk q budget

set_option backward.isDefEq.respectTransparency false in
/-- For one range key, the probability of accepting an out-of-range submission is at most
`(q+33)/2^144 + Q^2/2^509` in the shared-permutation game. Each path has at most `q` direct
permutation queries and `n` signing requests. The budget `Q` includes the honest work. -/
theorem exterior_bound (r : LeafRange)
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery) (q n : Nat)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q)
    (requests : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.signingRequestCost n) :
    let Q := Common.XmssCost.KeyGenerationAndSigning.keygenCost +
      (q + Common.XmssCost.KeyGenerationAndSigning.signCost * n) +
          Common.XmssCost.Verification.verifyCost
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame
      { scheme r with winningCondition := fun _ ↦ outsideRange r } a)) (· = true) ≤
      ((q+33 : Nat) : Rat)/2^144 + (Q : Rat)^2/2^509 := by
  intro Q
  rw [Rpm.Pr_run_le_iff _ _ (by positivity), ← Rpm.Pr_run]
  simp (disch := positivity) only [Rpm.ofReal_ratCast_add, Rpm.ofReal_ratCast_div_two_pow,
    Rpm.ofReal_ratCast_natCast, Rpm.ofReal_ratCast_pow]
  simp only [← ENNReal.inv_pow, ← div_eq_mul_inv]
  apply (exterior_le_rom r a q n direct requests).trans
  refine add_le_add ?_ le_rfl
  apply rom_exterior_bound
  intro pk
  apply Common.TwoHash.romAdvOf_advHashCalls
  rw [← Rpm.SufCma.queryCostAtMost_adversary_iff, ← Rpm.SufCma.adversaryPermutationCost_eq]
  exact direct pk

/-- info: 'LeanXmss.Pruned.exterior_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exterior_bound

end LeanXmss.Pruned
end
