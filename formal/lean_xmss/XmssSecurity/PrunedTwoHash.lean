module

public import XmssSecurity.PrunedCost
public import Common.TwoHash.FixedOracle
import Common.AdvBudget

/-! # The hash-oracle comparison for the packed range-key game -/

public section
namespace LeanXmss.Pruned

open HashSig HashSig.OverPermutation Verification KeyGenerationAndSigning RandomPermutationModel
open OracleComp OracleSpec Common Common.SufCma
open Common.TwoHash (SchemeWithTwoHashes)

private abbrev Alg := OracleComp LeanXmss.TwoHash

/-- The packed range's public parameter and secret PRF key in the two-hash game. -/
def rangeKeys (r : LeafRange) (sk : SecretKey) : OracleComp LeanXmss.TwoHash (PublicParameter × List UInt8) :=
  keysOfOutput <$> shakeWithHash (rangeKeyInput sk r.first r.last) .keys

/-- The surrogate takes the first 18 SHAKE bytes. The 50-byte key read fits in the
same rate block and exposes only that prefix to the tree computation. -/
private def missingNode (p : PublicParameter) (sk : SecretKey) (l j : Nat) : Alg Digest :=
  Prod.fst <$> (keysOfOutput <$> shakeWithHash (thInput p (addressFields 8 0 l j) sk.bytes.toList) .keys)

private def node (r : LeafRange) (p : PublicParameter) (sk : SecretKey) : Nat → Nat → Alg Digest
  | 0, j => if IsReal r.first r.last 0 j then do
      let k : LeafIndex := ⟨j % lifetime, Nat.mod_lt _ (by decide)⟩
      leafHashWithHash p k (← oneTimePublicKeyWithHash p k sk)
    else missingNode p sk 0 j
  | l+1, j => if IsReal r.first r.last (l+1) j then do
      let left ← node r p sk l (2*j)
      let right ← node r p sk l (2*j+1)
      tweakableHashWithHash p (.node (l+1) j) (nodePayload left right)
    else missingNode p sk (l+1) j

private def signHashes (r : LeafRange) (sk : SecretKey) (req : SigningRequest) :
    Alg (Option Signature) := do
  if r.first.val ≤ req.leafIndex.val ∧ req.leafIndex.val ≤ r.last.val then
    let (p, key) ← rangeKeys r sk
    let root ← node r p sk logLifetime 0
    let some (rho, opens) ← otsSignWithHash p key root req.leafIndex sk req.message | return none
    let path ← sequenceFin fun l : Fin logLifetime ↦
      node r p sk l.val (Nat.xor (req.leafIndex.val / 2 ^ l.val) 1)
    return some (SignatureFields.toSignature ⟨req.leafIndex, rho, opens, path⟩)
  else return none

/-- The range-key algorithms with addressed Keccak-256 and SHAKE queries. The parameter
`win` selects the transcript event, for example unforgeability or acceptance outside the range. -/
noncomputable def twoHashScheme (r : LeafRange)
    (win : QueryLog SigningOracleSpec → Forgery → Bool) :
    SchemeWithTwoHashes HashOutput ShakeOutput ShakeRead SecretKey PublicKey SecretKey
      SigningRequest (Option Signature) Forgery where
  sample := sampleSecretKeyVcv
  keygen sk := do
    let (p, _) ← rangeKeys r sk
    let root ← node r p sk logLifetime 0
    return (PublicKeyFields.toPublicKey ⟨root, p⟩, sk)
  sign := signHashes r
  verify pk f := verifyWithHash pk.fields f.message f.signature.fields
  win := win

local notation "σ" => Common.TwoHash.twoHashOverPermutation digestBytesEquivBitVec
  ShakeRead.bytes shakeOutputOf

private theorem readKeys_sim (input : HashInput) :
    simulateQ σ (keysOfOutput <$> shakeWithHash (m := Alg) input .keys) =
      (do let b ← shake256 queryPermutation input (18 + prfKeyByteCount)
          pure (ofLittleEndianBytes 18 (b.take 18), b.drop 18)) := by
  simp only [simulateQ_map, simulateQ_shakeWithHash, Functor.map_map, bind_pure_comp]
  refine shake256_map_congr _ _ _ _ _ fun b hb ↦ ?_
  have len := take_toList_shakeOutputOf ShakeRead.keys b (by
    rw [hb]; simp [ShakeRead.bytes, prfKeyByteCount, chainCount])
  simp only [keysOfOutput, ← hb, len]

private theorem missing_sim (p : PublicParameter) (sk : SecretKey) (l j : Nat) :
    simulateQ σ (missingNode p sk l j) = surrogate queryPermutation p sk l j := by
  unfold missingNode
  rw [simulateQ_map]
  erw [readKeys_sim]
  simp [surrogate, shake256, prfKeyByteCount, LeanVM.Protocol.KeccakHash.rate, List.take_take]
  erw [map_bind]
  apply bind_congr
  intro state
  erw [Functor.map_map]

private theorem node_sim (r : LeafRange) (p : PublicParameter) (sk : SecretKey) (l j : Nat) :
    simulateQ σ (node r p sk l j) = prunedNode queryPermutation p sk r.first r.last l j := by
  induction l generalizing j with
  | zero =>
    simp only [node, prunedNode]
    split
    · simp only [leafNode, simulateQ_bind, simulateQ_leafHashWithHash,
        simulateQ_oneTimePublicKeyWithHash]
    · exact missing_sim ..
  | succ l ih =>
    simp only [node, prunedNode]
    split
    · simp only [simulateQ_bind, ih, simulateQ_tweakableHashWithHash]
    · exact missing_sim ..

private theorem sign_sim (r : LeafRange) (sk : SecretKey) (req : SigningRequest) :
    simulateQ σ (signHashes r sk req) = prunedSign queryPermutation sk r.first r.last req.leafIndex req.message := by
  unfold signHashes prunedSign prunedSignFields
  split
  · simp only [simulateQ_bind, rangeKeys, readKeys_sim, deriveRangeKeys, prunedSignWithKeys,
      map_bind, bind_assoc, pure_bind, node_sim, simulateQ_otsSignWithHash]
    refine bind_congr fun b ↦ bind_congr fun root ↦ bind_congr fun signed ↦ ?_
    rcases signed with _ | ⟨rho, opens⟩
    · simp
    · simp only [prunedPath, simulateQ_bind, simulateQ_pure, simulateQ_sequenceFin, node_sim,
        map_bind, map_pure, Option.map_some]
  · simp

/-- Computing both hash algorithms with the same permutation gives exactly the packed
scheme on bytes, including the signing failures and the supplied transcript predicate. -/
theorem twoHashScheme_overPermutation (r : LeafRange) (win : QueryLog SigningOracleSpec → Forgery → Bool) :
    (twoHashScheme r win).overPermutation digestBytesEquivBitVec ShakeRead.bytes shakeOutputOf =
      { schemeVcv r with winningCondition := win } := by
  unfold SchemeWithTwoHashes.overPermutation twoHashScheme schemeVcv
  congr 1
  · funext sk
    simp only [prunedKeygen, prunedKeygenFields, deriveRangeKeys, rangeKeys, simulateQ_bind,
      simulateQ_pure, readKeys_sim, node_sim, map_bind, map_pure, bind_assoc, pure_bind]
  · exact funext fun sk ↦ funext (sign_sim r sk)
  · exact funext fun pk ↦ funext fun f ↦ simulateQ_verifyWithHash pk.fields f.message f.signature.fields

/-- The verifier accepts a submitted leaf outside the inclusive key range. -/
def outsideRange (r : LeafRange) (f : Forgery) : Bool :=
  !(decide (r.first.val ≤ f.signature.fields.leafIndex.val ∧
    f.signature.fields.leafIndex.val ≤ r.last.val))

/-- The concrete probability of any verified transcript event is at most the two-hash experiment's
probability plus the sponge comparison for all permutation calls, including honest work.
The ideal adversary is the simulator's translation of the same real caller. -/
theorem verified_event_le_rom (r : LeafRange)
    (event : Rpm.SufCma.SigningLog SigningRequest (Option Signature) → Forgery → Bool)
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery) (q n : Nat)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q)
    (requests : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.signingRequestCost n) :
    let Q := Common.XmssCost.KeyGenerationAndSigning.keygenCost +
      (q + Common.XmssCost.KeyGenerationAndSigning.signCost * n) + Common.XmssCost.Verification.verifyCost
    let ideal := Common.TwoHash.romAdvOf digestBytesEquivBitVec XmssSecurity.xofReading
      fun pk ↦ Rpm.SufCma.adversaryToOracleComp (a pk)
    ENNReal.ofReal (Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame
      { scheme r with winningCondition := event } a)) (· = true)) ≤
      Pr{let z ← Common.TwoHash.romExperiment cut (twoHashScheme r (fun log f => event (log.map Rpm.SufCma.logEntry) f)) ideal}[z.1 = true]
        + (Q : ENNReal)^2 / 2^509 := by
  intro Q ideal
  let win : QueryLog SigningOracleSpec → Forgery → Bool := fun log f => event (log.map Rpm.SufCma.logEntry) f
  let main := fun pk ↦ Rpm.SufCma.adversaryToOracleComp (a pk)
  have cost := game_cost_for_event r sampleSecretKeyVcv win main q n
    (fun pk ↦ by
      rw [← Rpm.SufCma.queryCostAtMost_adversary_iff, ← Rpm.SufCma.adversaryPermutationCost_eq]
      exact direct pk)
    (fun pk ↦ by
      rw [← Rpm.SufCma.queryCostAtMost_adversary_iff, ← Rpm.SufCma.signingRequestCost_eq]
      exact requests pk)
  have over := twoHashScheme_overPermutation r win
  have calls : QueryCostAtMost (SufCma.forgeryGame ((twoHashScheme r win).overPermutation
      digestBytesEquivBitVec ShakeRead.bytes shakeOutputOf) main) permutationCallCost Q := by
    rw [over]
    exact cost
  have bound := (Common.TwoHash.forgeryGame_le_rom digestBytesEquivBitVec XmssSecurity.xofReading
    (twoHashScheme r win) main Q calls).1
  rw [Rpm.Pr_run, (game_evalDistEq_for_event r event a).prEvent_eq]
  change Pr{let b ← runWithRandomPermutation (SufCma.forgeryGame
    { schemeVcv r with winningCondition := win } main)}[b = true] ≤ _
  rw [← over]
  exact bound

/-- The concrete exterior-acceptance probability is at most the two-hash experiment's
probability plus the sponge comparison for all permutation calls, including honest work.
The ideal adversary is the simulator's translation of the same real caller. -/
theorem exterior_le_rom (r : LeafRange)
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery) (q n : Nat)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q)
    (requests : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.signingRequestCost n) :
    let Q := Common.XmssCost.KeyGenerationAndSigning.keygenCost +
      (q + Common.XmssCost.KeyGenerationAndSigning.signCost * n) + Common.XmssCost.Verification.verifyCost
    let ideal := Common.TwoHash.romAdvOf digestBytesEquivBitVec XmssSecurity.xofReading
      fun pk ↦ Rpm.SufCma.adversaryToOracleComp (a pk)
    ENNReal.ofReal (Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame
      { scheme r with winningCondition := fun _ ↦ outsideRange r } a)) (· = true)) ≤
      Pr{let z ← Common.TwoHash.romExperiment cut (twoHashScheme r (fun _ ↦ outsideRange r)) ideal}[z.1 = true]
        + (Q : ENNReal)^2 / 2^509 :=
  verified_event_le_rom r (fun _ => outsideRange r) a q n direct requests

/-- It suffices to bound the real two-hash caller with SHAKE answered by any fixed
function. Keccak-256 retains its lazy cache and the caller keeps its private randomness. -/
theorem romExterior_le_of_fixed_shake (r : LeafRange)
    (main : PublicKey → OracleComp
      (Common.TwoHash.World HashOutput ShakeOutput + SigningOracleSpec) Forgery) (b : ENNReal)
    (fixed : ∀ g : HashInput → ShakeOutput,
      let P := Common.TwoHash.romGame cut (twoHashScheme r (fun _ ↦ outsideRange r)) main
      Pr{let z ← (simulateQ HashSpec.romImpl (simulateQ (Common.TwoHash.fixSecond g) P)).run' ∅}[z = true] ≤ b) :
    Pr{let z ← Common.TwoHash.romExperiment cut (twoHashScheme r (fun _ ↦ outsideRange r)) main}[z.1 = true] ≤ b := by
  rw [Common.TwoHash.prob_romExperiment]
  exact Common.TwoHash.pr_le_of_fixed_second _ _ b fixed

/-- info: 'LeanXmss.Pruned.exterior_le_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exterior_le_rom

end LeanXmss.Pruned
end
