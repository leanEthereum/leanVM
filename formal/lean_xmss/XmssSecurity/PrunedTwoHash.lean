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

/-- Range-key computations with separate SHAKE and Keccak-256 queries. -/
abbrev RangeHashComp := OracleComp LeanXmss.TwoHash

/-- The range's public parameter and secret PRF key in the two-hash model. -/
@[expose] def rangeKeys (r : LeafRange)
    (sk : SecretKey) : OracleComp LeanXmss.TwoHash (PublicParameter × List UInt8) :=
  keysOfOutput <$> shakeWithHash (rangeKeyInput sk r.first r.last) .keys

/-- The surrogate takes the first 18 SHAKE bytes. The 50-byte key read fits in the
same rate block and exposes only that prefix to the tree computation. -/
@[expose] def surrogateWithHash (p : PublicParameter) (sk : SecretKey)
    (l j : Nat) : RangeHashComp Digest :=
  Prod.fst <$>
      (keysOfOutput <$> shakeWithHash (thInput p (addressFields 8 0 l j) sk.bytes.toList) .keys)

/-- Evaluate the range tree with SHAKE derivations and Keccak-256 compression. -/
@[expose] def nodeWithHashes (r : LeafRange) (p : PublicParameter)
    (sk : SecretKey) : Nat → Nat → RangeHashComp Digest :=
  rangeTree r.first r.last (fun j => do
    let k : LeafIndex := ⟨j % lifetime, Nat.mod_lt _ (by decide)⟩
    leafHashWithHash p k (← oneTimePublicKeyWithHash p k sk))
    (fun l j x y => tweakableHashWithHash p (.node l j) (nodePayload x y)) (surrogateWithHash p sk)

/-- The byte signer interpreted with separate SHAKE and Keccak-256 queries. -/
@[expose] def signHashes (r : LeafRange) (sk : SecretKey) (req : SigningRequest) :
    RangeHashComp (Option Signature) := do
  if r.Contains req.leafIndex then
    let (p, key) ← rangeKeys r sk
    let root ← nodeWithHashes r p sk logLifetime 0
    let some (rho, opens) ← otsSignWithHash p key root req.leafIndex sk req.message | return none
    let path ← sequenceFin fun l : Fin logLifetime ↦
      nodeWithHashes r p sk l.val (Nat.xor (req.leafIndex.val / 2 ^ l.val) 1)
    return some (SignatureFields.toSignature ⟨req.leafIndex, rho, opens, path⟩)
  else return none

/-- The range-key algorithms with addressed Keccak-256 and SHAKE queries. The parameter
`win` selects the transcript event, for example unforgeability or acceptance outside the range. -/
@[expose] noncomputable def twoHashScheme (r : LeafRange)
    (win : QueryLog SigningOracleSpec → Forgery → Bool) :
    SchemeWithTwoHashes HashOutput ShakeOutput ShakeRead SecretKey PublicKey SecretKey
      SigningRequest (Option Signature) Forgery where
  sample := sampleSecretKeyVcv
  keygen sk := do
    let (p, _) ← rangeKeys r sk
    let root ← nodeWithHashes r p sk logLifetime 0
    return (PublicKeyFields.toPublicKey ⟨root, p⟩, sk)
  sign := signHashes r
  verify pk f := verifyWithHash pk.fields f.message f.signature.fields
  win := win

local notation "σ" => Common.TwoHash.twoHashOverPermutation digestBytesEquivBitVec
  ShakeRead.bytes shakeOutputOf

/-- SHAKE reads ending in the same rate block agree on their common prefix. -/
private theorem shake256_take (input : HashInput) (n length : Nat) (le : n ≤ length)
    (block : (n - 1) / LeanVM.Protocol.KeccakHash.rate =
      (length - 1) / LeanVM.Protocol.KeccakHash.rate) :
    List.take n <$> shake256 queryPermutation input length =
      shake256 queryPermutation input n := by
  simp only [shake256, block, bind_pure_comp, map_bind]
  apply bind_congr
  intro state
  simp only [Functor.map_map, List.take_take, Nat.min_eq_left le]

private theorem missing_sim (p : PublicParameter) (sk : SecretKey) (l j : Nat) :
    simulateQ σ (surrogateWithHash p sk l j) = surrogate queryPermutation p sk l j := by
  let input := thInput p (addressFields 8 0 l j) sk.bytes.toList
  have project := congrArg (Functor.map (f := OracleComp RandomPermutationOracles)
    (Prod.fst : PublicParameter × List UInt8 → PublicParameter)) (simulateQ_keyRead input)
  have take18 := congrArg (Functor.map (f := OracleComp RandomPermutationOracles)
    (ofLittleEndianBytes 18)) (shake256_take input 18 (18 + prfKeyByteCount) (by decide)
        (by decide))
  unfold surrogateWithHash surrogate
  rw [simulateQ_map]
  exact project.trans (by simpa only [bind_pure_comp, Functor.map_map,
      Function.comp_def] using take18)

private theorem node_sim (r : LeafRange) (p : PublicParameter) (sk : SecretKey) (l j : Nat) :
    simulateQ σ (nodeWithHashes r p sk l j) =
        prunedNode queryPermutation p sk r.first r.last l j := by
  apply rangeTree_map _ (fun _ _ => simulateQ_bind ..)
  · intro j
    simp only [leafNode, simulateQ_bind, simulateQ_leafHashWithHash,
        simulateQ_oneTimePublicKeyWithHash]
  · intro l j x y
    exact simulateQ_tweakableHashWithHash ..
  · exact missing_sim p sk

private theorem sign_sim (r : LeafRange) (sk : SecretKey) (req : SigningRequest) :
    simulateQ σ (signHashes r sk req) =
        prunedSign queryPermutation sk r.first r.last req.leafIndex req.message := by
  unfold signHashes prunedSign prunedSignFields
  split
  · simp only [simulateQ_bind, rangeKeys, simulateQ_keyRead, deriveRangeKeys, prunedSignWithKeys,
      map_bind, bind_assoc, pure_bind, node_sim, simulateQ_otsSignWithHash]
    refine bind_congr fun b ↦ bind_congr fun root ↦ bind_congr fun signed ↦ ?_
    rcases signed with _ | ⟨rho, opens⟩
    · simp
    · simp only [prunedPath, simulateQ_bind, simulateQ_pure, simulateQ_sequenceFin, node_sim,
        map_bind, map_pure, Option.map_some]
  · simp

/-- Computing both hash algorithms with the same permutation gives exactly the packed
scheme on bytes, including the signing failures and the supplied transcript predicate. -/
theorem twoHashScheme_overPermutation (r : LeafRange)
    (win : QueryLog SigningOracleSpec → Forgery → Bool) :
    (twoHashScheme r win).overPermutation digestBytesEquivBitVec ShakeRead.bytes shakeOutputOf =
      { schemeVcv r with winningCondition := win } := by
  unfold SchemeWithTwoHashes.overPermutation twoHashScheme schemeVcv
  congr 1
  · funext sk
    simp only [prunedKeygen, prunedKeygenFields, deriveRangeKeys, rangeKeys, simulateQ_bind,
      simulateQ_pure, simulateQ_keyRead, node_sim, map_bind, map_pure, bind_assoc, pure_bind]
  · exact funext fun sk ↦ funext (sign_sim r sk)
  · exact funext fun pk ↦ funext fun f ↦ simulateQ_verifyWithHash pk.fields f.message
      f.signature.fields

/-- The submitted leaf index lies outside the inclusive range. -/
@[expose] def outsideRange (r : LeafRange) (f : Forgery) : Bool :=
  !(decide (r.Contains f.signature.fields.leafIndex))

/-- The concrete probability of any verified transcript event is at most the two-hash experiment's
probability plus the sponge comparison for all permutation calls, including honest work.
The ideal adversary is the simulator's translation of the same real caller. -/
theorem verified_event_le_rom (r : LeafRange)
    (event : Rpm.SufCma.SigningLog SigningRequest (Option Signature) → Forgery → Bool)
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery) (q n : Nat)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q)
    (requests : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.signingRequestCost n) :
    let Q := Common.XmssCost.KeyGenerationAndSigning.keygenCost +
      (q + Common.XmssCost.KeyGenerationAndSigning.signCost * n) +
          Common.XmssCost.Verification.verifyCost
    let ideal := Common.TwoHash.romAdvOf digestBytesEquivBitVec XmssSecurity.xofReading
      fun pk ↦ Rpm.SufCma.adversaryToOracleComp (a pk)
    ENNReal.ofReal (Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame
      { scheme r with winningCondition := event } a)) (· = true)) ≤
      Pr{let z ← Common.TwoHash.romExperiment cut (twoHashScheme r
          (fun log f => event (log.map Rpm.SufCma.logEntry) f)) ideal}[z.1 = true]
        + (Q : ENNReal)^2 / 2^509 := by
  intro Q ideal
  let win : QueryLog SigningOracleSpec → Forgery →
      Bool := fun log f => event (log.map Rpm.SufCma.logEntry) f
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
      (q + Common.XmssCost.KeyGenerationAndSigning.signCost * n) +
          Common.XmssCost.Verification.verifyCost
    let ideal := Common.TwoHash.romAdvOf digestBytesEquivBitVec XmssSecurity.xofReading
      fun pk ↦ Rpm.SufCma.adversaryToOracleComp (a pk)
    ENNReal.ofReal (Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame
      { scheme r with winningCondition := fun _ ↦ outsideRange r } a)) (· = true)) ≤
      Pr{let z ← Common.TwoHash.romExperiment cut (twoHashScheme r
          (fun _ ↦ outsideRange r)) ideal}[z.1 = true]
        + (Q : ENNReal)^2 / 2^509 :=
  verified_event_le_rom r (fun _ => outsideRange r) a q n direct requests

/-- It suffices to bound the real two-hash caller with SHAKE answered by any fixed
function. Keccak-256 retains its lazy cache and the adversary keeps its private randomness. -/
theorem romExterior_le_of_fixed_shake (r : LeafRange)
    (main : PublicKey → OracleComp
      (Common.TwoHash.World HashOutput ShakeOutput + SigningOracleSpec) Forgery) (b : ENNReal)
    (fixed : ∀ g : HashInput → ShakeOutput,
      let P := Common.TwoHash.romGame cut (twoHashScheme r (fun _ ↦ outsideRange r)) main
      Pr{let z ← (simulateQ HashSpec.romImpl (simulateQ (Common.TwoHash.fixSecond g) P)).run' ∅}[z =
          true] ≤ b) :
    Pr{let z ← Common.TwoHash.romExperiment cut (twoHashScheme r
        (fun _ ↦ outsideRange r)) main}[z.1 = true] ≤ b := by
  rw [Common.TwoHash.prob_romExperiment]
  exact Common.TwoHash.pr_le_of_fixed_second _ _ b fixed

/-- info: 'LeanXmss.Pruned.exterior_le_rom' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exterior_le_rom

end LeanXmss.Pruned
end
