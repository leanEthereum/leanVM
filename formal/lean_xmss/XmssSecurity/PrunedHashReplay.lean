module

public import XmssSecurity.PrunedSigningOracle
import all XmssSecurity.PrunedSigningOracle
import all XmssSecurity.PrunedSetup
import all XmssSecurity.Proof.Bridge.Verify

/-! # Replay of the hash-oracle range signer at a fixed permutation -/

public section
namespace LeanXmss.Pruned
open HashSig HashSig.OverPermutation Verification KeyGenerationAndSigning VerifierWitness
open OracleComp OracleSpec Common
open XmssSecurity.Bridge (packedSelection)
set_option backward.isDefEq.respectTransparency false

private theorem selection_succ (h : Hash) (p root : Digest) (req : SigningRequest)
    (base : Randomizer) (n t : Nat) :
    let rho := randomizerTrial base t
    let digest := simulateQ h (messageDigestWithHash p root req.leafIndex req.message rho)
    simulateQ h (packedSelection p root req.leafIndex req.message base (n+1) t) =
      match Codeword.decode digest with
      | none => simulateQ h (packedSelection p root req.leafIndex req.message base n (t+1))
      | some d => some (rho,d) := by
  dsimp only
  let k := req.leafIndex
  let rho := randomizerTrial base t
  let d := simulateQ h (messageDigestWithHash p root k req.message rho)
  have trial : XmssSecurity.Concrete.trialRandomness base t = rho := rfl
  rw [packedSelection,simulateQ_bind,Common.bind_id,trial,
    ← XmssSecurity.Bridge.messageDigest_eq p root k req.message rho,
    ← XmssSecurity.Bridge.decode_eq d]
  cases hd : Codeword.decode d with
  | none => rfl
  | some w => rfl

private theorem eval_signed (h : Hash) (p root : Digest) (starts : LeafIndex → ChainIndex → Digest)
    (req : SigningRequest) (base : Randomizer) (n t : Nat) :
    simulateQ h (signedOpenings p root starts req base n t) =
      (simulateQ h (packedSelection p root req.leafIndex req.message base n t)).map (fun pair =>
        (pair.1,simulateQ h (openings p starts req.leafIndex (fun i => (pair.2 i).val)))) := by
  rw [signedOpenings,simulateQ_bind,Common.bind_id]
  cases simulateQ h (packedSelection p root req.leafIndex req.message base n t) with
  | none => rfl
  | some z => cases z; rw [simulateQ_bind]; rfl

private theorem signedOpenings_eq (π : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState)
    (sk : SecretKey) (p root : Digest) (req : SigningRequest) (base : Randomizer) (n t : Nat) :
    simulateQ (r := Id) (fun x => keccakHash (m := Id) π x)
      (signedOpenings p root (fun k => otsSecrets (m := Id) π p k sk) req base n t) =
      otsSignFrom (m := Id) π p root req.leafIndex sk req.message base n t := by
  let h : Hash := fun x => keccakHash (m := Id) π x
  change simulateQ h _ = _
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [eval_signed,selection_succ,otsSignFrom_succ,Common.bind_id]
    have msg : simulateQ h (messageDigestWithHash p root req.leafIndex req.message (randomizerTrial base t)) =
        messageDigest (m := Id) π p root req.leafIndex req.message (randomizerTrial base t) := rfl
    rw [msg]
    cases hd : Codeword.decode (messageDigest (m := Id) π p root req.leafIndex req.message
        (randomizerTrial base t)) with
    | none => exact (eval_signed h p root _ req base n (t+1)).symm.trans (ih _)
    | some d =>
      exact congrArg (fun v => some (randomizerTrial base t,v)) (openings_eq π p _ req.leafIndex (fun i => (d i).val))

/-- Using one concrete permutation for both hash functions gives exactly the scheme's
byte signer, for in-range, failed and out-of-range requests. -/
theorem rangeSignWithHash_eq_prunedSign
    (π : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState)
    (sk : SecretKey) (r : LeafRange) (req : SigningRequest) :
    let keys := deriveRangeKeys (m := Id) π sk r.first r.last
    let nodes := prunedNode (m := Id) π keys.1 sk r.first r.last
    simulateQ (r := Id) (fun x => keccakHash (m := Id) π x)
      (rangeSignWithHash r keys.1 (nodes logLifetime 0) keys.2
        (fun k => otsSecrets (m := Id) π keys.1 k sk) nodes req) =
      prunedSign (m := Id) π sk r.first r.last req.leafIndex req.message := by
  let keys := deriveRangeKeys (m := Id) π sk r.first r.last
  let p := keys.1
  let nodes := prunedNode (m := Id) π p sk r.first r.last
  let root := nodes logLifetime 0
  let h : Hash := fun x => keccakHash (m := Id) π x
  change simulateQ h (rangeSignWithHash r p root keys.2 _ nodes req) = _
  by_cases inside : r.first.val ≤ req.leafIndex.val ∧ req.leafIndex.val ≤ r.last.val
  · simp only [rangeSignWithHash,ite_eq_left inside,prunedSign,prunedSignFields,Common.bind_id]
    change simulateQ h _ = Option.map SignatureFields.toSignature
      (prunedSignWithKeys (m := Id) π sk p keys.2 root r.first r.last req.leafIndex req.message)
    let base := randomizerBaseOf (m := Id) π keys.2 p req.message req.leafIndex
    have eqbase : simulateQ h (randomizerBaseWithHash keys.2 p req.message req.leafIndex) = base := rfl
    have eqs := signedOpenings_eq π sk p root req base randomizerAttemptLimit 0
    rw [simulateQ_bind,Common.bind_id,eqbase,simulateQ_bind,Common.bind_id,eqs]
    have eqots : otsSignFrom (m := Id) π p root req.leafIndex sk req.message base randomizerAttemptLimit 0 =
        otsSign (m := Id) π p keys.2 root req.leafIndex sk req.message := rfl
    rw [eqots,prunedSignWithKeys,Common.bind_id]
    generalize otsSign (m := Id) π p keys.2 root req.leafIndex sk req.message = z
    cases z with
    | none => rfl
    | some v =>
      cases v
      simp only [prunedPath,Common.sequence_id,Common.bind_id]
      rfl
  · simp only [rangeSignWithHash,prunedSign,prunedSignFields,ite_eq_right inside,simulateQ_pure]
    rfl

/-- Generate the range keys, WOTS secrets and missing-node digests using a fixed SHAKE
permutation. The shared Keccak-256 oracle supplies the hashing in setup, each signing
request, and final verification. -/
def exteriorGameOfKey (derive : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState)
    (sk : SecretKey) (r : LeafRange) (adversary : PublicKey → RangeClient) :
    ProbComp (Bool × HashSpec.QueryCache) :=
  let keys := deriveRangeKeys (m := Id) derive sk r.first r.last
  let starts := fun k => otsSecrets (m := Id) derive keys.1 k sk
  setupOutsideGame r keys.1 starts (surrogate (m := Id) derive keys.1 sk)
    (fun nodes pk => serveRange r keys.1 pk.fields.root keys.2 starts nodes (adversary pk))

/-- With the SHAKE permutation and secret key fixed before the independent Keccak-256
random oracle, an adaptive adversary making `q` direct hash calls gets an out-of-range
signature accepted with probability at most `(q+33)/2^144`, over any signing history. -/
theorem pr_exteriorGameOfKey_le (derive : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState)
    (sk : SecretKey) (r : LeafRange) (adversary : PublicKey → RangeClient) (q : Nat)
    (budget : ∀ pk, QueryCostAtMost (adversary pk) rangeDirectCost q) :
    Pr{let z ← exteriorGameOfKey derive sk r adversary}[z.1 = true] ≤
      ((q+33 : Nat) : ENNReal)/2^144 := by
  apply pr_signed_outside_le _ _ _ _ _ _ _ _ budget
  unfold deriveRangeKeys shake256
  simp only [Common.bind_id,Common.pure_id,List.length_drop,List.length_take]
  change min 50 (rateBytes _).length - 18 = 32
  rw [length_rateBytes]
  decide

/-- info: 'LeanXmss.Pruned.pr_exteriorGameOfKey_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pr_exteriorGameOfKey_le

end LeanXmss.Pruned
end
