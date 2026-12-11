module

public import XmssSecurity.PrunedSetup
import all XmssSecurity.PrunedSetup
import all XmssSecurity.PrunedOracle
import all XmssSecurity.Proof.PackedStructural
import all Common.WithHash
import XmssSecurity.Proof.PackedSelection
import all XmssSecurity.Proof.Bridge.Verify

/-! # Out-of-range forgery with adaptive signing in the packed hash-oracle model

SHAKE-derived values may be fixed and public. Key generation hashes the real WOTS chains
and Merkle nodes. Signing and verification consult the same Keccak-256 random oracle.
The signing oracle returns the addressed sibling at each level, including surrogates.
-/

public section
namespace LeanXmss.Pruned
open HashSig HashSig.OverPermutation Verification KeyGenerationAndSigning VerifierWitness
open OracleComp OracleSpec Common
open XmssSecurity.Bridge (packedSelection)
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

private def signedOpenings (p root : Digest) (starts : LeafIndex → ChainIndex → Digest)
    (req : SigningRequest) (base : Randomizer) (attempts trial : Nat) :
    OracleComp HashSpec (Option (Randomizer × (ChainIndex → Digest))) := do
  let some (rho,d) ← packedSelection p root req.leafIndex req.message base attempts trial | return none
  let values ← openings p starts req.leafIndex (fun i => (d i).val)
  return some (rho,values)

/-- Sign with fixed SHAKE-derived keys and the authentication path from the setup tree. -/
def rangeSignWithHash (r : LeafRange) (p root : Digest) (key : List UInt8)
    (starts : LeafIndex → ChainIndex → Digest) (nodes : NodeTable) (req : SigningRequest) :
    OracleComp HashSpec (Option Signature) := do
  let k := req.leafIndex
  if r.first.val ≤ k.val ∧ k.val ≤ r.last.val then
    let base ← randomizerBaseWithHash key p req.message k
    let some (rho,values) ← signedOpenings p root starts req base randomizerAttemptLimit 0 | return none
    let path := fun l : Fin logLifetime => nodes l.val ((k.val / 2^l.val) ^^^ 1)
    return some (SignatureFields.toSignature ⟨k,rho,values,path⟩)
  else return none

private theorem message_free (p : PublicParameter) (allow : StructuralSite → HashInput → Prop)
    (k : LeafIndex) (m : Message) (root rho : Digest) :
    siteFee p allow (.inr (digestInput rho p root m k)) = 0 := by
  classical
  apply ite_eq_right
  rintro ⟨s,loc,_⟩
  exact atSite_ne_digest loc _ _ _ _ _ rfl

private theorem selection_free (p root : Digest) (allow : StructuralSite → HashInput → Prop) (k : LeafIndex)
    (m : Message) (base : Randomizer) (n t : Nat) :
    QueryCostAtMost (packedSelection p root k m base n t) (fun x => siteFee p allow (.inr x)) 0 := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    unfold packedSelection
    apply QueryCostAtMost.bind (a := 0) (b := 0)
    · rw [← XmssSecurity.Bridge.messageDigest_eq]
      exact ((isWeightBound_query (spec := HashSpec) _ _).bind (b := 0)
        (fun _ => isWeightBound_pure _ _ 0)).mono (message_free ..).le
    · intro _
      split
      · trivial
      · exact ih _

private theorem base_free (p : PublicParameter) (allow : StructuralSite → HashInput → Prop)
    (key : List UInt8) (keyLength : key.length = prfKeyByteCount) (m : Message) (k : LeafIndex) :
    QueryCostAtMost (randomizerBaseWithHash (m := OracleComp HashSpec) key p m k) (fun x => siteFee p allow (.inr x)) 0 := by
  classical
  have zero : siteFee p allow (.inr (randomizerInput key p m k)) = 0 := by
    apply ite_eq_right
    rintro ⟨s,⟨payload,size,eq⟩,_⟩
    have len := congrArg List.length eq
    cases s <;> simp [randomizerInput,framedMessage,context,thInput,hasherInput,addressBytes,
      littleEndianBytes,bigEndianBytes,size,payloadSize,chainCount,keyLength,prfKeyByteCount] at len
  exact ((isWeightBound_query (spec := HashSpec) _ _).bind (b := 0)
    (fun _ => isWeightBound_pure _ _ 0)).mono zero.le

private theorem sign_free (r : LeafRange) (p root : Digest) (key : List UInt8)
    (keyLength : key.length = prfKeyByteCount) (starts : LeafIndex → ChainIndex → Digest)
    (nodes : NodeTable) (req : SigningRequest) :
    QueryCostAtMost (rangeSignWithHash r p root key starts nodes req)
      (fun x => pathFee r p nodes (.inr x)) 0 := by
  classical
  unfold rangeSignWithHash
  dsimp only
  split
  · apply QueryCostAtMost.bind (a := 0) (b := 0)
    · exact base_free _ _ key keyLength _ _
    · intro base
      apply QueryCostAtMost.bind (a := 0) (b := 0)
      · apply (selection_free p root _ _ _ base _ _).bind (b := 0)
        rintro (_|⟨rho,d⟩)
        · trivial
        · exact (openings_free r p nodes starts _ _).bind (b := 0) fun _ => isWeightBound_pure _ _ 0
      · rintro (_|⟨_,_⟩) <;> trivial
  · trivial

/-- An adaptive adversary with private coins, direct hashes, and range-signing requests. -/
abbrev RangeClient := OracleComp ((unifSpec + HashSpec) + (SigningRequest →ₒ Option Signature)) Forgery

/-- Run the packed range signer on its real randomizer and chain hash inputs. Private
coins and the caller's direct hash queries share the underlying oracle world. -/
def serveRange (r : LeafRange) (p root : Digest) (key : List UInt8)
    (starts : LeafIndex → ChainIndex → Digest) (nodes : NodeTable) (client : RangeClient) :
    OracleComp (unifSpec + HashSpec) Forgery :=
  simulateQ (fun t => match t with
    | .inl x => (unifSpec + HashSpec).query x
    | .inr req => liftM (rangeSignWithHash r p root key starts nodes req)) client

/-- The adversary's own Keccak-256 queries consume the budget. Signing requests and
private randomness have weight zero. -/
def rangeDirectCost : ((unifSpec + HashSpec) + (SigningRequest →ₒ Option Signature)).Domain → Nat
  | .inl (.inr _) => 1
  | _ => 0

private theorem serveRange_cost (r : LeafRange) (p root : Digest) (key : List UInt8)
    (keyLength : key.length = prfKeyByteCount) (starts : LeafIndex → ChainIndex → Digest)
    (nodes : NodeTable) (client : RangeClient) (q : Nat) (budget : QueryCostAtMost client rangeDirectCost q) :
    QueryCostAtMost (serveRange r p root key starts nodes client) (pathFee r p nodes) q := by
  apply isWeightBound_simulateQ _ rangeDirectCost _ _ budget
  rintro ((n|x)|req)
  · exact isWeightBound_query ..
  · apply (isWeightBound_query ..).mono
    classical
    change (if _ then 1 else 0) ≤ 1
    split <;> decide
  · exact isWeightBound_simulateQ _ _ _ (fun x => isWeightBound_query (spec := unifSpec + HashSpec) _ (.inr x))
      (sign_free r p _ key keyLength starts nodes req)

/-- Out-of-range forgery with arbitrary adaptive signing requests. The SHAKE-derived
inputs are fixed before the Keccak-256 random oracle is sampled. -/
theorem pr_signed_outside_le (r : LeafRange) (p : PublicParameter) (key : List UInt8)
    (keyLength : key.length = prfKeyByteCount) (starts : LeafIndex → ChainIndex → Digest)
    (missing : NodeTable) (adversary : PublicKey → RangeClient) (q : Nat)
    (budget : ∀ pk, QueryCostAtMost (adversary pk) rangeDirectCost q) :
    Pr{let z ← setupOutsideGame r p starts missing (fun nodes pk =>
      serveRange r p pk.fields.root key starts nodes (adversary pk))}[z.1 = true] ≤
      ((q+33 : Nat) : ℝ≥0∞)/2^144 := by
  apply pr_setup_outside_verify_le
  exact fun nodes pk => serveRange_cost r p pk.fields.root key keyLength starts nodes (adversary pk) q (budget pk)

/-- A submitted index belongs to the interval and each sibling equals the digest supplied
by the reference tree at that height. -/
def authenticPath (r : LeafRange) (nodes : NodeTable) (f : Forgery) : Prop :=
  let s := f.signature.fields
  (r.first.val ≤ s.leafIndex.val ∧ s.leafIndex.val ≤ r.last.val) ∧
    ∀ l : Fin logLifetime, s.authenticationPath l = nodes l.val (s.leafIndex.val / 2^l.val ^^^ 1)

open Classical in
/-- After arbitrarily many adaptive range signatures, acceptance outside the range or
with any altered authentication sibling inside the range costs at most one path match.
The SHAKE-derived values are fixed before the shared Keccak-256 random oracle is sampled. -/
theorem pr_signed_badPath_le (r : LeafRange) (p : PublicParameter) (key : List UInt8)
    (keyLength : key.length = prfKeyByteCount) (starts : LeafIndex → ChainIndex → Digest)
    (missing : NodeTable) (adversary : PublicKey → RangeClient) (q : Nat)
    (budget : ∀ pk, QueryCostAtMost (adversary pk) rangeDirectCost q) :
    Pr{let z ← setupCheckedPathGame r p starts missing (authenticPath r) (fun nodes pk =>
      serveRange r p pk.fields.root key starts nodes (adversary pk))}[z.1 = true] ≤
      ((q+33 : Nat) : ℝ≥0∞)/2^144 := by
  apply pr_setup_checkedPath_le r p starts missing _ (fun _ _ inside path => ⟨inside,path⟩)
  exact fun nodes pk => serveRange_cost r p pk.fields.root key keyLength starts nodes (adversary pk) q (budget pk)

/-- info: 'LeanXmss.Pruned.pr_signed_outside_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pr_signed_outside_le

end LeanXmss.Pruned
end
