module

public import XmssSecurity.PrunedSetup
import XmssSecurity.PrunedOracle
import XmssSecurity.Proof.PackedStructural
import Common.WithHash
import XmssSecurity.Proof.PackedSelection
import XmssSecurity.Proof.Bridge.Verify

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

/-- The selected randomizer and WOTS openings of a successful range signing request. -/
@[expose] def signedOpenings (p root : Digest) (starts : LeafIndex → ChainIndex → Digest)
    (req : SigningRequest) (base : Randomizer) (attempts trial : Nat) :
    OracleComp HashSpec (Option (Randomizer × (ChainIndex → Digest))) := do
  let some (rho,
      d) ← packedSelection p root req.leafIndex req.message base attempts trial | return none
  let values ← openings p starts req.leafIndex (fun i => (d i).val)
  return some (rho,values)

/-- Sign with fixed SHAKE-derived keys and the authentication path from the setup tree. -/
@[expose] def rangeSignWithHash (r : LeafRange) (p root : Digest) (key : List UInt8)
    (starts : LeafIndex → ChainIndex → Digest) (nodes : NodeTable) (req : SigningRequest) :
    OracleComp HashSpec (Option Signature) := do
  let k := req.leafIndex
  if r.Contains k then
    let base ← randomizerBaseWithHash key p req.message k
    let some (rho,
        values) ← signedOpenings p root starts req base randomizerAttemptLimit 0 | return none
    let path := fun l : Fin logLifetime => nodes l.val ((k.val / 2^l.val) ^^^ 1)
    return some (SignatureFields.toSignature ⟨k,rho,values,path⟩)
  else return none

-- Identify the lifted oracle computations with their concrete handlers.
set_option backward.isDefEq.respectTransparency false in
/-- Message-digest trials incur zero structural query cost. -/
theorem selection_free (p root : Digest) (allow : StructuralSite → HashInput → Prop) (k : LeafIndex)
    (m : Message) (base : Randomizer) (n t : Nat) :
    QueryCostAtMost (packedSelection p root k m base n t)
        (fun x => siteFee p allow (.inr x)) 0 := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    unfold packedSelection
    apply QueryCostAtMost.bind (a := 0) (b := 0)
    · rw [← XmssSecurity.Bridge.messageDigest_eq]
      exact ((isWeightBound_query (spec := HashSpec) _ _).bind (b := 0)
        (fun _ => isWeightBound_pure _ _ 0)).mono (siteFee_digest ..).le
    · intro _
      split
      · trivial
      · exact ih _

/-- Reading the initial randomizer incurs zero structural fee. -/
theorem base_free (p : PublicParameter) (allow : StructuralSite → HashInput → Prop)
    (key : List UInt8) (keyLength : key.length = prfKeyByteCount) (m : Message) (k : LeafIndex) :
    QueryCostAtMost (randomizerBaseWithHash (m := OracleComp HashSpec) key p m k)
        (fun x => siteFee p allow (.inr x)) 0 := by
  classical
  have zero : siteFee p allow (.inr (randomizerInput key p m k)) = 0 := by
    apply siteFee_eq_zero
    rintro ⟨s, loc, _⟩
    exact atSite_ne_randomizerInput loc key keyLength m k rfl
  exact ((isWeightBound_query (spec := HashSpec) _ _).bind (b := 0)
    (fun _ => isWeightBound_pure _ _ 0)).mono zero.le

/-- A range signing request incurs zero authentication-path query cost. -/
theorem sign_free (r : LeafRange) (p root : Digest) (key : List UInt8)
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
abbrev RangeClient := OracleComp ((unifSpec + HashSpec) +
    (SigningRequest →ₒ Option Signature)) Forgery

/-- Run a signing interface against the adversary's own coins and direct hash queries. -/
@[expose] def serveWith (sign : SigningRequest → OracleComp HashSpec (Option Signature))
    (client : RangeClient) : OracleComp (unifSpec + HashSpec) Forgery :=
  simulateQ (fun t => match t with
    | .inl x => (unifSpec + HashSpec).query x
    | .inr req => liftM (sign req)) client

/-- A signing interface preserves a query budget if honest signing is free and each
forwarded query costs at most its charge in the adversary's budget. -/
theorem serveWith_cost (sign : SigningRequest → OracleComp HashSpec (Option Signature))
    (client : RangeClient) (charge : _ → Nat) (fee : (unifSpec + HashSpec).Domain → Nat)
    (direct : ∀ t, fee t ≤ charge (.inl t))
    (free : ∀ r, QueryCostAtMost (sign r) (fun x => fee (.inr x)) 0)
    {q : Nat} (budget : QueryCostAtMost client charge q) :
    QueryCostAtMost (serveWith sign client) fee q := by
  apply isWeightBound_simulateQ _ charge _ _ budget
  rintro (t | r)
  · exact (isWeightBound_query ..).mono (direct t)
  · exact (isWeightBound_simulateQ _ _ _
      (fun x => isWeightBound_query (spec := unifSpec + HashSpec) _ (.inr x))
          (free r)).mono (Nat.zero_le _)

/-- Run the range signer on its real randomizer and chain hash inputs. Private
coins and the adversary's direct hash queries share the underlying oracle world. -/
@[expose] def serveRange (r : LeafRange) (p root : Digest) (key : List UInt8)
    (starts : LeafIndex → ChainIndex → Digest) (nodes : NodeTable) (client : RangeClient) :
    OracleComp (unifSpec + HashSpec) Forgery :=
  serveWith (rangeSignWithHash r p root key starts nodes) client

/-- The adversary's own Keccak-256 queries consume the budget. Signing requests and
private randomness have weight zero. -/
@[expose] def rangeDirectCost : ((unifSpec + HashSpec) +
    (SigningRequest →ₒ Option Signature)).Domain → Nat
  | .inl (.inr _) => 1
  | _ => 0

private theorem serveRange_cost (r : LeafRange) (p root : Digest) (key : List UInt8)
    (keyLength : key.length = prfKeyByteCount) (starts : LeafIndex → ChainIndex → Digest)
    (nodes : NodeTable) (client : RangeClient) (q : Nat)
        (budget : QueryCostAtMost client rangeDirectCost q) :
    QueryCostAtMost (serveRange r p root key starts nodes client) (pathFee r p nodes) q := by
  apply serveWith_cost _ _ _ _ _ (sign_free r p _ key keyLength starts nodes) budget
  rintro (n | x)
  · exact le_rfl
  · exact siteFee_le_one ..

/-- A submitted index belongs to the range and each sibling equals the digest supplied
by the reference tree at that height. -/
abbrev authenticPath (r : LeafRange) (nodes : NodeTable) (f : Forgery) : Prop :=
  let s := f.signature.fields
  (r.Contains s.leafIndex) ∧
    ∀ l : Fin logLifetime, s.authenticationPath l = nodes l.val (s.leafIndex.val / 2^l.val ^^^ 1)

/-- With the parameter, PRF key, chain starts and surrogates fixed, an adversary making
at most `q` direct Keccak-256 random-oracle queries and arbitrary signing requests obtains
acceptance outside the range or with an altered authentication path with probability
at most `(q+33)/2^144`. -/
theorem pr_signed_badPath_le (r : LeafRange) (p : PublicParameter) (key : List UInt8)
    (keyLength : key.length = prfKeyByteCount) (starts : LeafIndex → ChainIndex → Digest)
    (missing : NodeTable) (adversary : PublicKey → RangeClient) (q : Nat)
    (budget : ∀ pk, QueryCostAtMost (adversary pk) rangeDirectCost q) :
    Pr{let z ← setupCheckedPathGame r p starts missing (authenticPath r) (fun nodes pk =>
      serveRange r p pk.fields.root key starts nodes (adversary pk))}[z.1 = true] ≤
      ((q+33 : Nat) : ℝ≥0∞)/2^144 := by
  apply pr_setup_checkedPath_le r p starts missing _ (fun _ _ inside path => ⟨inside,path⟩)
  exact fun nodes pk => serveRange_cost r p pk.fields.root key keyLength starts nodes
      (adversary pk) q (budget pk)

end LeanXmss.Pruned
end
