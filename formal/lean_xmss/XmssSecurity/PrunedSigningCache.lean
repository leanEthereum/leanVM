module

public import XmssSecurity.PrunedReplay
import all XmssSecurity.PrunedSigningOracle
import all XmssSecurity.PrunedSetup
import all XmssSecurity.Proof.Bridge.Seed
import XmssSecurity.Proof.PackedSelection
import XmssSecurity.Proof.PackedVerifierCost

/-! # Structural matches after adaptive range signatures

Key generation has already cached the WOTS prefixes used by every successful signature.
The randomizer search and base derivation use separate input domains. Together these
facts let the caller spend its entire structural budget on direct queries.
-/

public section
namespace LeanXmss.Pruned
open HashSig HashSig.OverPermutation Verification KeyGenerationAndSigning VerifierWitness
open OracleComp OracleSpec Common XmssSecurity.Seeded DeterministicSigning
open XmssSecurity.Bridge (packedSelection)
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

private def signCached (r : LeafRange) (p root : Digest) (key : List UInt8)
    (ref : RangeReference) (req : SigningRequest) : OracleComp HashSpec (Option Signature) := do
  let k := req.leafIndex
  if r.first.val ≤ k.val ∧ k.val ≤ r.last.val then
    let base ← randomizerBaseWithHash key p req.message k
    let some (rho,d) ← packedSelection p root k req.message base randomizerAttemptLimit 0 | return none
    let path := fun l : Fin logLifetime => ref.nodes l.val ((k.val / 2^l.val) ^^^ 1)
    return some (SignatureFields.toSignature ⟨k,rho,fun i => ref.chains k i (d i).val,path⟩)
  else return none

private theorem erase_openings (r : LeafRange) (p root : Digest) (key : List UInt8)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable) (req : SigningRequest)
    (c : HashSpec.QueryCache) (resolved : Resolves c (setupNode r p starts missing logLifetime 0) root) :
    let ref := setupReference r p starts missing (fun x => (c x).getD 0)
    Erases c (rangeSignWithHash r p root key starts ref.nodes req) (signCached r p root key ref req) := by
  intro ref
  unfold rangeSignWithHash signCached
  dsimp only
  split
  · rename_i inside
    apply (Erases.refl c _).bind
    intro base
    simp only [signedOpenings,bind_assoc]
    apply (Erases.refl c _).bind
    rintro (_|⟨rho,d⟩)
    · simp only [pure_bind]; exact .refl _ _
    · simp only [bind_assoc]
      apply (erases_pure_of_resolves (setup_resolves_openings r p starts missing c root resolved
        req.leafIndex inside (fun i => (d i).val) (fun i => by have b : (d i).val < 4 := (d i).isLt; omega))).bind_known
      simp only [pure_bind]
      exact .refl _ _
  · exact .refl _ _

private theorem cached_cost (r : LeafRange) (p root : Digest) (key : List UInt8)
    (size : key.length = prfKeyByteCount) (ref : RangeReference) (req : SigningRequest) :
    QueryCostAtMost (signCached r p root key ref req) (fun x => siteFee p (ref.eligibleInput r p) (.inr x)) 0 := by
  unfold signCached
  dsimp only
  split
  · apply (base_free p _ key size _ _).bind (b := 0)
    intro base
    apply (selection_free p root _ _ _ base _ _).bind (b := 0)
    rintro (_|⟨rho,d⟩) <;> trivial
  · trivial

private def serveCached (r : LeafRange) (p root : Digest) (key : List UInt8)
    (ref : RangeReference) (a : RangeClient) : OracleComp (unifSpec + HashSpec) Forgery :=
  simulateQ (fun t => match t with
    | .inl x => (unifSpec + HashSpec).query x
    | .inr req => liftM (signCached r p root key ref req)) a

/-- Charge direct queries at the public parameter's structural addresses. Message
digests, PRF inputs, private coins and honest signing have weight zero. -/
noncomputable def rangeStructuralCost (p : PublicParameter) :
    ((unifSpec + HashSpec) + (SigningRequest →ₒ Option Signature)).Domain → Nat
  | .inl (.inr x) => by classical exact if ∃ s, AtSite p s x then 1 else 0
  | _ => 0

/-- Each physical direct query contributes at most one structural charge. -/
theorem rangeStructuralCost_le (p : PublicParameter) (t) : rangeStructuralCost p t ≤ rangeDirectCost t := by
  rcases t with (n|x)|req
  · exact le_rfl
  · classical
    change (if _ then 1 else 0) ≤ 1
    split <;> decide
  · exact le_rfl

private theorem serve_cached_cost (r : LeafRange) (p root : Digest) (key : List UInt8)
    (size : key.length = prfKeyByteCount) (ref : RangeReference) (a : RangeClient) (q : Nat)
    (budget : QueryCostAtMost a (rangeStructuralCost p) q) :
    QueryCostAtMost (serveCached r p root key ref a) (siteFee p (ref.eligibleInput r p)) q := by
  apply isWeightBound_simulateQ _ (rangeStructuralCost p) _ _ budget
  rintro ((n|x)|req)
  · exact isWeightBound_query ..
  · apply (isWeightBound_query ..).mono
    classical
    change (if ∃ s, AtSite p s x ∧ ref.eligibleInput r p s x then 1 else 0) ≤
      (if ∃ s, AtSite p s x then 1 else 0)
    split
    · next h =>
        obtain ⟨s,addr,_⟩ := h
        rw [ite_eq_left (show ∃ t, AtSite p t x from ⟨s,addr⟩)]
    · exact Nat.zero_le _
  · exact isWeightBound_simulateQ _ _ _ (fun x => isWeightBound_query (spec := unifSpec + HashSpec) _ (.inr x))
      (cached_cost r p root key size ref req)

/-- With a fixed SHAKE-derived key, the actual range signer and any number of
adaptive signing requests add zero to the collision budget. The continuation can
inspect the submission and run verification. Its eligible calls have budget `b`. -/
theorem pr_signed_structural_le {α : Type} (r : LeafRange) (p : PublicParameter)
    (key : List UInt8) (size : key.length = prfKeyByteCount)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable)
    (a : PublicKey → RangeClient) (q b : Nat)
    (finish : RangeReference → PublicKey → Forgery → OracleComp (unifSpec + HashSpec) α)
    (direct : ∀ pk, QueryCostAtMost (a pk) (rangeStructuralCost p) q)
    (tail : ∀ ref pk f, QueryCostAtMost (finish ref pk f) (siteFee p (ref.eligibleInput r p)) b) :
    Pr{let z ← structuralExperiment r p starts missing (fun ref pk =>
      serveRange r p pk.fields.root key starts ref.nodes (a pk) >>= finish ref pk)}[
      SiteMatch p (z.1.eligibleInput r p) z.1.digest z.2.2] ≤ ((q+b : Nat) : ℝ≥0∞)/2^144 := by
  unfold structuralExperiment
  apply prEvent_bind_le_of_forall_le_of_support
  rintro ⟨root,c⟩ hc
  let ref := setupReference r p starts missing (fun x => (c x).getD 0)
  let pk := PublicKeyFields.toPublicKey ⟨root,p⟩
  have resolved : Resolves c (setupNode r p starts missing logLifetime 0) root := by
    apply resolves_of_run _ ∅ (root,c)
    rw [← XmssSecurity.simulate_lift_hash]
    exact hc
  have fields : pk.fields.root = root := by simp [pk,PublicKeyFields.toPublicKey_fields]
  have same (client : RangeClient) : Erases (worldKnown c)
      (serveRange r p root key starts ref.nodes client) (serveCached r p root key ref client) := by
    induction client using OracleComp.inductionOn with
    | pure => exact .pure _
    | query_bind t k ih =>
      simp only [serveCached,serveRange,simulateQ_bind,simulateQ_spec_query] at ih ⊢
      apply Erases.bind _ _ _ ih
      cases t with
      | inl => exact .refl _ _
      | inr req => exact (erase_openings r p root key starts missing req c resolved).lift_hash
  simp only [bind_pure_comp,prEvent_map]
  change Pr{let z ← (simulateQ HashSpec.romImpl (serveRange r p pk.fields.root key starts ref.nodes (a pk) >>=
    finish ref pk)).run c}[SiteMatch p (ref.eligibleInput r p) ref.digest z.2] ≤ _
  rw [fields]
  have eq := (same (a pk)).bind (finish ref pk) (finish ref pk) fun f => Erases.refl _ _
  refine Eq.trans_le ((eq.evalDist_run c le_rfl).prEvent_eq
    (fun z => SiteMatch p (ref.eligibleInput r p) ref.digest z.2)) ?_
  apply pr_site_match_le
  · exact setup_structural_clean r p starts missing (root,c) hc
  · exact (serve_cached_cost r p root key size ref (a pk) q (direct pk)).bind (tail ref pk)

private theorem verifier_site_cost (p : PublicParameter) (allow : StructuralSite → HashInput → Prop)
    (pk : PublicKeyFields) (f : Forgery) :
    QueryCostAtMost (spec := HashSpec) (verifyWithHash pk f.message f.signature.fields)
      (fun x => siteFee p allow (.inr x)) 102 := by
  classical
  have tweak (d : HashDomain) (v : HashInput) : QueryCostAtMost (spec := HashSpec)
      (tweakableHashWithHash pk.parameter d v) (fun x => siteFee p allow (.inr x)) 1 := by
    apply ((isWeightBound_query (spec := HashSpec) _ _).bind (b := 0) (fun _ => isWeightBound_pure _ _ 0)).mono
    change (if _ then 1 else 0) ≤ 1
    split <;> decide
  apply verify_by_role pk f.message f.signature.fields _ 0 1 1 1
  · apply ((isWeightBound_query (spec := HashSpec) _ _).bind (b := 0) (fun _ => isWeightBound_pure _ _ 0)).mono
    change (if _ then 1 else 0) ≤ 0
    apply (ite_eq_right _).le
    rintro ⟨s,loc,_⟩
    exact atSite_ne_digest loc _ _ _ _ _ rfl
  · exact fun _ _ _ => tweak ..
  · intro ends; unfold leafHashWithHash; exact tweak ..
  · exact fun _ _ _ _ => tweak ..

/-- The setup reference, submitted forgery, verifier decision and final shared cache. -/
def observedSubmission (r : LeafRange) (p : PublicParameter) (key : List UInt8)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable) (a : PublicKey → RangeClient) :=
  structuralExperiment r p starts missing (fun ref pk => do
      let f ← serveRange r p pk.fields.root key starts ref.nodes (a pk)
      let ok ← (liftM (verifyWithHash (m := OracleComp HashSpec) pk.fields f.message f.signature.fields) : OracleComp (unifSpec + HashSpec) Bool)
      pure (f,ok))

/-- One query budget covers every structural target through the end of verification:
69 WOTS steps, one leaf and 32 parents. The message digest has a separate domain. -/
theorem pr_verified_structural_le (r : LeafRange) (p : PublicParameter)
    (key : List UInt8) (size : key.length = prfKeyByteCount)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable)
    (a : PublicKey → RangeClient) (q : Nat) (direct : ∀ pk, QueryCostAtMost (a pk) rangeDirectCost q) :
    Pr{let z ← observedSubmission r p key starts missing a}[
      SiteMatch p (z.1.eligibleInput r p) z.1.digest z.2.2] ≤ ((q+102 : Nat) : ℝ≥0∞)/2^144 := by
  apply pr_signed_structural_le r p key size starts missing a q 102 _ (fun pk => (direct pk).mono_weight (rangeStructuralCost_le p))
  intro ref pk f
  apply QueryCostAtMost.bind (a := 102) (b := 0)
  · exact isWeightBound_simulateQ _ _ _ (fun x => isWeightBound_query (spec := unifSpec + HashSpec) _ (.inr x))
      (verifier_site_cost p (ref.eligibleInput r p) pk.fields f)
  · intro _; trivial

end LeanXmss.Pruned
end
