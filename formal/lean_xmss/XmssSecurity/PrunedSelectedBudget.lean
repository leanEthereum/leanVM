module

public import XmssSecurity.PrunedAccepted
import XmssSecurity.PrunedOracle
import XmssSecurity.PrunedSigningCache
import XmssSecurity.PrunedSetup
import XmssSecurity.Proof.PackedSelectedVerifier
import XmssSecurity.Proof.PackedSelectedCache
import XmssSecurity.Proof.VerifierWitness

/-! # The selected verifier chain for a range key

For fixed parameter, PRF key, chain starts and surrogates, acceptance outside the range or with
an altered opening or sibling has probability at most `(q+36)/2^144` in the Keccak-256 random
oracle. Here `q` may count only direct structural queries.
-/

public section
namespace LeanXmss.Pruned
open HashSig HashSig.OverPermutation Verification VerifierWitness OracleComp OracleSpec Common
open XmssSecurity.Bridge.PackedAccounting (keptFee_of_kept kept_site selected_hash_cost)
open scoped ENNReal

private abbrev Checkpoint := RangeReference ×
    (PublicKey × Forgery × HashOutput) × HashSpec.QueryCache

private def submittedDigest (pk : PublicKey) (f : Forgery) :=
  messageInput pk.fields.parameter pk.fields.root f.signature.fields.leafIndex f.message
      f.signature.fields.randomizer

private def beforeChains (r : LeafRange) (p : PublicParameter) (key : List UInt8)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable) (a : PublicKey → RangeClient) :
    ProbComp Checkpoint := structuralExperiment r p starts missing fun ref pk => do
  let f ← serveRange r p pk.fields.root key starts ref.nodes (a pk)
  let word ← (unifSpec + HashSpec).query (.inr (submittedDigest pk f))
  return (pk,f,word)

private def finishChains (z : Checkpoint) : ProbComp
    (RangeReference × (Forgery × Bool) × HashSpec.QueryCache) :=
  let (ref,(pk,f,word),c) := z
  (fun (ok,last) => (ref,(f,ok),last)) <$> (simulateQ HashSpec.romImpl (liftM
    (afterDigest pk.fields f.signature.fields word) : OracleComp (unifSpec + HashSpec) Bool)).run c

private theorem split_verification (r : LeafRange) (p : PublicParameter) (key : List UInt8)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable) (a : PublicKey → RangeClient) :
    observedSubmission r p key starts missing a =
      (beforeChains r p key starts missing a >>= finishChains) := by
  have read (x : HashInput) (c : HashSpec.QueryCache) :
      (simulateQ HashSpec.romImpl
          (liftM (liftM (HashSpec.query x) : OracleComp HashSpec HashOutput) :
        OracleComp (unifSpec + HashSpec) HashOutput)).run c = (HashSpec.romImpl (.inr x)).run c :=
    (run_hq x c).trans (romImpl_inr_run x c).symm
  unfold observedSubmission beforeChains structuralExperiment finishChains
  simp only [verify_eq_afterDigest,liftM_bind,simulateQ_bind,StateT.run_bind,bind_pure_comp,
    bind_map_left,map_bind,simulateQ_map,StateT.run_map,Functor.map_map,
    bind_assoc,simulateQ_spec_query,submittedDigest,read]
  rfl

private theorem checkpoint_valid (r : LeafRange) (p : PublicParameter) (key : List UInt8)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable) (a : PublicKey → RangeClient)
    (ref : RangeReference) (pk : PublicKey) (f : Forgery) (w : HashOutput)
        (last : HashSpec.QueryCache)
    (seen : (ref,(pk,f,w),last) ∈ support (beforeChains r p key starts missing a)) :
    pk.fields = ⟨ref.nodes logLifetime 0,p⟩ ∧ last (submittedDigest pk f) = some w := by
  rw [beforeChains, mem_support_structuralExperiment] at seen
  obtain ⟨⟨root,c⟩,setup,⟨⟨pk',submitted,word⟩,out⟩,run,eq⟩ := seen
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ := eq
  simp only [bind_pure_comp] at run
  rw [simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at run
  obtain ⟨⟨sent,mid⟩,_,rest⟩ := run
  simp only [simulateQ_map,StateT.run_map,support_map,Set.mem_image,simulateQ_spec_query] at rest
  obtain ⟨⟨value,last'⟩,read,eq⟩ := rest
  change ((PublicKeyFields.toPublicKey ⟨root,p⟩,sent,value),last') =
      ((pk',submitted,word),out) at eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := eq
  refine ⟨?_,?_⟩
  · rw [PublicKeyFields.toPublicKey_fields]
    have rootEq := (replay_reads (fun x => (c x).getD 0) _ _ setup (fun x v hv => by
      change c x = some v at hv; simp [hv])).1
    simpa only [setupReference] using congrArg (fun v => (⟨v,p⟩ : PublicKeyFields)) rootEq.symm
  · rw [romImpl_inr_run] at read
    exact (le_of_mem_support_roStep _ _ read).2

private theorem clean_before (r : LeafRange) (p : PublicParameter) (key : List UInt8)
    (size : key.length = prfKeyByteCount) (starts : LeafIndex → ChainIndex → Digest)
    (missing : NodeTable) (a : PublicKey → RangeClient) (q : Nat)
    (direct : ∀ pk, QueryCostAtMost (a pk) (rangeStructuralCost p) q) :
    Pr{let z ← beforeChains r p key starts missing a}[SiteMatch p
        (z.1.eligibleInput r p) z.1.digest z.2.2] ≤
      (q : ℝ≥0∞)/2^144 := by
  apply pr_signed_structural_le r p key size starts missing a q 0 _ direct
  intro ref pk f
  apply ((isWeightBound_query (spec := unifSpec + HashSpec) _ _).bind (b := 0)
    fun _ => isWeightBound_pure _ _ 0).mono
  classical
  change (if _ then 1 else 0) ≤ 0
  apply (ite_eq_right _).le
  rintro ⟨s,addr,_⟩
  exact atSite_ne_digest addr _ _ _ _ _ rfl

private theorem selected_tail (r : LeafRange) (p : PublicParameter) (ref : RangeReference)
    (pk : PublicKey) (f : Forgery) (word : HashOutput) (c : HashSpec.QueryCache)
    (fields : pk.fields = ⟨ref.nodes logLifetime 0,p⟩)
        (stored : c (submittedDigest pk f) = some word)
    (clean : ¬ SiteMatch p (ref.eligibleInput r p) ref.digest c) :
    Pr{let z ← finishChains (ref,(pk,f,word),c)}[
      let g := z.2.1.1
      let w := (z.2.2 (messageInput p (z.1.nodes logLifetime 0) g.signature.fields.leafIndex
        g.message g.signature.fields.randomizer)).getD 0
      SiteMatch p (selectedInput z.1 r p g.signature.fields w) z.1.digest z.2.2] ≤ 36/2^144 := by
  unfold finishChains
  rw [prEvent_map]
  let allow := selectedInput ref r p f.signature.fields word
  refine (prEvent_mono_of_support _ _ (fun z => SiteMatch p allow ref.digest z.2) ?_).trans ?_
  · intro z hz hit
    have entry : z.2 (submittedDigest pk f) = some word := le_of_mem_support_run _ _ hz stored
    unfold submittedDigest at entry
    rw [fields] at entry
    change SiteMatch p (selectedInput ref r p f.signature.fields
      ((z.2 (messageInput p (ref.nodes logLifetime 0) f.signature.fields.leafIndex f.message
          f.signature.fields.randomizer)).getD 0)) ref.digest z.2 at hit
    rw [entry] at hit
    exact hit
  · apply pr_site_match_le p allow ref.digest _ c 36
    · rintro ⟨x,s,w,addr,ok,read,eq⟩
      exact clean ⟨x,s,w,addr,ok.1,read,eq⟩
    · suffices h : QueryCostAtMost (afterDigest pk.fields f.signature.fields word)
          (fun x => siteFee p allow (.inr x)) 36 from
        isWeightBound_simulateQ _ _ _
            (fun x => isWeightBound_query (spec := unifSpec + HashSpec) _ (.inr x)) h
      have cap := selected_hash_cost pk.fields f.signature.fields word
          (ref.selectedChain f.signature.fields (truncateHash word))
      apply cap.mono_weight
      intro x
      classical
      rw [fields]
      change (if ∃ s, AtSite p s x ∧ allow s x then 1 else 0) ≤ _
      split
      · next hit =>
          obtain ⟨s,addr,ok⟩ := hit
          exact (keptFee_of_kept ((kept_site addr).2 ok.2)).symm.le
      · exact Nat.zero_le _

/-- In the Keccak-256 random oracle, acceptance outside the range or with an altered path
or WOTS opening has probability at most `(q+36)/2^144`. The adversary may depend on the
fixed parameter, PRF key, chain starts and surrogates, request signatures adaptively, and
make up to `q` direct structural queries. -/
theorem pr_noncanonical_accept_le_of_structural_cost (r : LeafRange) (p : PublicParameter)
    (key : List UInt8) (size : key.length = prfKeyByteCount)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable)
    (a : PublicKey → RangeClient) (q : Nat) (direct : ∀ pk, QueryCostAtMost (a pk)
        (rangeStructuralCost p) q) :
    Pr{let z ← observedSubmission r p key starts missing a}[
      z.2.1.2 = true ∧ ¬canonicalSubmission r p z.1 (fun x => (z.2.2 x).getD 0) z.2.1.1] ≤
        ((q+36 : Nat) : ℝ≥0∞)/2^144 := by
  refine (prEvent_mono_of_support _ _ _ (noncanonical_selected r p key starts missing a)).trans ?_
  rw [split_verification]
  refine (prEvent_bind_le_prEvent_add_of_support _ _
    (fun z => SiteMatch p (z.1.eligibleInput r p) z.1.digest z.2.2) _ (ε := 36/2^144) ?_).trans ?_
  · rintro ⟨ref,⟨pk,f,word⟩,c⟩ seen clean
    obtain ⟨fields,stored⟩ := checkpoint_valid r p key starts missing a ref pk f word c seen
    exact selected_tail r p ref pk f word c fields stored clean
  · rw [Nat.cast_add,ENNReal.add_div]
    exact add_le_add (clean_before r p key size starts missing a q direct) le_rfl

/-- For at most `q` direct Keccak-256 random-oracle queries, the probability of acceptance
outside the range or with an altered path or WOTS opening is at most `(q+36)/2^144`. The
adversary may depend on the fixed parameter, PRF key, chain starts and surrogates, and may
make arbitrarily many signing requests. -/
theorem pr_noncanonical_accept_le (r : LeafRange) (p : PublicParameter)
    (key : List UInt8) (size : key.length = prfKeyByteCount)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable)
    (a : PublicKey → RangeClient) (q : Nat)
        (direct : ∀ pk, QueryCostAtMost (a pk) rangeDirectCost q) :
    Pr{let z ← observedSubmission r p key starts missing a}[
      z.2.1.2 = true ∧ ¬canonicalSubmission r p z.1 (fun x => (z.2.2 x).getD 0) z.2.1.1] ≤
        ((q+36 : Nat) : ℝ≥0∞)/2^144 :=
  pr_noncanonical_accept_le_of_structural_cost r p key size starts missing a q
    (fun pk => (direct pk).mono_weight (rangeStructuralCost_le p))

end LeanXmss.Pruned
end
