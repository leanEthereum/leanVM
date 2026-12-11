module

public import XmssSecurity.Proof.ChainSampling
public import Common.RomComm
import XmssSecurity.Proof.PackedDigest
import Common.XmssCost
import Common.Codec
import all XmssSecurity.Proof.VerifierWitness

/-!
# Collision targets for packed chain, leaf and Merkle queries

The address and payload length identify at most one site. With a clean initial cache,
each noncanonical structural input costs at most one chance of matching its site's
honest output, across an adaptive sequence of forward queries and private coin flips.
-/

public section
namespace LeanXmss.VerifierWitness

open HashSig HashSig.OverPermutation OracleComp OracleSpec Common
open scoped ENNReal

inductive StructuralSite where
  | chain (key : LeafIndex) (index : ChainIndex) (step : ChainStep)
  | leaf (key : LeafIndex)
  | node (level : Fin logLifetime) (parent : LeafIndex)

/-- The hash address assigned to a structural site. -/
@[expose] def domain : StructuralSite → HashDomain
  | .chain k i s => .chain k i s
  | .leaf k => .leaf k
  | .node l j => .node (l.val + 1) j.val

/-- The byte length of a structural site’s hash payload. -/
@[expose] def payloadSize : StructuralSite → Nat
  | .chain .. => 18
  | .leaf .. => 18 * chainCount
  | .node .. => 36

/-- A structural input has the site's packed address and the byte width of its payload. -/
@[expose] def AtSite (p : PublicParameter) (s : StructuralSite) (x : HashInput) : Prop :=
  ∃ payload, payload.length = payloadSize s ∧ x = hasherInput p (hashDomainAddress (domain s)) payload

private theorem fin_of_word {n : Nat} (h : n ≤ 2^32) (a b : Fin n)
    (same : BitVec.ofNat 32 a.val = BitVec.ofNat 32 b.val) : a = b := by
  apply Fin.ext
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt h),
    Nat.mod_eq_of_lt (lt_of_lt_of_le b.isLt h)] using congrArg BitVec.toNat same

theorem structuralSite_unique {p : PublicParameter} {x : HashInput} {a b : StructuralSite}
    (ha : AtSite p a x) (hb : AtSite p b x) : a = b := by
  obtain ⟨u,ulen,rfl⟩ := ha
  obtain ⟨v,vlen,eq⟩ := hb
  simp only [hasherInput, List.append_assoc, List.append_cancel_left_eq] at eq
  have h := domainWords_eq_of_address_eq (List.append_inj eq (by simp [XmssCost.hashDomainAddress_length])).1
  clear ulen vlen eq
  have tag := congrArg XmssSecurity.TweakFields.type h
  cases a <;> cases b <;> try solve | simp [domain, domainWords, XmssSecurity.tweakFields] at tag
  case chain.chain k i s k' i' s' =>
    have := fin_of_word (by decide) k k' (congrArg XmssSecurity.TweakFields.keyPair h)
    have := fin_of_word (by decide) i i' (congrArg XmssSecurity.TweakFields.word2 h)
    have := fin_of_word (by decide) s s' (congrArg XmssSecurity.TweakFields.word3 h)
    congr 1
  case leaf.leaf k k' =>
    exact congrArg _ (fin_of_word (by decide) k k' (congrArg XmssSecurity.TweakFields.keyPair h))
  case node.node l j l' j' =>
    have parent := fin_of_word (by decide) j j' (congrArg XmssSecurity.TweakFields.word3 h)
    have small (z : Fin logLifetime) : z.val + 1 < 2^32 := by
      have := z.isLt; change z.val < 32 at this; omega
    have level := congrArg BitVec.toNat (congrArg XmssSecurity.TweakFields.word2 h)
    change (BitVec.ofNat 32 (l.val+1)).toNat = (BitVec.ofNat 32 (l'.val+1)).toNat at level
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (small _), Nat.add_right_cancel_iff] at level
    exact congrArg₂ _ (Fin.ext level) parent

theorem chain_atSite (p : PublicParameter) (k : LeafIndex) (i : ChainIndex) (s : ChainStep)
    (v : Digest) : AtSite p (.chain k i s) (chainInput p k i s v) :=
  ⟨_, length_littleEndianBytes_digest _, rfl⟩

theorem leaf_atSite (p : PublicParameter) (k : LeafIndex) (ends : ChainIndex → Digest) :
    AtSite p (.leaf k) (leafInput p k ends) := ⟨_,digestsPayload_length ends,rfl⟩

theorem node_atSite (p : PublicParameter) (l : Fin logLifetime) (j : LeafIndex) (u v : Digest) :
    AtSite p (.node l j)
      (hasherInput p (hashDomainAddress (.node (l.val+1) j.val)) (nodePayload u v)) := by
  exact ⟨_,by simp [nodePayload, littleEndianBytes, payloadSize],rfl⟩

private theorem length_atSite {p : PublicParameter} {s : StructuralSite} {x : HashInput}
    (atSite : AtSite p s x) : x.length = 40 + payloadSize s := by
  obtain ⟨payload, size, rfl⟩ := atSite
  rw [XmssCost.hashDomainInput_length, size]

/-- No structural query can also be a packed message digest, including one with a
different public parameter or root. -/
theorem atSite_ne_digest {p : PublicParameter} {s : StructuralSite} {x : HashInput}
    (h : AtSite p s x) (r p' root : Digest) (m : Message) (k : LeafIndex) :
    x ≠ digestInput r p' root m k := by
  intro same
  have width := (length_atSite h).symm.trans
    ((congrArg List.length same).trans (XmssCost.Verification.digestInput_length ..))
  cases s <;> simp [payloadSize, chainCount] at width

open KeyGenerationAndSigning in
/-- A correctly sized randomizer PRF input has a different length from every structural input. -/
theorem atSite_ne_randomizerInput {p : PublicParameter} {s : StructuralSite} {x : HashInput}
    (loc : AtSite p s x) (key : List UInt8) (size : key.length = 32)
    (m : Message) (k : LeafIndex) : x ≠ randomizerInput key p m k := by
  have len : (randomizerInput key p m k).length = 118 := by
    simp [randomizerInput, framedMessage, context, littleEndianBytes, bigEndian,
      size]
  intro same
  have width := (length_atSite loc).symm.trans ((congrArg List.length same).trans len)
  cases s <;> simp [payloadSize, chainCount] at width

theorem fresh_structural_rate (p : PublicParameter) (x : HashInput) (target : StructuralSite → Digest) :
    Pr{let w ← $ᵗ HashOutput}[∃ site, AtSite p site x ∧ w.extractLsb' 0 144 = target site] ≤ 1/2^144 := by
  classical
  by_cases present : ∃ site, AtSite p site x
  · obtain ⟨a,ha⟩ := present
    refine (prEvent_mono _ _ (fun w : HashOutput ↦ w.extractLsb' 0 144 = target a) ?_).trans_eq
      (XmssSecurity.Bridge.PackedSelection.truncated_rate _)
    rintro w ⟨b,hb,eq⟩
    exact structuralSite_unique hb ha ▸ eq
  · simp only [show ∀ w : HashOutput, (∃ site, AtSite p site x ∧ w.extractLsb' 0 144 = target site) ↔ False from
      fun _ ↦ ⟨fun ⟨s,hs,_⟩ ↦ present ⟨s,hs⟩, False.elim⟩,prEvent_false,zero_le]

/-- A cached answer at an eligible input matches the reference digest for its site. -/
@[expose] def SiteMatch (p : PublicParameter) (allow : StructuralSite → HashInput → Prop)
    (target : StructuralSite → Digest) (c : HashSpec.QueryCache) : Prop :=
  ∃ x site w, AtSite p site x ∧ allow site x ∧ c x = some w ∧ w.extractLsb' 0 144 = target site

/-- Only inputs at eligible sites incur a query charge. -/
@[expose] noncomputable def siteFee (p : PublicParameter) (allow : StructuralSite → HashInput → Prop) :
    (unifSpec + HashSpec).Domain → Nat
  | .inl _ => 0
  | .inr x => by classical exact if ∃ site, AtSite p site x ∧ allow site x then 1 else 0

/-- A direct hash input incurs at most one structural charge. -/
theorem siteFee_le_one (p : PublicParameter) (allow : StructuralSite → HashInput → Prop)
    (x : HashInput) : siteFee p allow (.inr x) ≤ 1 := by
  classical
  change (if _ then 1 else 0) ≤ 1
  split <;> decide

/-- A hash input outside all eligible sites incurs no structural charge. -/
theorem siteFee_eq_zero {p : PublicParameter} {allow : StructuralSite → HashInput → Prop}
    {x : HashInput} (h : ¬ ∃ site, AtSite p site x ∧ allow site x) :
    siteFee p allow (.inr x) = 0 := by
  classical
  exact ite_eq_right h

/-- A message digest has no structural address. -/
theorem siteFee_digest (p : PublicParameter) (allow : StructuralSite → HashInput → Prop)
    (p' : PublicParameter) (k : LeafIndex) (m : Message) (root rho : Digest) :
    siteFee p allow (.inr (digestInput rho p' root m k)) = 0 := by
  apply siteFee_eq_zero
  rintro ⟨s,loc,_⟩
  exact atSite_ne_digest loc _ _ _ _ _ rfl

/-- A distinct input at a structural site with a cached reply matching the
designated digest for that site. -/
abbrev CacheHit (p : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (c : HashSpec.QueryCache) : Prop :=
  SiteMatch p (fun site x => x ≠ honest site) target c

/-- Charge only a query to a structural site on a non-honest input. -/
noncomputable abbrev collisionFee (p : PublicParameter) (honest : StructuralSite → HashInput) :
    (unifSpec + HashSpec).Domain → Nat :=
  siteFee p (fun site x => x ≠ honest site)

theorem collisionFee_honest (p : PublicParameter) (honest : StructuralSite → HashInput)
    (a : StructuralSite) (addr : AtSite p a (honest a)) : collisionFee p honest (.inr (honest a)) = 0 := by
  apply siteFee_eq_zero
  rintro ⟨b,atB,ne⟩
  exact ne (congrArg honest (structuralSite_unique addr atB))

private theorem site_update {p : PublicParameter} {allow : StructuralSite → HashInput → Prop}
    {target : StructuralSite → Digest} {c : HashSpec.QueryCache} (clean : ¬ SiteMatch p allow target c)
    {x : HashInput} {w : HashOutput} (hit : SiteMatch p allow target (c.cacheQuery x w)) :
    ∃ site, AtSite p site x ∧ allow site x ∧ w.extractLsb' 0 144 = target site := by
  obtain ⟨y,s,v,addr,ne,has,matchVal⟩ := hit
  by_cases same : y = x
  · subst y
    have eq : w = v := by simpa using has
    exact ⟨s,addr,ne,eq ▸ matchVal⟩
  · exact (clean ⟨y,s,v,addr,ne,by simpa [same] using has,matchVal⟩).elim

section

variable {ι : Type} (p : ι → PublicParameter)
    (allow : ι → StructuralSite → HashInput → Prop) (target : ι → StructuralSite → Digest)

/-- A physical query incurs one unit if it is eligible for any key and site. -/
noncomputable def familySiteFee : (unifSpec + HashSpec).Domain → Nat
  | .inl _ => 0
  | .inr x => by classical exact if ∃ i s, AtSite (p i) s x ∧ allow i s x then 1 else 0

private theorem family_match_step (separate : ∀ {i j s t x}, AtSite (p i) s x → AtSite (p j) t x → i = j) (c : HashSpec.QueryCache)
    (clean : ¬∃ i, SiteMatch (p i) (allow i) (target i) c) (t : (unifSpec + HashSpec).Domain) :
    Pr{let z ← (HashSpec.romImpl t).run c}[∃ i, SiteMatch (p i) (allow i) (target i) z.2] ≤
      (familySiteFee p allow t : ℝ≥0∞)/2^144 := by
  classical
  cases t with
  | inl n =>
    change Pr{let z ← (fun w => (w,c)) <$> (liftM (unifSpec.query n) : ProbComp _)}[_] ≤ _
    simp [clean]
  | inr x =>
    rw [romImpl_inr_run]
    cases hc : c x with
    | some w => rw [roStep_of_some hc]; simp [clean]
    | none =>
      rw [roStep_of_none hc,bind_pure_comp,prEvent_map]
      by_cases live : ∃ i s, AtSite (p i) s x ∧ allow i s x
      · obtain ⟨i,s,loc,eligible⟩ := live
        simp only [familySiteFee,ite_eq_left (show ∃ j t, AtSite (p j) t x ∧ allow j t x from ⟨i,s,loc,eligible⟩),Nat.cast_one]
        refine (prEvent_mono _ _ _ ?_).trans (fresh_structural_rate (p i) x (target i))
        rintro w ⟨j,found⟩
        obtain ⟨t,addr,_,eq⟩ := site_update (fun h => clean ⟨j,h⟩) found
        cases separate addr loc
        exact ⟨t,addr,eq⟩
      · have miss (w : HashOutput) : ¬ ∃ i, SiteMatch (p i) (allow i) (target i) (c.cacheQuery x w) := by
          rintro ⟨j,found⟩
          obtain ⟨t,addr,ok,_⟩ := site_update (fun h => clean ⟨j,h⟩) found
          exact live ⟨j,t,addr,ok⟩
        simp [miss]

/-- Fixed, pairwise distinct public parameters permit a single adaptive query budget
across all structural sites of all keys. The cache and reference targets may be fixed
by a preceding setup, provided the initial cache contains no eligible match. -/
theorem pr_site_match_family_le {α : Type} (separate : ∀ {i j s t x}, AtSite (p i) s x → AtSite (p j) t x → i = j)
    (caller : OracleComp (unifSpec + HashSpec) α) (c : HashSpec.QueryCache) (n : Nat)
    (clean : ¬∃ i, SiteMatch (p i) (allow i) (target i) c)
    (budget : QueryCostAtMost caller (familySiteFee p allow) n) :
    Pr{let z ← (simulateQ HashSpec.romImpl caller).run c}[∃ i, SiteMatch (p i) (allow i) (target i) z.2] ≤
      (n : ℝ≥0∞)/2^144 := by
  induction caller using OracleComp.inductionOn generalizing n c with
  | pure v => simp [clean]
  | query_bind t k ih =>
    obtain ⟨enough,tail⟩ := (isWeightBound_query_bind_iff ..).mp budget
    rw [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    refine (prEvent_bind_le_prEvent_add _ _ (fun z => ∃ i, SiteMatch (p i) (allow i) (target i) z.2) _
      (ε := ((n-familySiteFee p allow t : Nat) : ℝ≥0∞)/2^144)
      (fun z hz => ih z.1 z.2 _ hz (tail z.1))).trans ?_
    refine (add_le_add (family_match_step p allow target separate c clean t) le_rfl).trans_eq ?_
    rw [← ENNReal.add_div,← Nat.cast_add,Nat.add_sub_of_le enough]

end

/-- With fixed reference data and a clean initial cache, an adaptive caller
paying at most `n` site fees over its whole run creates a match with
probability at most `n/2^144`. Repeated queries share the same cache. -/
theorem pr_site_match_le {α : Type} (p : PublicParameter) (allow : StructuralSite → HashInput → Prop)
    (target : StructuralSite → Digest) (caller : OracleComp (unifSpec + HashSpec) α) (c : HashSpec.QueryCache)
    (n : Nat) (clean : ¬ SiteMatch p allow target c) (budget : QueryCostAtMost caller (siteFee p allow) n) :
    Pr{let z ← (simulateQ HashSpec.romImpl caller).run c}[SiteMatch p allow target z.2] ≤
      (n : ℝ≥0∞)/2^144 := by
  classical
  have fees : familySiteFee (fun _ : Unit => p) (fun _ => allow) = siteFee p allow := by
    funext t
    cases t <;> simp [familySiteFee, siteFee]
  simpa only [exists_const] using
    (pr_site_match_family_le (fun _ : Unit => p) (fun _ => allow) (fun _ => target)
      (fun _ _ => Subsingleton.elim ..) caller c n (by simpa using clean) (fees.symm ▸ budget))

/-- A new cached collision in a previously clean cache occurs at the inserted input. -/
theorem cache_update {p : PublicParameter} {honest : StructuralSite → HashInput}
    {target : StructuralSite → Digest} {c : HashSpec.QueryCache} (clean : ¬ CacheHit p honest target c)
    {x : HashInput} {w : HashOutput} (hit : CacheHit p honest target (c.cacheQuery x w)) :
    ∃ site, AtSite p site x ∧ x ≠ honest site ∧ w.extractLsb' 0 144 = target site :=
  site_update clean hit

/-- With fixed reference data and a clean initial cache, an adaptive caller
paying at most `n` structural fees over its whole run creates a collision with
probability at most `n/2^144`. Repeated queries share the same cache. -/
theorem pr_structural_cache_hit_le {α : Type} (p : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (caller : OracleComp (unifSpec + HashSpec) α) (c : HashSpec.QueryCache)
    (n : Nat) (clean : ¬ CacheHit p honest target c) (budget : QueryCostAtMost caller (collisionFee p honest) n) :
    Pr{let z ← (simulateQ HashSpec.romImpl caller).run c}[CacheHit p honest target z.2] ≤
      (n : ℝ≥0∞)/2^144 :=
  pr_site_match_le p _ target caller c n clean budget

end LeanXmss.VerifierWitness
end
