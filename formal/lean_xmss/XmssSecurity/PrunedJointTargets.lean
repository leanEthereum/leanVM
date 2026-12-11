module

public import XmssSecurity.PrunedOracle
public import XmssSecurity.PrunedKeySchedule
import XmssSecurity.Proof.PackedStructural

/-! # Structural collisions across packed ranges in a shared hash cache

The search uses fresh SHAKE labels and a separate Keccak-256 random oracle. Its targets
may depend on every derived key.
-/

public section
namespace LeanXmss.Pruned
open HashSig VerifierWitness OracleComp OracleSpec Common
open scoped ENNReal

variable {ι : Type} (p : ι → PublicParameter)
    (allow : ι → StructuralSite → HashInput → Prop) (target : ι → StructuralSite → Digest)

private theorem parameter_eq_of_site {x : HashInput} {s t : StructuralSite} {a b : PublicParameter}
    (hs : AtSite a s x) (ht : AtSite b t x) : a = b := by
  obtain ⟨u,_,rfl⟩ := hs
  obtain ⟨v,_,eq⟩ := ht
  by_contra ne
  exact thInput_ne_of_parameter_ne ne _ _ u v eq

/-- Fixed, pairwise distinct public parameters permit a single adaptive query budget
across all structural sites of all keys. The cache and reference targets may be fixed
by a preceding setup, provided the initial cache contains no eligible match. -/
theorem pr_family_site_match_le {α : Type} (distinct : Function.Injective p)
    (caller : OracleComp (unifSpec + HashSpec) α) (c : HashSpec.QueryCache) (n : Nat)
    (clean : ¬∃ i, SiteMatch (p i) (allow i) (target i) c)
    (budget : QueryCostAtMost caller (familySiteFee p allow) n) :
    Pr{let z ← (simulateQ HashSpec.romImpl caller).run c}[∃ i, SiteMatch (p i) (allow i)
        (target i) z.2] ≤
      (n : ℝ≥0∞)/2^144 :=
  pr_site_match_family_le p allow target
    (fun hs ht => distinct (parameter_eq_of_site hs ht)) caller c n clean budget

section
open Common.TwoHash

/-- In the two-hash model, for distinct ranges on fresh SHAKE256 inputs, a parameter collision
or an eligible Keccak-256 match has probability at most
`(choose(m, 2) + n)/2^144`, for `m` ranges and `n` eligible queries. The adversary and
targets may depend on all derived keys. The search starts with an empty Keccak-256 cache
and runs neither tree generation nor signing. -/
theorem pr_derived_family_site_match_le {α : Type} (sk : SecretKey) (rs : List LeafRange)
    (d : ShakeCache) (distinct : rs.Nodup)
    (fresh : ∀ r ∈ rs, d (rangeKeyInput sk r.first r.last) = none)
    (policy : (ks : List (PublicParameter × List UInt8)) →
      Fin (ks.map Prod.fst).length → StructuralSite → HashInput → Prop)
    (targets : (ks : List (PublicParameter × List UInt8)) →
      Fin (ks.map Prod.fst).length → StructuralSite → Digest)
    (caller : List (PublicParameter × List UInt8) → OracleComp (unifSpec + HashSpec) α) (n : Nat)
    (budget : ∀ ks, QueryCostAtMost (caller ks)
        (familySiteFee (ks.map Prod.fst).get (policy ks)) n) :
    Pr{let z ← (do
      let ks ← (simulateQ (RoSpec HashOutput ShakeOutput).romImpl
        (simulateQ (hashW cut)
            (rs.mapM (fun r => rangeKeys r sk)))).run' (QueryCache.addEquiv _ _ (∅,d))
      let (_,c) ← (simulateQ HashSpec.romImpl (caller ks)).run ∅
      return (ks,c) : ProbComp _)}[
        ¬(z.1.map Prod.fst).Nodup ∨ ∃ i, SiteMatch ((z.1.map Prod.fst).get i)
          (policy z.1 i) (targets z.1 i) z.2] ≤ ((rs.length.choose 2 + n : Nat) : ℝ≥0∞)/2^144 := by
  classical
  refine (prEvent_bind_le_prEvent_add _ _ (fun ks => ¬(ks.map Prod.fst).Nodup) _
    (ε := (n : ℝ≥0∞)/2^144) ?_).trans ?_
  · intro ks good
    have unique := Decidable.of_not_not good
    simp only [bind_pure_comp,prEvent_map,unique,not_true_eq_false,false_or]
    apply pr_family_site_match_le _ _ _ unique.injective_get
    · rintro ⟨i,x,s,w,_,_,cached,_⟩
      simp at cached
    · exact budget ks
  · rw [Nat.cast_add,ENNReal.add_div]
    exact add_le_add (pr_range_parameter_collision_le sk rs ∅ d distinct fresh) le_rfl

end

end LeanXmss.Pruned
end
