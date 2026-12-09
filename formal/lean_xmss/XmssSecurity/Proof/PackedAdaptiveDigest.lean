module

public import XmssSecurity.Proof.PackedDigest
public import Common.Signature
import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.ForeignKey
import VCVio.OracleComp.SimSemantics.StateT.Compensated

/-!
# Cached matching digests after adaptive hash queries

A finite family of message and starting-randomizer pairs specifies searches at a leaf.
The partnered selection mass for those searches has a reserve given by the number of
accepted cache entries and the mass of selecting a cached trial. The same reserve inequality
holds after an adaptive sequence of hash queries and private coins.
-/

public section
namespace XmssSecurity.Bridge.PackedSelection
open LeanXmss (randomizerAttemptLimit)
open OracleComp OracleSpec AcceptedScan randomOracle.Partners
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Physical hash addresses under a given header with an accepted raw answer in the current table. -/
@[expose] noncomputable def acceptedAddresses (h : Option Slice) (c : QueryCache HashSpec) : Set HashInput :=
  {a | header a = h ∧ ∃ w, c a = some w ∧ w ∈ accepted}

private theorem addresses_update (h : Option Slice) (c : QueryCache HashSpec) (a : HashInput) (w : HashOutput) (cold : c a = none) :
    acceptedAddresses h (c.cacheQuery a w) =
      if header a = h ∧ w ∈ accepted then insert a (acceptedAddresses h c) else acceptedAddresses h c := by
  ext b
  by_cases hit : b = a
  · subst b
    by_cases same : header a = h <;> by_cases valid : w ∈ accepted <;> simp [acceptedAddresses, cold, same, valid]
  · by_cases valid : header a = h ∧ w ∈ accepted <;> simp [acceptedAddresses, hit, valid]

private theorem count_update (h : Option Slice) (c : QueryCache HashSpec) (finite : (acceptedAddresses h c).Finite)
    (a : HashInput) (w : HashOutput) (cold : c a = none) :
    ((acceptedAddresses h (c.cacheQuery a w)).ncard : ℝ≥0∞) =
      if header a = h ∧ w ∈ accepted then ((acceptedAddresses h c).ncard : ℝ≥0∞) + 1 else (acceptedAddresses h c).ncard := by
  rw [addresses_update h _ _ _ cold]
  have outside : a ∉ acceptedAddresses h c := by simp [acceptedAddresses, cold]
  by_cases valid : header a = h ∧ w ∈ accepted
  · rw [ite_eq_left valid, ite_eq_left valid, Set.ncard_insert_of_notMem outside finite, Nat.cast_add, Nat.cast_one]
  · rw [ite_eq_right valid, ite_eq_right valid]

private abbrev oracle := unifFwdImpl HashSpec + (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))

private theorem finite_run (h : Option Slice) : oracle.PreservesInv (fun c ↦ (acceptedAddresses h c).Finite) := by
  intro t c finite z hz
  rcases t with n | a
  · change z ∈ support ((fun u ↦ (u,c)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    rcases hz with ⟨u, _, rfl⟩
    exact finite
  · change z ∈ support ((randomOracle a).run c) at hz
    cases hit : c a with
    | none =>
      rw [QueryImpl.withCaching_run_none _ hit] at hz
      rw [support_map] at hz
      rcases hz with ⟨w, _, rfl⟩
      rw [addresses_update h _ _ _ hit]
      split <;> simp_all
    | some w =>
      rw [QueryImpl.withCaching_run_some _ hit, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact finite

/-- An adaptive hash caller preserves finiteness of the accepted cache entries under a header. -/
theorem finite_after {α : Type} (h : Option Slice) (caller : OracleComp Common.SufCma.World α)
    (c : QueryCache HashSpec) (finite : (acceptedAddresses h c).Finite)
    (z : α × QueryCache HashSpec)
    (hz : z ∈ support ((simulateQ (unifFwdImpl HashSpec +
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))) caller).run c)) :
    (acceptedAddresses h z.2).Finite :=
  simulateQ_run_preservesInv oracle _ (finite_run h) caller c finite z hz

/-- Sum of cached selection probabilities over a fixed family of possible signing searches. -/
noncomputable def cachedWeight (p root : PublicParameter) (k : LeafIndex) (family : Finset (Message × Randomness))
    (c : QueryCache HashSpec) : ℝ≥0∞ :=
  ∑ i ∈ family, cachedMass accepted (Concrete.encodingHashInput p root k i.1) (schedule i.2 randomizerAttemptLimit 0) c

/-- Sum of selection probabilities with a second matching cached digest under the same header. -/
@[expose] noncomputable def matchedWeight (p root : PublicParameter) (k : LeafIndex) (family : Finset (Message × Randomness))
    (c : QueryCache HashSpec) : ℝ≥0∞ :=
  ∑ i ∈ family, partneredMass header label accepted (Concrete.encodingHashInput p root k i.1) (schedule i.2 randomizerAttemptLimit 0) c

/-- Summing over every starting randomizer permits the signing message to vary within
the specified set. A cached valid trial costs one rejection rate in addition to the
acceptance rate charged to each occupied trial. -/
theorem cachedWeight_le (p root : PublicParameter) (k : LeafIndex) (messages : Finset Message)
    (c : QueryCache HashSpec) :
    let rate := Pr{let y ← $ᵗ HashOutput}[y ∈ accepted]
    rate * cachedWeight p root k (messages ×ˢ Finset.univ) c ≤
      ∑ m ∈ messages, (rate * (occupied (Concrete.encodingHashInput p root k m) c).card +
        (1-rate) * (validRows accepted (Concrete.encodingHashInput p root k m) c).card) := by
  intro rate
  unfold cachedWeight
  rw [Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  refine scan_mass_le p root k m c (validRows accepted (Concrete.encodingHashInput p root k m) c) ?_
  intro r hr
  simp only [validRows, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  obtain ⟨w, _, hit⟩ := hr
  simp [occupied, hit]

private theorem finite_weight (p root : PublicParameter) (k : LeafIndex) (family : Finset (Message × Randomness))
    (c : QueryCache HashSpec) : cachedWeight p root k family c ≠ ⊤ := by
  unfold cachedWeight
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦ (lt_of_le_of_lt (prEvent_le_one _) ENNReal.one_lt_top).ne

private theorem mean_scale (g : HashOutput → ℝ≥0∞) (s : ℝ≥0∞) :
    freshMean (fun v ↦ s * g v) = s * freshMean g := by
  unfold freshMean
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ ↦ mul_left_comm ..

/-- Physical header shared by every signing search at this leaf. -/
@[expose] def leafHeader (p root : PublicParameter) (k : LeafIndex) : Option Slice := some (p,root,k)

private theorem foreign_update (p root : PublicParameter) (k : LeafIndex)
    (family : Finset (Message × Randomness)) (st : QueryCache HashSpec)
    (a : HashInput) (cold : st a = none) (other : header a ≠ leafHeader p root k) (w : HashOutput) :
    cachedWeight p root k family (st.cacheQuery a w) = cachedWeight p root k family st ∧
    matchedWeight p root k family (st.cacheQuery a w) = matchedWeight p root k family st := by
  have each (i : Message × Randomness) := unchanged_at_other_key header label accepted (Concrete.encodingHashInput p root k i.1)
    _ (schedule_nodup p root k i.1 i.2) st a cold
    (fun r eq ↦ other (eq.trans (header_input p root k i.1 r))) w
  exact ⟨Finset.sum_congr rfl (fun i _ ↦ (each i).1), Finset.sum_congr rfl (fun i _ ↦ (each i).2)⟩

/-- The compensated single-probe accounting telescopes for every adaptive, privately randomized
hash program run from a cache with finitely many accepted rows. The caller may stop after
observing its answers. -/
theorem adaptive_match_le {α : Type} (p root : PublicParameter) (k : LeafIndex)
    (family : Finset (Message × Randomness)) (caller : OracleComp Common.SufCma.World α)
    (c : QueryCache HashSpec) (finite : (acceptedAddresses (leafHeader p root k) c).Finite) :
    let run := (simulateQ (unifFwdImpl HashSpec + (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))) caller).run c
    let rate := Pr{let w ← $ᵗ HashOutput}[w ∈ accepted]
    let value := fun st ↦ rate * matchedWeight p root k family st
    let reserve := fun st ↦ (1/2^144 : ℝ≥0∞) * ((acceptedAddresses (leafHeader p root k) st).ncard * cachedWeight p root k family st)
    (∑' z, Pr{let u ← run}[u = z] * value z.2) + reserve c ≤
      value c + ∑' z, Pr{let u ← run}[u = z] * reserve z.2 := by
  classical
  intro run rate value reserve
  refine QueryImpl.run_compensated oracle _ (finite_run (leafHeader p root k)) value reserve ?_ ?_ caller c finite
  · intro st _
    exact ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by norm_num))
      (ENNReal.mul_ne_top (by simp) (finite_weight p root k family st))
  · intro t st hs
    rcases t with n | a
    · have coins : ((oracle (.inl n)).run st) =
          (fun u ↦ (u,st)) <$> (liftM (unifSpec.query n) : ProbComp _) := rfl
      rw [coins, tsum_prEvent_map_mul, tsum_prEvent_map_mul]
      simp only [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul, le_refl]
    · cases hit : st a with
      | some w =>
        have hot : (oracle (.inr a)).run st = pure (w,st) := QueryImpl.withCaching_run_some _ hit
        rw [hot, tsum_prEvent_pure_mul, tsum_prEvent_pure_mul]
      | none =>
        have cold : (oracle (.inr a)).run st =
            (fun w ↦ (w,st.cacheQuery a w)) <$> ($ᵗ HashOutput) := QueryImpl.withCaching_run_none _ hit
        rw [cold, tsum_prEvent_map_mul, tsum_prEvent_map_mul]
        by_cases localKey : header a = leafHeader p root k
        · have cover b (same : header b = header a) w (hw : st b = some w) d (hd : label w = some d) :
              b ∈ hs.toFinset := hs.mem_toFinset.mpr ⟨same.trans localKey, w, hw, (label_spec hd).1⟩
          have step := compensate_probe p root k family st a hit hs.toFinset cover
          rw [← Set.ncard_eq_toFinset_card _ hs] at step
          change freshMean (fun w ↦ rate * matchedWeight p root k family (st.cacheQuery a w)) + _ ≤
            _ + freshMean (fun w ↦ (1/2^144 : ℝ≥0∞) *
              ((acceptedAddresses (leafHeader p root k) (st.cacheQuery a w)).ncard * cachedWeight p root k family (st.cacheQuery a w)))
          simp_rw [count_update (leafHeader p root k) st hs a _ hit, localKey, true_and]
          rw [mean_scale, mean_scale]
          exact step
        · have unchanged (w : HashOutput) := foreign_update p root k family st a hit localKey w
          have addresses (w : HashOutput) :
              acceptedAddresses (leafHeader p root k) (st.cacheQuery a w) = acceptedAddresses (leafHeader p root k) st := by
            simp [addresses_update _ _ _ _ hit, localKey]
          dsimp only [reserve, value]
          simp only [fun w ↦ (unchanged w).1, fun w ↦ (unchanged w).2, addresses,
            ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul, le_refl]

/-- Charge probes with the given header. Private coins and all other headers have cost zero. -/
@[expose] noncomputable def headerCost (h : Option Slice) : Common.SufCma.World.Domain → Nat
  | .inl _ => 0
  | .inr a => if header a = h then 1 else 0

private noncomputable abbrev countAt (h : Option Slice) (c : QueryCache HashSpec) : ℝ≥0∞ :=
  (acceptedAddresses h c).ncard

private noncomputable abbrev rate : ℝ≥0∞ := Pr{let w ← $ᵗ HashOutput}[w ∈ accepted]

private theorem count_step (h : Option Slice) (t : Common.SufCma.World.Domain) (c : QueryCache HashSpec)
    (finite : (acceptedAddresses h c).Finite) :
    (∑' z, Pr{let u ← (oracle t).run c}[u = z] * countAt h z.2) ≤
      countAt h c + rate * headerCost h t := by
  classical
  cases t with
  | inl n =>
    change (∑' z, Pr{let u ← ((fun w ↦ (w,c)) <$> (liftM (unifSpec.query n) : ProbComp _))}[u = z] * _) ≤ _
    rw [tsum_prEvent_map_mul]
    simp only [headerCost, Nat.cast_zero, mul_zero, add_zero, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul, le_refl]
  | inr a =>
    cases hit : c a with
    | some w =>
      have hot : (oracle (.inr a)).run c = pure (w,c) := QueryImpl.withCaching_run_some _ hit
      rw [hot, tsum_prEvent_pure_mul]
      exact le_self_add
    | none =>
      have cold : (oracle (.inr a)).run c =
          (fun w ↦ (w,c.cacheQuery a w)) <$> ($ᵗ HashOutput) := QueryImpl.withCaching_run_none _ hit
      rw [cold, tsum_prEvent_map_mul]
      dsimp only [countAt]
      simp_rw [count_update h c finite a _ hit]
      by_cases eq : header a = h
      · simp only [eq, true_and, headerCost, ↓reduceIte, Nat.cast_one, mul_one]
        have inc (w : HashOutput) : (if w ∈ accepted then countAt h c + 1 else countAt h c) =
            countAt h c + (if w ∈ accepted then 1 else 0) := by split <;> simp_all
        simp_rw [inc, mul_add, mul_ite, mul_one, mul_zero]
        rw [tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
        rw [rate, prEvent_eq_tsum_ite]
      · simp only [eq, false_and, ↓reduceIte, headerCost, Nat.cast_zero, mul_zero, add_zero, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul, le_refl]

/-- Even when the caller stops on its observed answers, at most `q` probes under a header
increase its expected accepted cache size by at most `q` times the acceptance probability. -/
theorem expected_accepted_le {α : Type} (h : Option Slice) (caller : OracleComp Common.SufCma.World α)
    (q : Nat) (bound : Common.QueryCostAtMost caller (headerCost h) q)
    (c : QueryCache HashSpec) (finite : (acceptedAddresses h c).Finite) :
    (∑' z, Pr{let u ← (simulateQ XmssSecurity.romImpl caller).run c}[u = z] *
      ((acceptedAddresses h z.2).ncard : ℝ≥0∞)) ≤
      ((acceptedAddresses h c).ncard : ℝ≥0∞) + Pr{let w ← $ᵗ HashOutput}[w ∈ accepted] * q := by
  change (∑' z, Pr{let u ← (simulateQ oracle caller).run c}[u = z] * countAt h z.2) ≤ countAt h c + rate * q
  induction caller using OracleComp.inductionOn generalizing q c with
  | pure x =>
    rw [simulateQ_pure, StateT.run_pure, tsum_prEvent_pure_mul]
    exact le_self_add
  | query_bind t k ih =>
    obtain ⟨enough,next⟩ := (Common.isWeightBound_query_bind_iff ..).mp bound
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, tsum_prEvent_bind_mul]
    calc
      _ ≤ ∑' z, Pr{let u ← (oracle t).run c}[u = z] * (countAt h z.2 + rate * (q-headerCost h t : Nat)) := by
        apply tsum_le_tsum
        intro z
        by_cases mem : z ∈ support ((oracle t).run c)
        · exact mul_le_mul_right (ih z.1 _ (next z.1) z.2 (finite_run h t c finite z mem)) _
        · simp only [prEvent_eq_zero_of_not_mem_support _ mem, zero_mul]
          exact zero_le
      _ = (∑' z, Pr{let u ← (oracle t).run c}[u = z] * countAt h z.2) + rate * (q-headerCost h t : Nat) := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
      _ ≤ _ := by
        calc
          _ ≤ (countAt h c + rate * headerCost h t) + rate * (q-headerCost h t : Nat) :=
            add_le_add_left (count_step h t c finite) _
          _ = _ := by rw [add_assoc, ← mul_add, ← Nat.cast_add, Nat.add_sub_of_le enough]

end XmssSecurity.Bridge.PackedSelection
end
