module

public import XmssSecurity.Proof.PackedSigningMatch
public import XmssSecurity.Proof.PackedFirstCredit
import all XmssSecurity.Proof.PackedFirstCredit
import all XmssSecurity.Proof.PackedContactBound
import all XmssSecurity.Proof.PackedDigest
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.PackedSigningMatch
import all XmssSecurity.Proof.PackedSelectionReserve

/-!
# Matching an accepted digest at the first signing request

The real setup cache is empty under every message header. The prefix ending at a
leaf's first request spends only adversarial queries at that header. Summing over
leaves retains the adversary's shared budget, including when its messages are adaptive.
-/

public section
namespace XmssSecurity.Bridge
open OracleComp OracleSpec Common Seeded LeanXmss.ProgrammedChains PackedSelection
open scoped ENNReal BigOperators
set_option backward.isDefEq.respectTransparency false

private theorem setup_unoccupied (pk : PublicKey) (ends : Ends) (c : QueryCache HashSpec)
    (setup : (pk.root,c) ∈ support ((simulateQ randomOracle
      (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅)) (k : LeafIndex) :
    occupiedAddresses (leafHeader pk.parameter pk.root k) c = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hdr,stored⟩
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp stored
  obtain ⟨site,rfl⟩ := canonical_of_entry pk.parameter (fun _ => 0) ends pk.root c setup x w hw
  rw [header_none_of_site (canonicalInput_atSite ..)] at hdr
  cases hdr

private theorem prefix_budget {α : Type} (k : LeafIndex) (p : PublicParameter)
    (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (x : OracleComp (OracleWorld + SigningSpec) α) (st : DisclosureState)
    (q : Nat) (bound : QueryCostAtMost x fee q) :
    QueryCostAtMost (firstAt k p u ends high ctx x st) (headerCost (leafHeader p ctx.root k)) q := by
  induction x using OracleComp.inductionOn generalizing st q with
  | pure => exact isWeightBound_pure ..
  | query_bind t next ih =>
    obtain ⟨room,tail⟩ := (isWeightBound_query_bind_iff ..).mp bound
    rw [← Nat.sub_add_cancel room,Nat.add_comm]
    rcases t with (n|x)|r
    · exact (isWeightBound_query (spec := OracleWorld) (headerCost (leafHeader p ctx.root k)) (.inl n)).bind
        fun v => ih v st _ (tail v)
    · change QueryCostAtMost (if _ then _ else _) _ _
      split
      · exact isWeightBound_pure ..
      · apply QueryCostAtMost.bind (a := 1)
        · by_cases hit : ∃ j : Position, LeanXmss.VerifierWitness.chainInput p j.1 j.2.1 j.2.2 (u j) = x
          · obtain ⟨j,rfl⟩ := hit
            rw [installed_hit,simulateQ_pure]
            exact isWeightBound_pure ..
          · rw [installed_miss _ _ _ _ _ (not_exists.mp hit)]
            apply (isWeightBound_query (spec := OracleWorld) (headerCost (leafHeader p ctx.root k)) (.inr x)).mono
            simp only [headerCost]
            split <;> decide
        · exact fun v => ih v st _ (tail v)
    · change QueryCostAtMost (installedUntilWith _ _ _ _ _ _ _ (if _ then _ else _) _ _) _ _
      split
      · exact isWeightBound_pure ..
      · next other =>
        exact (foreign_sign p u ends ctx r st k other).bind fun z => ih z.1 _ _ (tail z.1)

/-- The sum over leaves and over uniformly possible starts, before division by
the number of starts. Only the cache at (or before) the first request is used.
The bound is uniform in the derivation table used for earlier requests. -/
theorem first_matches_sum_le (fallback : Message) (a : Adversary1) (pk : PublicKey) (q : Nat) (bound : OwnBound1 a q)
    (small : q ≤ 2^143) (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112)
    (rnd : RandomizerOutputs) (c : QueryCache HashSpec) (setup : (pk.root,c) ∈ support
      ((simulateQ randomOracle (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅)) :
    let ctx := signingContext pk.parameter pk.root ends rnd c
    let before := fun k => firstAt k pk.parameter u ends high ctx ((toModelAdversary a).main pk) ⟨initialDepths,[]⟩
    ∑ k : LeafIndex, ∑' z, Pr{let v ← (simulateQ romImpl (before k)).run c}[v = z] *
      (∑ base, selectedMatchProbability pk.parameter pk.root k (z.1.getD fallback) base z.2) ≤ 2*q := by
  intro ctx before
  let run k := (simulateQ romImpl (before k)).run c
  let occ k := ∑' z, Pr{let v ← run k}[v = z] *
    ((occupiedAddresses (leafHeader pk.parameter pk.root k) z.2).ncard : ℝ≥0∞)
  let hits k := ∑' z, Pr{let v ← run k}[v = z] *
    ((acceptedAddresses (leafHeader pk.parameter pk.root k) z.2).ncard : ℝ≥0∞)
  have budget k := prefix_budget k pk.parameter u ends high ctx _ ⟨initialDepths,[]⟩ q (direct_cost a pk q bound)
  have clean := setup_unoccupied pk ends c setup
  have single k := chosen_match_sum_le pk.parameter pk.root k (fun z : Option Message => z.getD fallback)
    (before k) q small (budget k) c (clean k)
  have thin k : hits k = ENNReal.ofReal codewordFraction * occ k :=
    expected_accepted_eq_occupied _ q (before k) (budget k) c (clean k)
  have total : ∑ k, hits k ≤ ENNReal.ofReal codewordFraction * q := by
    rw [← acceptance_eq]
    exact packed_first_accepted_le a pk q bound u ends high rnd c setup
  simp_rw [thin] at total
  rw [← Finset.mul_sum] at total
  have occ_le : ∑ k, occ k ≤ q := (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr (by norm_num [codewordFraction])).ne' ENNReal.ofReal_ne_top).mp total
  exact (Finset.sum_le_sum fun k _ => single k).trans (by
    change ∑ k, 2 * occ k ≤ 2*q
    rw [← Finset.mul_sum]
    exact mul_le_mul_right occ_le _)

private theorem sum_low (f : Randomness → ℝ≥0∞) :
    (∑ w : HashOutput, f (w.extractLsb' 0 randomnessBits)) =
      ∑ _ : HashOutput, ((∑ r, f r) / 2^144) := by
  calc
    _ = ∑ z : BitVec 112 × Randomness, f z.2 := Fintype.sum_equiv randomizerHalves _ _ (fun _ => rfl)
    _ = _ := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_bitVec,nsmul_eq_mul]
      change (↑(2^112 : Nat) : ℝ≥0∞) * _ = (↑(2^256 : Nat) : ℝ≥0∞) * (_ / 2^144)
      rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
        show (2 : ℝ≥0∞)^256 = 2^112 * 2^144 by ring,div_eq_mul_inv,
        mul_assoc,mul_left_comm (2^144 : ℝ≥0∞),ENNReal.mul_inv_cancel (by norm_num) (by norm_num),mul_one]

/-- Averaging the packed SHAKE word at the message selected by the stopped prefix
is equivalent to using a fresh uniform randomizer, even if the message depends on
the prefix's entire cache. The sums on both sides have the same table normalization. -/
theorem firstAt_fresh_selected {α : Type} (key : LeafIndex) (pk : PublicKey)
    (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112) (c : QueryCache HashSpec)
    (a : OracleComp (OracleWorld + SigningSpec) α) (st : DisclosureState)
    (choose : Option Message × QueryCache HashSpec → Message)
    (score : Option Message × QueryCache HashSpec → Randomness → ℝ≥0∞) :
    let run := fun (t : RandomizerOutputs) => (simulateQ romImpl (firstAt key pk.parameter u ends high
      (signingContext pk.parameter pk.root ends t c) a st)).run c
    (∑ t : RandomizerOutputs, ∑' z, Pr{let v ← run t}[v = z] * score z ((t ⟨key,choose z⟩).extractLsb' 0 randomnessBits)) =
      ∑ t : RandomizerOutputs, ∑' z, Pr{let v ← run t}[v = z] * ((∑ b, score z b)/2^144) := by
  intro run
  classical
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  apply tsum_congr
  intro z
  let req : SignRequest := ⟨key,choose z⟩
  let C := {i : SignRequest // i ≠ req}
  let e := Equiv.funSplitAt req HashOutput
  let mass (rest : C → HashOutput) := Pr{let v ← run (e.symm (0,rest))}[v = z]
  have off (t : RandomizerOutputs) : run t = run (e.symm (0,fun j => t j.val)) := by
    unfold run signingContext
    congr 2
    apply firstAt_congr
    intro j hj msg
    have ne : (⟨j,msg⟩ : SignRequest) ≠ req := fun eq => hj (congrArg SignRequest.leafIndex eq)
    simp [e,Equiv.funSplitAt,Equiv.piSplitAt,ne]
  calc
    _ = ∑ pair : HashOutput × (C → HashOutput), mass pair.2 * score z (pair.1.extractLsb' 0 randomnessBits) := by
      apply Fintype.sum_equiv e
      intro t
      rw [off t]
      rfl
    _ = ∑ pair : HashOutput × (C → HashOutput), mass pair.2 * ((∑ b,score z b)/2^144) := by
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm,
        Finset.sum_comm (s := Finset.univ (α := HashOutput)) (t := Finset.univ (α := C → HashOutput))]
      apply Finset.sum_congr rfl
      intro rest _
      dsimp only
      exact (Finset.mul_sum ..).symm.trans ((congrArg (mass rest * ·) (sum_low (score z))).trans (Finset.mul_sum ..))
    _ = _ := by
      symm
      apply Fintype.sum_equiv e
      intro t
      rw [off t]
      rfl

/-- The expected sum of the matching probabilities at actual first requests, using each
request's own SHAKE-derived randomizer base. An early termination contributes zero.
The expectation is over the uniform derivation table and over the stopped prefixes. -/
theorem first_signed_matches_le (fallback : Message) (a : Adversary1) (pk : PublicKey) (q : Nat)
    (bound : OwnBound1 a q) (small : q ≤ 2^143) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (c : QueryCache HashSpec) (setup : (pk.root,c) ∈ support
      ((simulateQ randomOracle (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅)) :
    let run := fun k t => (simulateQ romImpl (firstAt k pk.parameter u ends high
      (signingContext pk.parameter pk.root ends t c) ((toModelAdversary a).main pk) ⟨initialDepths,[]⟩)).run c
    (∑ t : RandomizerOutputs, ∑ k : LeafIndex, ∑' z,
      Pr{let v ← run k t}[v = z] * (match z.1 with
        | none => 0
        | some m => selectedMatchProbability pk.parameter pk.root k m
            ((t ⟨k,m⟩).extractLsb' 0 randomnessBits) z.2)) /
        Fintype.card RandomizerOutputs ≤ (2*q)/2^144 := by
  intro run
  let D : ℝ≥0∞ := 2^144
  let mass k t z := Pr{let v ← run k t}[v = z]
  let score k (z : Option Message × QueryCache HashSpec) b :=
    selectedMatchProbability pk.parameter pk.root k (z.1.getD fallback) b z.2
  let word k (t : RandomizerOutputs) (z : Option Message × QueryCache HashSpec) :=
    (t ⟨k,z.1.getD fallback⟩).extractLsb' 0 randomnessBits
  have fresh k : (∑ t : RandomizerOutputs, ∑' z, mass k t z * score k z (word k t z)) =
      ∑ t : RandomizerOutputs, ∑' z, mass k t z * ((∑ b, score k z b)/D) :=
    firstAt_fresh_selected k pk u ends high c _ ⟨initialDepths,[]⟩ (fun z => z.1.getD fallback) (score k)
  have each t : (∑ k : LeafIndex, ∑' z, mass k t z * ((∑ b, score k z b)/D)) ≤ (2*q)/D := by
    simp only [div_eq_mul_inv,← mul_assoc,ENNReal.tsum_mul_right,← Finset.sum_mul]
    exact mul_le_mul_left (first_matches_sum_le fallback a pk q bound small u ends high t c setup) _
  have nonzero : (Fintype.card RandomizerOutputs : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have fin : (Fintype.card RandomizerOutputs : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  apply (ENNReal.div_le_iff nonzero fin).mpr
  calc
    _ ≤ ∑ t : RandomizerOutputs, ∑ k : LeafIndex, ∑' z, mass k t z * score k z (word k t z) := by
      apply Finset.sum_le_sum
      intro t _
      apply Finset.sum_le_sum
      intro k _
      apply tsum_le_tsum
      rintro ⟨m,cache⟩
      cases m with
      | none => simp only [mul_zero,zero_le]
      | some m => exact le_rfl
    _ = ∑ t : RandomizerOutputs, ∑ k : LeafIndex, ∑' z, mass k t z * ((∑ b,score k z b)/D) := by
      rw [Finset.sum_comm,Finset.sum_congr rfl (fun k _ => fresh k),Finset.sum_comm]
    _ ≤ _ := (Finset.sum_le_sum (fun t _ => each t)).trans_eq (by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; exact mul_comm ..)

end XmssSecurity.Bridge
end
