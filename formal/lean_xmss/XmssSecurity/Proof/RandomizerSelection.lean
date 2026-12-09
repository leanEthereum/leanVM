module

public import Common.WithHash
public import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.CyclicMass
import XmssSecurity.SigningFailure.Window
import Common.Codec

/-!
# The signing search in a partially populated hash oracle

The selected randomizer and encoding are read from the first accepted raw answer. The
selection law retains the initial hash cache, including any trials queried before signing.
-/

public section
namespace LeanXmss.RandomizerSelection

open HashSig (Message HashInput HashOutput)
open OracleComp OracleSpec LeanXmss.Verification
open scoped ENNReal

/-- Raw 256-bit hash answers whose 144-bit projection decodes to an accepted codeword. -/
noncomputable def accepted : Finset HashOutput := Finset.univ.filter fun y ↦ Codeword.Valid (y.extractLsb' 0 144)

theorem mem_accepted (y : HashOutput) : y ∈ accepted ↔ Codeword.Valid (y.extractLsb' 0 144) := by
  simp only [accepted, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A fresh 256-bit answer is accepted with the fraction of valid 144-bit digests. -/
theorem acceptance_rate :
    Pr{let y ← $ᵗ HashOutput}[y ∈ accepted] =
      (171599407929672932648141304823101934536 : ℝ≥0∞) / 2^144 := by
  classical
  rw [AcceptedScan.acceptanceProbability_eq_card, Fintype.card_bitVec]
  have hcard : accepted.card = 171599407929672932648141304823101934536 * 2^112 := by
    rw [accepted, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      SigningFailure.card_codewordOutput, Codeword.card_valid]
  rw [hcard]
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (by simp) (by norm_num))
    (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow]

/-- The hash input for the message digest at the indicated randomizer. -/
@[expose] def input (p : PublicParameter) (k : LeafIndex) (m : Message) (r : Randomizer) : HashInput :=
  thInput p (hashDomainFields (.message k)) (m.bytes.toList ++ paddedDigest r)

/-- A consecutive segment of the signing schedule with addition modulo the randomizer width. -/
def schedule (base : Randomizer) (n j : Nat) : List Randomizer :=
  (List.range' j n).map fun t ↦ base + BitVec.ofNat 144 t

theorem schedule_succ (base : Randomizer) (n j : Nat) :
    schedule base (n+1) j = (base + BitVec.ofNat 144 j) :: schedule base n (j+1) := by
  simp [schedule, List.range'_succ]

/-- Return the wire randomizer and the digits of the selected raw answer. -/
@[expose] def selection (z : Option (Randomizer × HashOutput)) : Option (Randomizer × Encoding) :=
  z.map fun (r,y) ↦ (r, Codeword.digestDigits (y.extractLsb' 0 144))

/-- The signer and the accepted-answer scan issue the same free-oracle computation, including
when the remaining trial budget is exhausted. -/
theorem search_eq_scan (p : PublicParameter) (k : LeafIndex) (m : Message) (base : Randomizer)
    (n j : Nat) :
    KeyGenerationAndSigning.searchRandomizers (m := OracleComp HashSpec)
      (fun r ↦ Codeword.decode <$> messageDigestWithHash p k m r) base n j =
      selection <$> AcceptedScan.scanWithAnswer accepted (input p k m) (schedule base n j) := by
  induction n generalizing j with
  | zero => simp [KeyGenerationAndSigning.searchRandomizers, schedule, AcceptedScan.scanWithAnswer, selection]
  | succ n ih =>
    rw [KeyGenerationAndSigning.searchRandomizers, schedule_succ]
    simp only [AcceptedScan.scanWithAnswer, messageDigestWithHash, thWithHash, oracleHashWithHash,
      map_bind, map_pure, bind_assoc, pure_bind]
    apply bind_congr
    intro y
    have mem : y ∈ accepted ↔ Codeword.Valid (y.extractLsb' 0 144) := by
      simp only [accepted, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : Codeword.Valid (y.extractLsb' 0 144)
    · have decode : Codeword.decode (y.extractLsb' 0 144) = some (Codeword.digestDigits _) :=
        ite_eq_left hv
      rw [decode, ite_eq_left (mem.mpr hv), map_pure]
      rfl
    · have decode : Codeword.decode (y.extractLsb' 0 144) = none := ite_eq_right hv
      rw [decode, ite_eq_right (mt mem.mp hv)]
      simpa only [messageDigestWithHash, thWithHash, oracleHashWithHash, map_bind, map_pure] using ih (j+1)

theorem schedule_inputs_nodup (p : PublicParameter) (k : LeafIndex) (m : Message) (base : Randomizer) :
    ((schedule base randomizerAttemptLimit 0).map (input p k m)).Nodup := by
  simp only [schedule, ← List.range_eq_range', List.map_map]
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj h
  simp only [Function.comp_apply, input, thInput, paddedDigest, List.append_cancel_left_eq,
    List.append_cancel_right_eq] at h
  have bits := congrArg (HashSig.ofLittleEndianBytes 18) h
  simp only [HashSig.ofLittleEndianBytes_littleEndianBytes] at bits
  have steps : BitVec.ofNat 144 i = BitVec.ofNat 144 j := by
    simpa [← BitVec.add_assoc] using congrArg (fun z ↦ -base + z) bits
  have eq := congrArg BitVec.toNat steps
  simp only [BitVec.toNat_ofNat] at eq
  simp only [List.mem_range, randomizerAttemptLimit] at hi hj
  omega

/-- Conditional on any initial cache, the exact probability of an event on the signer's
selected randomizer and encoding is the accepted-scan fold for that cache. -/
theorem pr_search (p : PublicParameter) (k : LeafIndex) (m : Message) (base : Randomizer)
    (cache : QueryCache HashSpec) (event : Option (Randomizer × Encoding) → Prop) :
    Pr{let z ← (simulateQ randomOracle (KeyGenerationAndSigning.searchRandomizers
        (fun r ↦ Codeword.decode <$> messageDigestWithHash p k m r)
        base randomizerAttemptLimit 0)).run cache}[event z.1] =
      AcceptedScan.answerProbability accepted (input p k m) cache (event ∘ selection)
        (schedule base randomizerAttemptLimit 0) := by
  rw [search_eq_scan]
  simpa only [simulateQ_map, StateT.run_map, prEvent_norm, Function.comp_apply] using
    AcceptedScan.prEvent_scanWithAnswer accepted (input p k m) _ (schedule_inputs_nodup p k m base)
      cache (event ∘ selection)

private def next : Equiv.Perm Randomizer where
  toFun r := r + 1
  invFun r := r - 1
  left_inv r := BitVec.add_sub_cancel r 1
  right_inv r := BitVec.sub_add_cancel r 1

private theorem schedule_orbit (base : Randomizer) (n j : Nat) :
    schedule base n j = AcceptedScan.orbit next n (base + BitVec.ofNat 144 j) := by
  induction n generalizing j with
  | zero => simp [schedule, AcceptedScan.orbit]
  | succ n ih =>
    rw [AcceptedScan.orbit_succ, schedule_succ,
      ih, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl

/-- Across all starting randomizers, selection of an initially occupied set is bounded by
the number of occupied trials and the size of that set at the fresh acceptance and rejection rates. -/
theorem scan_mass_le (p : PublicParameter) (k : LeafIndex) (m : Message)
    (cache : QueryCache HashSpec) (s : Finset Randomizer)
    (warm : s ⊆ AcceptedScan.occupied (input p k m) cache) :
    let rate := Pr{let y ← $ᵗ HashOutput}[y ∈ accepted]
    rate * ∑ base : Randomizer,
      Pr{let z ← (simulateQ randomOracle (AcceptedScan.scan accepted (input p k m)
        (schedule base randomizerAttemptLimit 0))).run cache}[∃ r ∈ s, z.1 = some r] ≤
      rate * (AcceptedScan.occupied (input p k m) cache).card + (1-rate) * s.card := by
  have orbit (base : Randomizer) : schedule base randomizerAttemptLimit 0 =
      AcceptedScan.orbit next randomizerAttemptLimit base := by
    simpa only [BitVec.add_zero] using schedule_orbit base randomizerAttemptLimit 0
  have nodup base := schedule_inputs_nodup p k m base
  simp only [orbit] at nodup
  simpa only [orbit] using AcceptedScan.cyclic_selection_mass_le accepted (input p k m) cache s warm
    next randomizerAttemptLimit nodup

/-- Sum over all starting randomizers of the probability that the signer selects a member
of a specified set of cached trials. The two terms charge occupied trials and target trials
at the fresh acceptance and rejection rates respectively. -/
theorem selection_mass_le (p : PublicParameter) (k : LeafIndex) (m : Message)
    (cache : QueryCache HashSpec) (s : Finset Randomizer)
    (warm : s ⊆ AcceptedScan.occupied (input p k m) cache) :
    let rate := Pr{let y ← $ᵗ HashOutput}[y ∈ accepted]
    rate * ∑ base : Randomizer,
      Pr{let z ← (simulateQ randomOracle (KeyGenerationAndSigning.searchRandomizers
          (fun r ↦ Codeword.decode <$> messageDigestWithHash p k m r)
          base randomizerAttemptLimit 0)).run cache}[∃ r ∈ s, z.1.map Prod.fst = some r] ≤
      rate * (AcceptedScan.occupied (input p k m) cache).card + (1-rate) * s.card := by
  have bound := scan_mass_le p k m cache s warm
  simpa only [search_eq_scan, AcceptedScan.scan, simulateQ_map, StateT.run_map,
    prEvent_norm, selection, Option.map_map, Function.comp_def] using bound

end LeanXmss.RandomizerSelection
end
