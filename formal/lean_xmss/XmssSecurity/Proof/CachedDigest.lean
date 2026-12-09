module

public import XmssSecurity.Proof.RandomizerSelection
public import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.StoppedPartner
public import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.Compensation
import XmssSecurity.SigningFailure.Window
import Common.Codec

/-!
# Matching accepted digests in the signing search

Two different physical hash inputs with the same parameter and address header can supply the
same accepted digest. At a selected trial, the second digest can already be in the initial
cache. A fresh uniform answer matches each fixed digest with probability at most `2^-144`.
-/

public section
namespace LeanXmss.RandomizerSelection

open HashSig (Message HashInput HashOutput)
open OracleComp OracleSpec OracleComp.AcceptedScan randomOracle.Partners
open scoped ENNReal

/-- The padded parameter and address occupy the first 48 bytes of a message hash input. -/
def header (a : HashInput) : HashInput := a.take 48

/-- The header recovers exactly the parameter and address, independently of the payload. -/
theorem header_thInput (p : PublicParameter) (f : TweakFields) (xs : HashInput) :
    header (thInput p f xs) = paddedDigest p ++ addressBytes f := by
  let pre := paddedDigest p ++ addressBytes f
  have len : pre.length = 48 := by simp [pre, paddedDigest, addressBytes, HashSig.littleEndianBytes]
  change (pre ++ xs).take 48 = pre
  rw [← len, List.take_left]

theorem header_input (p : PublicParameter) (k : LeafIndex) (m : Message) (r : Randomizer) :
    header (input p k m r) = paddedDigest p ++ addressBytes (hashDomainFields (.message k)) :=
  header_thInput p _ _

/-- A valid raw output contributes its low 144 bits to the set of matching digests. -/
def label (w : HashOutput) : Option Digest :=
  if Codeword.Valid (w.extractLsb' 0 144) then some (w.extractLsb' 0 144) else none

theorem label_spec {w : HashOutput} {d : Digest} (eq : label w = some d) :
    w ∈ accepted ∧ w.extractLsb' 0 144 = d := by
  unfold label at eq
  split at eq
  · rename_i h
    exact ⟨(mem_accepted w).mpr h,
      Option.some.inj eq⟩
  · cases eq

/-- The low 144 bits of a fresh full hash word hit a fixed digest with
probability exactly one in `2^144`. -/
theorem truncated_rate (d : Digest) :
    Pr{let w ← $ᵗ HashOutput}[w.extractLsb' 0 144 = d] = 1/2^144 := by
  classical
  rw [SampleableType.prEvent_uniformSample, Fintype.card_bitVec, ← Fintype.card_subtype]
  let e : {w : HashOutput // w.extractLsb' 0 144 = d} ≃ BitVec 112 :=
    { toFun := fun w ↦ (SigningFailure.splitOutput w).2
      invFun := fun t ↦ ⟨SigningFailure.splitOutput.symm (d,t),
        congrArg Prod.fst (SigningFailure.splitOutput.apply_symm_apply (d,t))⟩
      left_inv := fun w ↦ Subtype.ext (SigningFailure.splitOutput.injective (by
        rw [Equiv.apply_symm_apply]; exact Prod.ext w.property.symm rfl))
      right_inv := fun t ↦ congrArg Prod.snd (SigningFailure.splitOutput.apply_symm_apply (d,t)) }
  rw [Fintype.card_congr e, Fintype.card_bitVec]
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (by simp) (by norm_num))
    (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow]

/-- A fresh word matches an indicated accepted digest with probability at most one in `2^144`. -/
theorem label_rate (d : Digest) :
    Pr{let w ← $ᵗ HashOutput}[label w = some d] ≤ 1/2^144 := by
  classical
  apply (prEvent_mono _ _ (fun w : HashOutput ↦ w.extractLsb' 0 144 = d)
    fun _ h ↦ (label_spec h).2).trans_eq
  exact truncated_rate d

/-- Probability of selecting a digest that has a second matching cache entry at the same
header. The first term accounts for partnerships already present before signing. The second
charges at most one digest match per candidate entry for a fresh answer. -/
theorem selected_match_le (p : PublicParameter) (k : LeafIndex) (m : Message) (base : Randomizer)
    (c : QueryCache HashSpec) (rows : Finset HashInput)
    (covered : ∀ b, header b = header (input p k m base) → ∀ w, c b = some w →
      ∀ d, label w = some d → b ∈ rows) :
    let rate := Pr{let y ← $ᵗ HashOutput}[y ∈ accepted]
    rate * Pr{let z ← (simulateQ randomOracle (KeyGenerationAndSigning.searchRandomizers
        (fun r ↦ Codeword.decode <$> Verification.messageDigestWithHash p k m r)
        base randomizerAttemptLimit 0)).run c}[
          ∃ r digits, z.1 = some (r,digits) ∧ Partner header label z.2 (input p k m r)] ≤
      rate * partneredMass header label accepted (input p k m) (schedule base randomizerAttemptLimit 0) c +
        (1/2^144) * rows.card := by
  have stopped := stopped_partner_le header label accepted (input p k m) _ (schedule_inputs_nodup p k m base)
    c (header (input p k m base)) (fun r ↦ (header_input p k m r).trans (header_input p k m base).symm)
    (fun _ _ h ↦ (label_spec h).1)
  have rate := storedDigest_rate_le header label c _ rows _ covered label_rate
  have fresh := (prEvent_mono ($ᵗ HashOutput)
    (fun w ↦ w ∈ accepted ∧ StoredDigest header label c (header (input p k m base)) w)
    _ fun _ h ↦ h.2).trans rate
  apply le_trans _ (stopped.trans (add_le_add_right fresh _))
  apply mul_le_mul_right
  simp only [search_eq_scan, simulateQ_map, StateT.run_map, prEvent_norm]
  apply prEvent_mono
  rintro ⟨z, cache⟩ ⟨r, digits, selected, matched⟩
  rcases z with _ | ⟨t,w⟩
  · cases selected
  · have eq : t = r := congrArg Prod.fst (Option.some.inj selected)
    exact ⟨t,w,rfl, eq ▸ matched⟩

private theorem input_injective (p : PublicParameter) (k : LeafIndex) (m : Message) :
    Function.Injective (input p k m) := by
  intro r t eq
  simp only [input, thInput, paddedDigest, List.append_cancel_left_eq, List.append_cancel_right_eq] at eq
  simpa only [HashSig.ofLittleEndianBytes_littleEndianBytes] using congrArg (HashSig.ofLittleEndianBytes 18) eq

private theorem accepted_nonempty : accepted.Nonempty := by
  by_contra h
  have empty := Finset.not_nonempty_iff_eq_empty.mp h
  have rate := acceptance_rate
  rw [empty] at rate
  simp at rate
  have cast := congrArg ENNReal.toReal rate
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow] at cast

/-- Over a family of signing schedules for the same leaf, one fresh physical hash query
can increase the expected mass of partnered selections. The reserve counts previously
accepted rows and the probability of selecting an occupied trial. -/
theorem compensate_probe (p : PublicParameter) (k : LeafIndex) (family : Finset (Message × Randomizer))
    (c : QueryCache HashSpec) (a : HashInput) (cold : c a = none) (rows : Finset HashInput)
    (covered : ∀ b, header b = header a → ∀ w, c b = some w → ∀ d, label w = some d → b ∈ rows) :
    let rate := Pr{let y ← $ᵗ HashOutput}[y ∈ accepted]
    let ε : ℝ≥0∞ := 1/2^144
    let H (st : QueryCache HashSpec) := ∑ i ∈ family,
      cachedMass accepted (input p k i.1) (schedule i.2 randomizerAttemptLimit 0) st
    let Φ (st : QueryCache HashSpec) := ∑ i ∈ family,
      partneredMass header label accepted (input p k i.1) (schedule i.2 randomizerAttemptLimit 0) st
    let update := fun v ↦ c.cacheQuery a v
    rate * freshMean (fun v ↦ Φ (update v)) + ε * ((rows.card : ℝ≥0∞) * H c) ≤
      rate * Φ c + ε * freshMean (fun v ↦
        (if v ∈ accepted then (rows.card : ℝ≥0∞) + 1 else rows.card) * H (update v)) := by
  obtain ⟨ref, ok⟩ := accepted_nonempty
  exact compensate_sum family header label accepted (fun i ↦ input p k i.1)
    (fun i _ ↦ input_injective p k i.1) (fun i ↦ schedule i.2 randomizerAttemptLimit 0)
    (fun i _ ↦ schedule_inputs_nodup p k i.1 i.2) c a cold ref ok (1/2^144) _
    (priorPairRate_le header label c a rows _ covered label_rate) (fun _ _ h ↦ (label_spec h).1) label_rate

end LeanXmss.RandomizerSelection
end
