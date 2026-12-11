module

public import XmssSecurity.Proof.PackedSelection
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
namespace XmssSecurity.Bridge.PackedSelection

open LeanXmss (randomizerAttemptLimit)
open LeanXmss.SigningFailure (splitOutput)
set_option backward.isDefEq.respectTransparency false
open OracleComp OracleSpec OracleComp.AcceptedScan randomOracle.Partners
open scoped ENNReal

/-- A packed message-hash input identifies the parameter, public root and signing leaf.
The raw input need not have the leaf at the start. -/
abbrev Slice := PublicParameter × Digest × LeafIndex

private abbrev Fields := Slice × Message × Randomness

private def pack (v : Fields) : HashInput :=
  Concrete.encodingHashInput v.1.1 v.1.2.1 v.1.2.2 v.2.1 v.2.2

private theorem pack_inj : Function.Injective pack := by
  rintro ⟨⟨p,root,k⟩,m,r⟩ ⟨⟨p',root',k'⟩,m',r'⟩ same
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Concrete.encodingHashInput_inj same
  rfl

/-- Decode the selection slice of a physical query. Other input formats have no slice. -/
noncomputable def header (a : HashInput) : Option Slice :=
  (Function.partialInv pack a).map Prod.fst

theorem header_input (p root : Digest) (k : LeafIndex) (m : Message) (r : Randomness) :
    header (Concrete.encodingHashInput p root k m r) = some (p,root,k) := by
  exact congrArg (Option.map Prod.fst) (Function.partialInv_left pack_inj ((p,root,k),m,r))

/-- A valid raw output contributes its low 144 bits to the set of matching digests. -/
def label (w : HashOutput) : Option Digest :=
  if LeanXmss.Codeword.Valid (w.extractLsb' 0 144) then some (w.extractLsb' 0 144) else none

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
  simpa only [truncateHash, digestBits, Nat.cast_pow, Nat.cast_ofNat, one_div] using
    Rom.uniform_truncate_probability d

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
theorem selected_match_le (p root : Digest) (k : LeafIndex) (m : Message) (base : Randomness)
    (c : QueryCache HashSpec) (rows : Finset HashInput)
    (covered : ∀ b, header b = header (Concrete.encodingHashInput p root k m base) → ∀ w, c b = some w →
      ∀ d, label w = some d → b ∈ rows) :
    let rate := Pr{let y ← $ᵗ HashOutput}[y ∈ accepted]
    rate * Pr{let z ← (simulateQ randomOracle (packedSelection p root k m base randomizerAttemptLimit 0)).run c}[
          ∃ r digits, z.1 = some (r,digits) ∧ Partner header label z.2 (Concrete.encodingHashInput p root k m r)] ≤
      rate * partneredMass header label accepted (Concrete.encodingHashInput p root k m) (schedule base randomizerAttemptLimit 0) c +
        (1/2^144) * rows.card := by
  have stopped := stopped_partner_le header label accepted (Concrete.encodingHashInput p root k m) _ (schedule_nodup p root k m base)
    c (header (Concrete.encodingHashInput p root k m base)) (fun r ↦ (header_input p root k m r).trans (header_input p root k m base).symm)
    (fun _ _ h ↦ (label_spec h).1)
  have rate := storedDigest_rate_le header label c _ rows _ covered label_rate
  have fresh := (prEvent_mono ($ᵗ HashOutput)
    (fun w ↦ w ∈ accepted ∧ StoredDigest header label c (header (Concrete.encodingHashInput p root k m base)) w)
    _ fun _ h ↦ h.2).trans rate
  apply le_trans _ (stopped.trans (add_le_add_right fresh _))
  apply mul_le_mul_right
  simp only [eq_scan, simulateQ_map, StateT.run_map, prEvent_norm]
  apply prEvent_mono
  rintro ⟨z, cache⟩ ⟨r, digits, selected, matched⟩
  rcases z with _ | ⟨t,w⟩
  · cases selected
  · have eq : t = r := congrArg Prod.fst (Option.some.inj selected)
    exact ⟨t,w,rfl, eq ▸ matched⟩

private theorem input_injective (p root : Digest) (k : LeafIndex) (m : Message) :
    Function.Injective (Concrete.encodingHashInput p root k m) := by
  intro r t eq
  exact (Concrete.encodingHashInput_inj eq).2.2.2.2

/-- A fresh 256-bit answer is accepted with the fraction of valid 144-bit digests. -/
theorem acceptance_rate :
    Pr{let y ← $ᵗ HashOutput}[y ∈ accepted] =
      (171599407929672932648141304823101934536 : ℝ≥0∞) / 2^144 := by
  classical
  rw [AcceptedScan.acceptanceProbability_eq_card, Fintype.card_bitVec]
  have hcard : accepted.card = 171599407929672932648141304823101934536 * 2^112 := by
    rw [accepted, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact LeanXmss.SigningFailure.card_codewordOutput.trans (by rw [LeanXmss.Codeword.card_valid])
  rw [hcard]
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (by simp) (by norm_num))
    (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, hashOutputBits]

private theorem accepted_nonempty : accepted.Nonempty := by
  by_contra h
  have empty := Finset.not_nonempty_iff_eq_empty.mp h
  have rate := acceptance_rate
  rw [empty] at rate
  simp at rate
  have cast := congrArg ENNReal.toReal rate
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, hashOutputBits] at cast

/-- Over a family of signing schedules for the same leaf, one fresh physical hash query
can increase the expected mass of partnered selections. The reserve counts previously
accepted rows and the probability of selecting an occupied trial. -/
theorem compensate_probe (p root : Digest) (k : LeafIndex) (family : Finset (Message × Randomness))
    (c : QueryCache HashSpec) (a : HashInput) (cold : c a = none) (rows : Finset HashInput)
    (covered : ∀ b, header b = header a → ∀ w, c b = some w → ∀ d, label w = some d → b ∈ rows) :
    let rate := Pr{let y ← $ᵗ HashOutput}[y ∈ accepted]
    let ε : ℝ≥0∞ := 1/2^144
    let H (st : QueryCache HashSpec) := ∑ i ∈ family,
      cachedMass accepted (Concrete.encodingHashInput p root k i.1) (schedule i.2 randomizerAttemptLimit 0) st
    let Φ (st : QueryCache HashSpec) := ∑ i ∈ family,
      partneredMass header label accepted (Concrete.encodingHashInput p root k i.1) (schedule i.2 randomizerAttemptLimit 0) st
    let update := fun v ↦ c.cacheQuery a v
    rate * freshMean (fun v ↦ Φ (update v)) + ε * ((rows.card : ℝ≥0∞) * H c) ≤
      rate * Φ c + ε * freshMean (fun v ↦
        (if v ∈ accepted then (rows.card : ℝ≥0∞) + 1 else rows.card) * H (update v)) := by
  obtain ⟨ref, ok⟩ := accepted_nonempty
  exact compensate_sum family header label accepted (fun i ↦ Concrete.encodingHashInput p root k i.1)
    (fun i _ ↦ input_injective p root k i.1) (fun i ↦ schedule i.2 randomizerAttemptLimit 0)
    (fun i _ ↦ schedule_nodup p root k i.1 i.2) c a cold ref ok (1/2^144) _
    (priorPairRate_le header label c a rows _ covered label_rate) (fun _ _ h ↦ (label_spec h).1) label_rate

end XmssSecurity.Bridge.PackedSelection
end
