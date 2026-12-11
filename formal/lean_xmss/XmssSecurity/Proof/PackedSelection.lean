module

public import XmssSecurity.Proof.RandomizerSchedule
public import XmssSecurity.Proof.Bridge.Real
public import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.CyclicMass
import XmssSecurity.SigningFailure.Window

/-!
# The accepted-answer scan for the packed signer

The scan uses the packed public root and the big-endian counter at each trial.
A cache may already contain answers from key generation or adaptive adversary queries.
-/

public section
namespace XmssSecurity.Bridge
open OracleSpec OracleComp
open HashSig.OverPermutation
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The signer's search returns the first accepted digest together with its randomizer. -/
@[expose] def packedSelection (p root : Digest) (k : LeafIndex) (m : Message) (base : Randomness) :
    Nat → Nat → OracleComp HashSpec (Option (Randomness × Encoding))
  | 0, _ => pure none
  | n + 1, t => do
      let rho := Concrete.trialRandomness base t
      let h ← Concrete.encodingHash p root k m rho
      match TargetSum.decodeDigest h with
      | some digits => return some (rho,digits)
      | none => packedSelection p root k m base n (t+1)

namespace PackedSelection

/-- The raw hash outputs accepted by the target-sum encoding. -/
@[expose] def accepted : Finset HashOutput := Finset.univ.filter fun w =>
  LeanXmss.Codeword.Valid (w.extractLsb' 0 144)

theorem mem_accepted (w : HashOutput) :
    w ∈ accepted ↔ LeanXmss.Codeword.Valid (w.extractLsb' 0 144) := by simp [accepted]

/-- Randomizers in the order submitted to the packed hash oracle. -/
def schedule (base : Randomness) (n t : Nat) : List Randomness :=
  (List.range' t n).map (Concrete.trialRandomness base)

/-- Every trial in the packed randomizer search has a distinct hash input. -/
theorem schedule_nodup (p root : Digest) (k : LeafIndex) (m : Message) (base : Randomness) :
    ((schedule base LeanXmss.randomizerAttemptLimit 0).map
      (Concrete.encodingHashInput p root k m)).Nodup := by
  simp only [schedule, ← List.range_eq_range', List.map_map]
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj heq
  have tr : Concrete.trialRandomness base i = Concrete.trialRandomness base j :=
    (Concrete.encodingHashInput_inj (parameter := p) (root := root) (leafIndex := k) (message := m)
      (randomness := Concrete.trialRandomness base i) (randomness' := Concrete.trialRandomness base j) heq).2.2.2.2
  have low : BitVec.ofNat randomnessBits i = BitVec.ofNat randomnessBits j := by
    have h := congrArg Concrete.reverseRandomness tr
    simpa only [Concrete.trialRandomness, Concrete.reverseRandomness_reverseRandomness, add_right_inj] using h
  have eq := congrArg BitVec.toNat low
  simp only [BitVec.toNat_ofNat, randomnessBits] at eq
  simp only [List.mem_range, LeanXmss.randomizerAttemptLimit] at hi hj
  omega

/-- Decode the selected raw hash output. -/
@[expose] def decode (z : Option (Randomness × HashOutput)) : Option (Randomness × Encoding) :=
  z.map fun (rho,w) => (rho,TargetSum.digestEncoding (w.extractLsb' 0 144))

/-- The packed model's randomizer loop and the library scan issue exactly the same queries,
including the final failed trial. -/
theorem eq_scan (p root : Digest) (k : LeafIndex) (m : Message) (base : Randomness) (n t : Nat) :
    packedSelection p root k m base n t =
      decode <$> AcceptedScan.scanWithAnswer accepted
        (Concrete.encodingHashInput p root k m) (schedule base n t) := by
  induction n generalizing t with
  | zero => simp [packedSelection, schedule, AcceptedScan.scanWithAnswer, decode]
  | succ n ih =>
    rw [packedSelection]
    simp only [schedule, List.range'_succ, List.map_cons, AcceptedScan.scanWithAnswer,
      Concrete.encodingHash, Concrete.oracleHash, truncateHash, digestBits, bind_assoc, pure_bind, map_bind]
    apply bind_congr
    intro w
    by_cases ok : LeanXmss.Codeword.Valid (w.extractLsb' 0 144)
    · rw [ite_eq_left ((mem_accepted w).2 ok), ← decode_eq, show LeanXmss.Codeword.decode
          (w.extractLsb' 0 144) = some _ from ite_eq_left ok, map_pure]
      rfl
    · rw [ite_eq_right (mt (mem_accepted w).1 ok), ← decode_eq, show LeanXmss.Codeword.decode
          (w.extractLsb' 0 144) = none from ite_eq_right ok]
      exact ih (t+1)

/-- Conditional on any initial cache, the selected randomizer and codeword have the
library's stopped-scan distribution. -/
theorem pr_selection (p root : Digest) (k : LeafIndex) (m : Message) (base : Randomness)
    (cache : QueryCache HashSpec) (event : Option (Randomness × Encoding) → Prop) :
    Pr{let z ← (simulateQ randomOracle (packedSelection p root k m base LeanXmss.randomizerAttemptLimit 0)).run cache}[event z.1] =
      AcceptedScan.answerProbability accepted (Concrete.encodingHashInput p root k m) cache
        (event ∘ decode) (schedule base LeanXmss.randomizerAttemptLimit 0) := by
  rw [eq_scan]
  simpa only [simulateQ_map, StateT.run_map, prEvent_norm, Function.comp_apply] using
    AcceptedScan.prEvent_scanWithAnswer accepted _ _ (schedule_nodup p root k m base) cache (event ∘ decode)

private theorem schedule_orbit (base : Randomness) (n t : Nat) :
    schedule base n t = AcceptedScan.orbit Concrete.nextRandomness n (Concrete.trialRandomness base t) := by
  induction n generalizing t with
  | zero => simp [schedule, AcceptedScan.orbit]
  | succ n ih =>
    rw [AcceptedScan.orbit_succ, Concrete.nextRandomness_trial, ← ih]
    simp [schedule,List.range'_succ]

/-- Over all possible starting randomizers, the cached trials are charged once to
their occupancy, even when the signer performs a full lifetime of unsuccessful trials. -/
theorem scan_mass_le (p root : Digest) (k : LeafIndex) (m : Message)
    (cache : QueryCache HashSpec) (s : Finset Randomness)
    (warm : s ⊆ AcceptedScan.occupied (Concrete.encodingHashInput p root k m) cache) :
    let rate := Pr{let y ← $ᵗ HashOutput}[y ∈ accepted]
    rate * ∑ base : Randomness,
      Pr{let z ← (simulateQ randomOracle
        (AcceptedScan.scan accepted (Concrete.encodingHashInput p root k m) (schedule base LeanXmss.randomizerAttemptLimit 0))).run cache}[∃ r ∈ s, z.1 = some r] ≤
      rate * (AcceptedScan.occupied (Concrete.encodingHashInput p root k m) cache).card + (1-rate) * s.card := by
  have orbit (base : Randomness) : schedule base LeanXmss.randomizerAttemptLimit 0 =
      AcceptedScan.orbit Concrete.nextRandomness LeanXmss.randomizerAttemptLimit base := by
    rw [schedule_orbit, Concrete.trialRandomness_zero]
  have nodup base := schedule_nodup p root k m base
  simp only [orbit] at nodup
  have bound := AcceptedScan.cyclic_selection_mass_le accepted (Concrete.encodingHashInput p root k m)
    cache s warm Concrete.nextRandomness LeanXmss.randomizerAttemptLimit nodup
  simpa only [orbit] using bound

/-- Over all possible starting randomizers, the cached trials are charged once to
their occupancy, even when the signer performs a full lifetime of unsuccessful trials. -/
theorem selection_mass_le (p root : Digest) (k : LeafIndex) (m : Message)
    (cache : QueryCache HashSpec) (s : Finset Randomness)
    (warm : s ⊆ AcceptedScan.occupied (Concrete.encodingHashInput p root k m) cache) :
    let rate := Pr{let y ← $ᵗ HashOutput}[y ∈ accepted]
    rate * ∑ base : Randomness,
      Pr{let z ← (simulateQ randomOracle
        (packedSelection p root k m base LeanXmss.randomizerAttemptLimit 0)).run cache}[∃ r ∈ s, z.1.map Prod.fst = some r] ≤
      rate * (AcceptedScan.occupied (Concrete.encodingHashInput p root k m) cache).card + (1-rate) * s.card := by
  simpa only [eq_scan, AcceptedScan.scan, simulateQ_map, StateT.run_map, prEvent_norm,
    decode, Option.map_map, Function.comp_def] using scan_mass_le p root k m cache s warm

end PackedSelection
end XmssSecurity.Bridge
end
