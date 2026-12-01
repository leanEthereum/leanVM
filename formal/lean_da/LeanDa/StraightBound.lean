module

public import LeanDa.Straight
public import LeanDa.WithHash

@[expose] public section

/-!
# The straight-line verdict's bound

The simulated world with a verdict after the draws of the adversary's root (`idealT`: `H` and
the draws random oracles, the adversary's permutation calls simulated) is the right side of
EthLib's seeded-duplex bound (`Sponge.SeededDuplex.prEvent_challenges_le`). For the straight-line
verdict (`tailH`, `LeanDa.Straight`) a true verdict is a bad cache of the world
(`not_good_of_tail`), whose probability is bounded phase by phase (`prob_world_not_good_le`): the
adversary's at most `2 Q + 1` queries, `Q` of them of draws, by the bad-event budget; the
verifier's reading of its root's draws, one fresh try; the verdict's hashes, by the budget again
(`prT_idealT_tailH_le`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA; the
straight-line argument is built on his notions (his arguments of knowledge and their extractors,
the form of his code-binding game).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec Common PqDas
open EthLib.Cryptography.Sponge EthLib.Cryptography.Sponge.SeededDuplex
open EthLib.Cryptography.Indifferentiability (RomSpec GameSpec)
open EthLib.Cryptography.Hash.Keccak (State duplexSimulator256 duplexSimInit256)
open scoped ENNReal

namespace LeanDa

/-! ## The simulated world with a verdict -/

section Ideal

variable (r : ℕ) {Crs Proof : Type}
  {rel : Unit × Vector UInt8 32 × MembershipChallenge → (Fin (r * 128) → Cell) → Bool}
  (ps : Nark (Unit × Vector UInt8 32 × MembershipChallenge) (Fin (r * 128) → Cell) Crs
      Proof rel)
  (ext : Nark.Extractor (Unit × Vector UInt8 32 × MembershipChallenge) (Fin (r * 128) → Cell)
      Crs Proof)

/-- **The simulated world with a verdict `T`** after the draws of the adversary's root: the right
side of `Sponge.SeededDuplex.prEvent_challenges_le`. -/
noncomputable def idealT (A : CodeBindingAdvB r Crs Proof) (crs : Crs)
    (T : CbOut r Proof → MembershipChallenge →
      OracleComp (RomSpec ByteArray (Vector UInt8 32)) Bool) :
    ProbComp Bool :=
  (simulateQ gImpl (advSim r A crs >>= fun out ↦
    oracleChallenges (Msg := ByteArray) (Dg := Vector UInt8 32) (Z := Draw) (n := nLabels)
      out.1.1 >>= fun zs ↦ (simulateQ embG (T out (drawsVec zs)) :))).run' (∅, ∅)

/-! ## The verdict in the straight-line world -/

/-- **The verdict is at most a bad cache**, the draws read at all labels. -/
theorem prT_tailL_le (hr : r ≤ maxRows) (A : CodeBindingAdvB r Crs Proof) (crs : Crs)
    (L : List (Fin nLabels)) (hlen : L.length = nLabels)
    (hidx : ∀ i (hi : i < L.length), (L[i]).val = i) :
    Pr{let b ← (simulateQ gImpl (advSim r A crs >>= tailL r ps ext L crs)).run' (∅, ∅)}[
        b = true] ≤
      Pr{let z ← (simulateQ gImpl (advSim r A crs >>= tailL r ps ext L crs)).run (∅, ∅)}[
        ¬ Good r z.2] := by
  rw [StateT.run'_eq, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz hz1 ↦ ?_
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w, -, hz⟩ := hz
  exact not_good_of_tail r ps ext hr L hlen hidx crs w.1 w.2 hz hz1

/-! ## The world's queries -/

/-- `H` among coins and `H`, one each. -/
def tCount : (RomSpec ByteArray (Vector UInt8 32)).Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem isWeightBound_walkM {ι : Type} {spec : OracleSpec.{0, 0} ι}
    (H : List UInt8 → OracleComp spec (Vector UInt8 32)) (w : ι → ℕ)
    (hH : ∀ a, QueryCostAtMost (H a) w 1) (path : List (Vector UInt8 32)) :
    ∀ (idx : ℕ) (node : Vector UInt8 32),
      QueryCostAtMost (walkMWithHash H idx node path) w path.length := by
  induction path with
  | nil => intro idx node; exact isWeightBound_pure _ _ _
  | cons s rest ih =>
    intro idx node
    exact ((hH _).bind fun _ ↦ ih _ _).mono (by simp only [List.length_cons]; omega)

theorem isWeightBound_verifyCellM {ι : Type} {spec : OracleSpec.{0, 0} ι}
    (H : List UInt8 → OracleComp spec (Vector UInt8 32)) (w : ι → ℕ)
    (hH : ∀ a, QueryCostAtMost (H a) w 1)
    (com : Vector UInt8 32) (p : Fin (r * 128)) (x : Cell) (τ : ByteOpening) :
    QueryCostAtMost (verifyCellMWithHash H r com p x τ) w (τ.path.length + 2) :=
  ((hH _).bind fun _ ↦ (isWeightBound_walkM H w hH _ _ _).bind fun _ ↦
    isWeightBound_pure _ _ 0).mono (by simp only [List.length_append, List.length_singleton]; omega)

theorem isWeightBound_tailH (crs : Crs) (out : CbOut r Proof) (l : MembershipChallenge) :
    QueryCostAtMost (tailH r ps ext crs out l) tCount (commitCalls r + (9 + logMaxRows)) := by
  classical
  have h1 : ∀ a, QueryCostAtMost (LeanDa.hH a) tCount 1 := fun a ↦
    isWeightBound_query (spec := RomSpec ByteArray (Vector UInt8 32)) tCount (.inr ⟨a.toArray⟩)
  have hc := isWeightBound_commitCellsM LeanDa.hH tCount 1 1 (fun a b ↦ h1 _) (fun x ↦ h1 _)
    (ext crs ((), out.1.1, l) out.1.2)
  have hc' : QueryCostAtMost (commitCellsMWithHash LeanDa.hH (ext crs ((), out.1.1, l) out.1.2))
      tCount (commitCalls r) := hc.mono (le_of_eq (by ring))
  unfold tailH
  refine hc'.bind fun root ↦ ?_
  split_ifs
  · split
    · split_ifs with hlen
      · exact (isWeightBound_verifyCellM r LeanDa.hH tCount h1 _ _ _ _).mono (by omega)
      · exact isWeightBound_pure _ _ _
    · exact isWeightBound_pure _ _ _
  · exact isWeightBound_pure _ _ _
  · exact isWeightBound_pure _ _ _

/-- **The derivation lift keeps the hash count** and asks no draw. -/
theorem isWeightBound_embG_h {α : Type} {Y : OracleComp (RomSpec ByteArray (Vector UInt8 32)) α}
    {N : ℕ} (h : QueryCostAtMost Y tCount N) :
    IsQueryBoundP (spec := GW) (simulateQ embG Y :) (hgCalls · = true) N := by
  have h' : IsQueryBoundP Y (·.isRight = true) N :=
    (isQueryBound_congr (fun t b ↦ by rcases t with _ | _ <;> simp [tCount]; omega)
      (fun t b ↦ by rcases t with _ | _ <;> simp [tCount])).mp h
  refine h'.simulateQ_of_step (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rcases t with k | m
    · simp at ht
    · exact (isQueryBoundP_query_iff _ _ _).mpr fun _ ↦ Nat.one_pos
  · rcases t with k | m
    · exact (isQueryBoundP_query_iff _ _ _).mpr fun h ↦ by simp [hgCalls] at h
    · simp at ht

theorem isWeightBound_embG_g {α : Type} (Y : OracleComp (RomSpec ByteArray (Vector UInt8 32)) α) :
    IsQueryBoundP (spec := GW) (simulateQ embG Y :) (gwCalls · = true) 0 :=
  isQueryBoundP_simulateQ_zero Y fun t ↦ by
    rcases t with k | m <;> exact (isQueryBoundP_query_iff _ _ _).mpr fun h ↦ by simp at h

/-- **The simulated adversary makes at most `2 Q + 1` queries of `H` or the draws, `Q` of them
of the draws**, for an adversary that, with EthLib's simulator, asks the random oracles at most
`Q` times. -/
theorem isWeightBound_advSim (A : CodeBindingAdvB r Crs Proof) (Q : ℕ) (crs : Crs)
    (hB : IsQueryBoundP (duplexAdversary duplexSimulator256 duplexSimInit256 (A ((), crs)))
      (·.isRight = true) Q) :
    IsQueryBoundP (advSim r A crs) (hgCalls · = true) (2 * Q + 1) ∧
      IsQueryBoundP (advSim r A crs) (gwCalls · = true) Q := by
  -- The label's hash, then the adversary: `1 + Q` hashes and `Q` duplexing calls.
  have hBh : IsQueryBoundP (duplexHashQuery daDuplex.label >>= fun _ ↦
      duplexAdversary duplexSimulator256 duplexSimInit256 (A ((), crs)))
      (isDuplexHashQuery (Dg := Vector UInt8 32) · = true) (1 + Q) :=
    isQueryBoundP_bind (p := fun t ↦ isDuplexHashQuery (Dg := Vector UInt8 32) t = true)
      ((isQueryBoundP_query_iff _ _ _).mpr fun _ ↦ Nat.one_pos) fun _ _ ↦
      hB.of_imp fun t ht ↦ by rcases t with _ | _ | _ <;> simp_all [isDuplexHashQuery]
  have hBf : IsQueryBoundP (duplexHashQuery daDuplex.label >>= fun _ ↦
      duplexAdversary duplexSimulator256 duplexSimInit256 (A ((), crs)))
      (isDuplexCallQuery (Dg := Vector UInt8 32) · = true) Q := by
    have h := isQueryBoundP_bind (p := fun t ↦ isDuplexCallQuery (Dg := Vector UInt8 32) t = true)
      (n := 0) (m := Q) (oa := duplexHashQuery (A := State) daDuplex.label)
      ((isQueryBoundP_query_iff _ _ _).mpr fun h ↦ by simp [isDuplexCallQuery] at h) fun _ _ ↦
      hB.of_imp fun t ht ↦ by rcases t with _ | _ | _ <;> simp_all [isDuplexCallQuery]
    rwa [zero_add] at h
  have h1 : IsQueryBoundP (advSim r A crs)
      (isDerivHashQuery (Dg := Vector UInt8 32) (Z := Draw) · = true) (1 + Q) := by
    rw [advSim, StateT.run'_eq, isQueryBoundP_map_iff]
    exact daDuplex.isQueryBoundP_seedSim_hash hBh _
  have h2 : IsQueryBoundP (advSim r A crs) (gwCalls · = true) Q := by
    rw [advSim, StateT.run'_eq, isQueryBoundP_map_iff]
    exact daDuplex.isQueryBoundP_seedSim_challenge hBf _
  refine ⟨?_, h2⟩
  refine ((h1.or h2).of_imp fun t ht ↦ ?_).mono (by omega)
  rcases t with (k | m) | x <;> simp_all [hgCalls, isDerivHashQuery]

/-- **A bad cache after the verdict**: its queries of `H`, by the bad-event budget. -/
theorem prob_tail_not_good_le (hr : r ≤ maxRows) (crs : Crs) (out : CbOut r Proof)
    (l : MembershipChallenge) (c : GCache) (hg : Good r c) (hf : GFin c) (N : ℕ)
    (h : gSize c + (commitCalls r + (9 + logMaxRows)) ≤ N) :
    Pr{let z ← (simulateQ gImpl (simulateQ embG (tailH r ps ext crs out l) :)).run c}[
        ¬ Good r z.2] ≤
      ((commitCalls r + (9 + logMaxRows) : ℕ) : ℝ≥0∞) * (65 * N / 2 ^ 256) := by
  have := prob_run_not_good_le r hr (simulateQ embG (tailH r ps ext crs out l) :) c hg hf N _ _
    (isWeightBound_embG_h (isWeightBound_tailH r ps ext crs out l))
    (isWeightBound_embG_g _) h
  simpa using this

/-- **A bad cache after the adversary, the reading of its root's draws and the verdict**: the
adversary's queries (at most `Q₁` of `H` or the draws, `Q₂` of the draws), then one fresh try
for the reading, then the verdict's queries of `H`. -/
theorem prob_world_not_good_le (hr : r ≤ maxRows) (A : CodeBindingAdvB r Crs Proof) (crs : Crs)
    (L : List (Fin nLabels))
    (hread : ∀ d c, Good r c → Pr{let z ← (simulateQ gImpl (readL L d)).run c}[¬ Good r z.2] ≤
      (2 ^ 13 - 1) / 2 ^ 128)
    (N Q₁ Q₂ : ℕ) (ha : IsQueryBoundP (advSim r A crs) (hgCalls · = true) Q₁)
    (hg : IsQueryBoundP (advSim r A crs) (gwCalls · = true) Q₂)
    (hN : Q₁ + 1 + (commitCalls r + (9 + logMaxRows)) ≤ N) :
    Pr{let z ← (simulateQ gImpl (advSim r A crs >>= tailL r ps ext L crs)).run (∅, ∅)}[
        ¬ Good r z.2] ≤
      Q₁ * (65 * N / 2 ^ 256) + Q₂ * ((2 ^ 13 - 1) / 2 ^ 138) +
        ((2 ^ 13 - 1) / 2 ^ 128 +
          ((commitCalls r + (9 + logMaxRows) : ℕ) : ℝ≥0∞) * (65 * N / 2 ^ 256)) := by
  have hf0 : GFin ((∅, ∅) : GCache) := ⟨by simp [domH], by simp [domG]⟩
  have hs0 : gSize ((∅, ∅) : GCache) = 0 := by simp [gSize, domH, domG]
  rw [simulateQ_bind, StateT.run_bind]
  have hadv := prob_run_not_good_le r hr _ (∅, ∅) (good_empty r) hf0 N Q₁ Q₂ ha hg (by omega)
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun p ↦ ¬ Good r p.2)
    (fun z : Bool × GCache ↦ ¬ Good r z.2)
    (ε := (2 ^ 13 - 1) / 2 ^ 128 +
      ((commitCalls r + (9 + logMaxRows) : ℕ) : ℝ≥0∞) * (65 * N / 2 ^ 256))
    fun p hp hgp ↦ ?_).trans (add_le_add hadv le_rfl)
  simp only [not_not] at hgp
  obtain ⟨hfp, hsp⟩ := run_gFin_gSize _ Q₁ ha (∅, ∅) hf0 p hp
  rw [tailL, simulateQ_bind, StateT.run_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun q ↦ ¬ Good r q.2)
    (fun z : Bool × GCache ↦ ¬ Good r z.2)
    (ε := ((commitCalls r + (9 + logMaxRows) : ℕ) : ℝ≥0∞) * (65 * N / 2 ^ 256))
    fun q hq hgq ↦ ?_).trans (add_le_add (hread _ _ hgp) le_rfl)
  simp only [not_not] at hgq
  obtain ⟨hfq, hsq⟩ := readL_gFin_gSize L _ p.2 hfp hq
  have hN' : gSize q.2 + (commitCalls r + (9 + logMaxRows)) ≤ N := by
    have h3 : gSize q.2 ≤ Q₁ + 1 := by
      rw [hs0, zero_add] at hsp
      exact hsq.trans (Nat.add_le_add_right hsp 1)
    exact (Nat.add_le_add_right h3 _).trans hN
  exact prob_tail_not_good_le r ps ext hr crs p.1 q.1 q.2 hgq hfq N hN'

/-- **The straight-line verdict's probability**, for an adversary that, with EthLib's simulator,
asks the random oracles at most `Q` times, and `r ≤ maxRows` rows: at most
`N · 65 N / 2^256 + Q · 2^-10 · (2^13 - 1) / 2^128 + (2^13 - 1) / 2^128` for `N = 2 Q + 2^20`:
the hash's bad events, a fresh draw the adversary's call makes selected and accepting, and the
one fresh try of the verifier's nonce search. -/
theorem prT_idealT_tailH_le (A : CodeBindingAdvB r Crs Proof) (Q : ℕ) (hr : r ≤ maxRows)
    (crs : Crs) (ha : IsQueryBoundP (advSim r A crs) (hgCalls · = true) (2 * Q + 1))
    (hg : IsQueryBoundP (advSim r A crs) (gwCalls · = true) Q) :
    prT (idealT r A crs (tailH r ps ext crs)) ≤
      ((2 * Q + 2 ^ 20 : ℕ) : ℝ≥0∞) * (65 * ((2 * Q + 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 256) +
        (Q * ((2 ^ 13 - 1) / 2 ^ 138) + (2 ^ 13 - 1) / 2 ^ 128) := by
  have hL : logMaxRows = 5 := rfl
  have hN : maxRows = 32 := rfl
  have hread : ∀ d c, Good r c →
      Pr{let z ← (simulateQ gImpl (readL (List.finRange nLabels) d)).run c}[¬ Good r z.2] ≤
        (2 ^ 13 - 1) / 2 ^ 128 := fun d c hc ↦ by
    rw [← readVec_eq_readL, simulateQ_map, StateT.run_map, prEvent_map]
    exact prob_readVec_not_good_le r hr d c hc
  have hT : idealT r A crs (tailH r ps ext crs) =
      (simulateQ gImpl (advSim r A crs >>=
        tailL r ps ext (List.finRange nLabels) crs)).run' (∅, ∅) := by
    unfold idealT tailL
    simp only [← readVec_eq_readL, bind_map_left]
  have hidx : ∀ (n i : ℕ) (hi : i < (List.finRange n).length), ((List.finRange n)[i]).val = i :=
    fun n i hi ↦ by simp
  have h1 := prT_tailL_le r ps ext hr A crs (List.finRange nLabels) (List.length_finRange)
    (hidx nLabels)
  have h2 := prob_world_not_good_le r ps ext hr A crs (List.finRange nLabels) hread
    (2 * Q + 2 ^ 20) (2 * Q + 1) Q ha hg (by unfold commitCalls; omega)
  rw [prT, hT]
  refine h1.trans (h2.trans ?_)
  set x : ℝ≥0∞ := 65 * ((2 * Q + 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 256
  have hQ : ((2 * Q + 1 : ℕ) : ℝ≥0∞) + ((commitCalls r + (9 + logMaxRows) : ℕ) : ℝ≥0∞) ≤
      ((2 * Q + 2 ^ 20 : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_add]; exact_mod_cast (by unfold commitCalls; omega)
  calc ((2 * Q + 1 : ℕ) : ℝ≥0∞) * x + (Q : ℝ≥0∞) * ((2 ^ 13 - 1) / 2 ^ 138) +
        ((2 ^ 13 - 1) / 2 ^ 128 + ((commitCalls r + (9 + logMaxRows) : ℕ) : ℝ≥0∞) * x)
      = (((2 * Q + 1 : ℕ) : ℝ≥0∞) + ((commitCalls r + (9 + logMaxRows) : ℕ) : ℝ≥0∞)) * x +
          ((Q : ℝ≥0∞) * ((2 ^ 13 - 1) / 2 ^ 138) + (2 ^ 13 - 1) / 2 ^ 128) := by ring
    _ ≤ _ := by gcongr

end Ideal

/-! ## The arithmetic of the bound -/

/-- The seeded-duplex term of `Sponge.SeededDuplex.prEvent_challenges_le` for `Q` duplexing calls
of the adversary, the capacity's guess `2^-576`. -/
noncomputable abbrev dupTerm (Q : ℕ) : ℝ≥0∞ :=
  ((Q + nLabels : ℕ) : ℝ≥0∞) * (2 * ((Q + nLabels : ℕ) : ℝ≥0∞) * (2 ^ 576 : ℝ≥0∞)⁻¹)

end LeanDa
