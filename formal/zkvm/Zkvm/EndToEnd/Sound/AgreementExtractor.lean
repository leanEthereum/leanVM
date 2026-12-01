module

public import LeanVM.Protocol.EndToEnd.Sound.CutXrun
public import LeanVM.Protocol.Compile.Rom.Chain
public import LeanVM.Protocol.Verifier.Cost
public import LeanVM.Protocol.EndToEnd.Sound.Extractor
import LeanVM.Protocol.Compile.Rom.Step
import LeanVM.Protocol.Extraction.Halting
import LeanVM.Protocol.Extraction.Extract
import LeanVM.Protocol.Whir.Params.DescentCheck
public import LeanVM.Protocol.Whir.Params.Iface
public import LeanVM.Protocol.Extraction.Merkle
public import LeanVM.Protocol.EndToEnd.Sound.Theorem
import LeanVM.Protocol.EndToEnd.Sound.Runs

-- LeanVM/Protocol/EndToEnd/Sound/Avail.lean
section

/-!
# What the extractor can read

The agreement-set extractor reads the seed and replays the cut verifier on the answers of the
adversary's part of the log, its first `k` entries. Without failure, the seed's hash precedes its
permutation (`lt_of_laneDigest`), and the cut verifier's permutations follow it in order
(`replay_chain`), as does the final query's proof of work after the cut (`absorb_chain`,
`duplex_chain`). So either the first `k` entries answer the seed and every permutation of the cut
(`Avail`), or the final proof of work's permutation is first answered at an entry `j ≥ k`, a fresh
answer of the verifier, which hits it (`FinalHit`, read off the log before it: the replay on its
answers is the same). `avail_or_hit` says so for every accepted proof.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The seed of `spongeSeedWith` with answers in `Option`: the bytecode's hash, then the
permutation of the initial state. -/
theorem leanVmSeed_run_option (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (bc : List K) (pd : Digest256) :
    (leanVmSeed bc pd).run H F =
      (H (versionTag ++ bc.flatMap K.toBytes)).bind fun d ↦ F (seedInput d pd) := by
  rcases hH : H (versionTag ++ bc.flatMap K.toBytes) with _ | d <;>
    simp [Seed.run, Seed.hsRun, leanVmSeed, hH, bind, pure]

variable {X : Type} {σs : Seeds X} {ℓ : Log}

/-- **The seed's chain**: without failure, the seed is the answer of a permutation entry `i₀`,
and a prefix of the log that does not give the seed ends at or before it. -/
theorem seed_chain (hf : ¬ Fail σs ℓ) {bc : List K} {pd : Digest256} {seed : KeccakState}
    (h : (leanVmSeed bc pd).run (lookH ℓ) (lookF ℓ) = some seed) :
    ∃ i₀, OutAt ℓ i₀ seed ∧
      ∀ m, (leanVmSeed bc pd).run (lookH (ℓ.take m)) (lookF (ℓ.take m)) ≠ some seed → m ≤ i₀ := by
  rw [leanVmSeed_run_option] at h
  obtain ⟨d, hd, ht⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, he, hee, hen⟩ := (lookH_eq_some_iff ℓ _ d).mp hd
  obtain ⟨i₀, hi₀, hei, hin⟩ := (lookF_eq_some_iff ℓ _ seed).mp ht
  have hlt : e < i₀ := lt_of_laneDigest hf he hi₀ hee hei (laneDigest_seedInput d pd)
  refine ⟨i₀, ⟨hi₀, _, hei⟩, fun m hm ↦ ?_⟩
  by_contra hmi
  apply hm
  rw [leanVmSeed_run_option, lookH_take_of_first he hee hen (by omega), Option.bind_some]
  exact (FirstAt.lookF_take ⟨hi₀, seed, hei, hin⟩ (by omega)).trans ht

/-- The state the verifier starts from on the proof `π`, at the seed. -/
def startState (π : Proof) (seed : KeccakState) : VerifierProgramState :=
  ⟨⟨seed, [], none⟩, π.stream, π.openings, []⟩

/-- **The first `k` entries answer the extractor's queries**: the seed, and every permutation
input of the cut verifier's replay. -/
def Avail (bc : List K) (pd : Digest256) (π : Proof) (ℓ : Log) (k : ℕ) (seed : KeccakState) : Prop :=
  (leanVmSeed bc pd).run (lookH (ℓ.take k)) (lookF (ℓ.take k)) = some seed ∧
    ∀ x ∈ replayIn (lookF ℓ) (leanVmProgramCut bc pd) (startState π seed),
      lookF (ℓ.take k) x = lookF ℓ x

/-- **The final proof of work after the log `ℓ'`**: on `ℓ'`'s answers, the seed, the cut
verifier's replay and the nonce's absorption return; the permutation input that follows, the final
level's query depth, the positions its first sample names and the phase they open. -/
def grindData (bc : List K) (pd : Digest256) (π : Proof) (ℓ' : Log) :
    Option (KeccakState × ℕ × ℕ × List Opening) :=
  ((leanVmSeed bc pd).run (lookH ℓ') (lookF ℓ')).bind fun seed ↦
  (replayU (lookF ℓ') (leanVmProgramCut bc pd) (startState π seed)).bind fun r ↦
  (Whir.ladder r.1.2.1.1.stackLog r.1.2.1.2).bind fun config ↦
  match r.2.openings, r.2.stream, r.2.sponge.ground with
  | phase :: _, n :: _, none =>
    (absorb (m := Option) (lookF ℓ') r.2.sponge n dsPowNonce).map fun sp1 ↦
      (duplexInput sp1, finalDepth r.1.2.1.1.stackLog 0 config,
        min (128 / finalDepth r.1.2.1.1.stackLog 0 config) (finalCount config), phase)
  | _, _, _ => none

/-- **The answer `u` at the input `t` hits the final proof of work after the log `ℓ'`**: `t` is
the final proof of work's permutation input after `ℓ'`, and `u` hits it. -/
def FinalHit (bc : List K) (pd : Digest256) (π : Proof) (ℓ' : Log) (t u : KeccakState) : Prop :=
  ∃ d n phase, grindData bc pd π ℓ' = some (t, d, n, phase) ∧
    GrindHit Whir.queryGrindingBits d n phase u

/-- **Available, or a fresh hit**: without failure, on an accepted proof, the first `k` entries
answer the extractor's queries, or a permutation entry `j ≥ k` answers a hit of the final proof
of work after the log before it. -/
theorem avail_or_hit (hf : ¬ Fail σs ℓ) {bc : List K} {pd : Digest256} {π : Proof}
    (hv : Rom.verify (lookH ℓ) (lookF ℓ) (leanVmSeed bc pd) (leanVmVerifierProgram bc pd) π =
      some true) (k : ℕ) :
    ∃ seed, (leanVmSeed bc pd).run (lookH ℓ) (lookF ℓ) = some seed ∧
      (Avail bc pd π ℓ k seed ∨
        ∃ j, k ≤ j ∧ ∃ (hj : j < ℓ.length) (t u : KeccakState), ℓ[j] = .inr (t, u) ∧
          FinalHit bc pd π (ℓ.take j) t u) := by
  obtain ⟨seed, s, hseed, hx⟩ := xrun_of_verify hv
  obtain ⟨d, hxg⟩ := xrun_leanVmProgramG hx
  obtain ⟨s₁, h₁, -, hrep, -, hend⟩ :=
    replayU_cut (F' := lookF ℓ) hxg (by rfl) fun _ _ ↦ rfl
  refine ⟨seed, hseed, ?_⟩
  obtain ⟨i₀, hout₀, hseedk⟩ := seed_chain hf hseed
  obtain ⟨i', hi', hout', hchain⟩ := replay_chain hf _ (startState π seed) hrep hout₀
  obtain ⟨config, hconfig, n, xs, sp1, sp2, phase, rest, hst, hg, hsp1, hsp2, hop, hhit⟩ := hend
  obtain ⟨i₁, hi₁, hout₁, habs⟩ := absorb_chain hf hout' hsp1
  obtain ⟨j, hj, hfirst, hout⟩ := duplex_chain hf hout₁ hsp2
  by_cases hav : Avail bc pd π ℓ k seed
  · exact Or.inl hav
  right
  have hkj : k ≤ j := by
    by_contra hkj
    refine hav ⟨?_, fun x hx ↦ ?_⟩
    · by_contra hne
      have := hseedk k hne
      omega
    · obtain ⟨jx, h1, h2, hfx⟩ := hchain x hx
      exact hfx.lookF_take (by omega)
  have hseedj : (leanVmSeed bc pd).run (lookH (ℓ.take j)) (lookF (ℓ.take j)) = some seed := by
    by_contra hne
    have := hseedk j hne
    omega
  have hrepj : replayU (lookF (ℓ.take j)) (leanVmProgramCut bc pd) (startState π seed) =
      some ((true, d), s₁) := by
    rw [replayU_congr _ _ fun x hx ↦ ?_]
    · exact hrep
    · obtain ⟨jx, h1, h2, hfx⟩ := hchain x hx
      exact hfx.lookF_take (by omega)
  have habsj : absorb (m := Option) (lookF (ℓ.take j)) s₁.sponge n dsPowNonce = some sp1 := by
    rw [absorb_congr n dsPowNonce fun y hy ↦ ?_]
    · exact hsp1
    · obtain ⟨jy, h1, h2, hfy⟩ := habs y hy
      exact hfy.lookF_take (by omega)
  obtain ⟨hjl, v, hej, -⟩ := hfirst
  obtain ⟨hjl', x, hej'⟩ := hout
  have hv' : v = sp2.state := by
    have := hej.symm.trans hej'
    simp only [Sum.inr.injEq, Prod.mk.injEq] at this
    exact this.2
  rw [hv'] at hej
  refine ⟨j, hkj, hjl, duplexInput sp1, sp2.state, hej, _, _, phase, ?_, hhit⟩
  simp only [grindData, hseedj, Option.bind_some, hrepj, hconfig, hop, hst, hg, habsj,
    Option.map_some]

/-- The seed on a log's answers is the seed on any longer log's. -/
theorem seed_run_append {bc : List K} {pd : Digest256} {ℓ' : Log} {seed : KeccakState}
    (h : (leanVmSeed bc pd).run (lookH ℓ') (lookF ℓ') = some seed) (ℓ'' : Log) :
    (leanVmSeed bc pd).run (lookH (ℓ' ++ ℓ'')) (lookF (ℓ' ++ ℓ'')) = some seed := by
  rw [leanVmSeed_run_option] at h ⊢
  obtain ⟨d, hd, ht⟩ := Option.bind_eq_some_iff.mp h
  rw [lookH_append_of_some hd, Option.bind_some, lookF_append_of_some ht]

/-- **The final proof of work's data persists on a longer log.** -/
theorem grindData_append {bc : List K} {pd : Digest256} {π : Proof} {ℓ' : Log}
    {D : KeccakState × ℕ × ℕ × List Opening} (h : grindData bc pd π ℓ' = some D) (ℓ'' : Log) :
    grindData bc pd π (ℓ' ++ ℓ'') = some D := by
  unfold grindData at h ⊢
  obtain ⟨seed, hseed, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨config, hconfig, h⟩ := Option.bind_eq_some_iff.mp h
  have hF : ∀ x v, lookF ℓ' x = some v → lookF (ℓ' ++ ℓ'') x = some v :=
    fun x v hx ↦ lookF_append_of_some hx ℓ''
  rw [seed_run_append hseed ℓ'', Option.bind_some, replayU_mono hr hF, Option.bind_some, hconfig,
    Option.bind_some]
  revert h
  split
  · intro h
    obtain ⟨sp1, hsp1, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [absorb_mono hsp1 hF, Option.map_some]
  · intro h
    simp at h

end
end LeanVM.Protocol.EndToEnd.Sound

end

-- LeanVM/Protocol/EndToEnd/Sound/AvailProb.lean
section

/-!
# A fresh hit of the final proof of work is rare

Where the extractor cannot read an accepted proof's challenges off the adversary's queries, a
fresh permutation answer of the verifier hit the final proof of work (`avail_or_hit`). It passes
`17` bits of proof of work and its challenge names the final phase's first positions; at every
admissible shape those are at least `110` bits (`finalBits_all`), so a uniform answer hits with
probability at most `2^-127` (`sum_finalHit_div_le`).

The final proof of work's input is a function of the log (`grindData`) that persists as the log
grows (`grindData_append`), so a fresh query can hit it only once: the potential `Φ`, the hit
plus `2^-127` while that input is not yet logged, never rises in expectation, and starts at most
at `2^-127`. So the verifier's queries hit at most with probability `2^-127` in all
(`prEvent_logged2_hit_le`), not once per query.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The positions' bits -/

theorem firstPositions_succ (d n : ℕ) (c : E) :
    firstPositions d (n + 1) c = firstPositions d n c ++ [(eToNat c >>> (n * d)) % 2 ^ d] := by
  simp [firstPositions, List.range_succ]

/-- The first `n` positions at `depth` bits fix the challenge's low `n · depth` bits. -/
theorem mod_of_firstPositions {d : ℕ} : ∀ {n : ℕ} {c c' : E},
    firstPositions d n c = firstPositions d n c' → eToNat c % 2 ^ (n * d) = eToNat c' % 2 ^ (n * d)
  | 0, _, _, _ => by simp [Nat.mod_one]
  | n + 1, c, c', h => by
    rw [firstPositions_succ, firstPositions_succ] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    have ih := mod_of_firstPositions h1
    simp only [List.cons.injEq, and_true, Nat.shiftRight_eq_div_pow] at h2
    rw [Nat.succ_mul, pow_add, Nat.mod_mul, Nat.mod_mul, ih, h2]

theorem eToNat_lt (c : E) : eToNat c < 2 ^ 128 := by
  have h0 : kToNat (c.limb 0) < 2 ^ 64 := UInt64.toNat_lt (K.lane (c.limb 0))
  have h1 : kToNat (c.limb 1) < 2 ^ 64 := UInt64.toNat_lt (K.lane (c.limb 1))
  unfold eToNat
  generalize kToNat (c.limb 0) = a at h0
  generalize kToNat (c.limb 1) = b at h1
  have : (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 := by norm_num
  rw [this]
  nlinarith

theorem eToNat_injective : Function.Injective eToNat := by
  intro c c' h
  have hl : ∀ x : E, ∀ i : Fin 2, kToNat (x.limb i) < 2 ^ 64 := fun x i ↦
    UInt64.toNat_lt (K.lane (x.limb i))
  unfold eToNat at h
  have h0 : kToNat (c.limb 0) = kToNat (c'.limb 0) := by
    have := congrArg (· % 2 ^ 64) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hl _ _)] at this
    exact this
  have h1 : kToNat (c.limb 1) = kToNat (c'.limb 1) := by
    have := congrArg (· / 2 ^ 64) h
    simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt (hl _ _),
      zero_add] at this
    exact this
  have hk : ∀ a b : K, kToNat a = kToNat b → a = b := fun a b hab ↦ by
    have hlane : K.lane a = K.lane b := UInt64.toNat_inj.mp hab
    have ha : a = K.ofLane (K.lane a) := rfl
    have hb : b = K.ofLane (K.lane b) := rfl
    rw [ha, hb, hlane]
  rw [← ofLimbs_limb c, ← ofLimbs_limb c', hk _ _ h0, hk _ _ h1]

/-- **At most `2^(128 − n·d)` challenges name given first positions.** -/
theorem card_firstPositions_le (d n : ℕ) (hnd : n * d ≤ 128) (T : List ℕ) :
    (Finset.univ.filter fun c : E ↦ firstPositions d n c = T).card ≤ 2 ^ (128 - n * d) := by
  classical
  have hmap : ∀ c ∈ Finset.univ.filter (fun c : E ↦ firstPositions d n c = T),
      eToNat c / 2 ^ (n * d) ∈ Finset.range (2 ^ (128 - n * d)) := by
    intro c _
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      Nat.sub_add_cancel hnd]
    exact eToNat_lt c
  have hinj : Set.InjOn (fun c ↦ eToNat c / 2 ^ (n * d))
      (Finset.univ.filter (fun c : E ↦ firstPositions d n c = T) : Set E) := by
    intro c hc c' hc' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
    have hm := mod_of_firstPositions (hc.trans hc'.symm)
    apply eToNat_injective
    rw [← Nat.div_add_mod (eToNat c) (2 ^ (n * d)), ← Nat.div_add_mod (eToNat c') (2 ^ (n * d))]
    simp only at h
    rw [h, hm]
  exact (Finset.card_le_card_of_injOn _ hmap hinj).trans (Finset.card_range _).le

theorem sum_ind_eq_card {γ : Type} [Fintype γ] (p : γ → Prop) [DecidablePred p] :
    ∑ u, ind (p u) = ((Finset.univ.filter p).card : ℝ≥0∞) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : p u <;> simp [ind, h]

/-- **A uniform challenge names given first positions with probability at most `2^-(n·d)`.** -/
theorem sum_firstPositions_div_le (d n : ℕ) (hnd : n * d ≤ 128) (T : List ℕ) :
    (∑ c : E, ind (firstPositions d n c = T)) / Fintype.card E ≤ 2⁻¹ ^ (n * d) := by
  classical
  rw [sum_ind_eq_card, LeanVM.Protocol.card_E]
  have hc := card_firstPositions_le d n hnd T
  calc ((Finset.univ.filter fun c : E ↦ firstPositions d n c = T).card : ℝ≥0∞) /
        ((2 ^ 128 : ℕ) : ℝ≥0∞)
      ≤ ((2 ^ (128 - n * d) : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
        gcongr
    _ = 2⁻¹ ^ (n * d) := by
        have h128 : (2 : ℝ≥0∞) ^ 128 = 2 ^ (128 - n * d) * 2 ^ (n * d) := by
          rw [← pow_add, Nat.sub_add_cancel hnd]
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, h128, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (by simp) (by simp), mul_comm (2 ^ (128 - n * d))⁻¹, mul_assoc,
          ENNReal.inv_mul_cancel (by simp) (by simp), mul_one, ENNReal.inv_pow]

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

/-- **A uniform answer hits a proof of work** of `bits` bits and `n` positions at `d` bits with
probability at most `2^-min(bits, 64) · 2^-(n·d)`. -/
theorem sum_grindHit_div_le (bits d n : ℕ) (hnd : n * d ≤ 128) (phase : List Opening) :
    (∑ u : KeccakState, ind (GrindHit bits d n phase u)) / Fintype.card KeccakState ≤
      2⁻¹ ^ min bits 64 * 2⁻¹ ^ (n * d) := by
  have h := sum_powOk_mul_challengeOf_div_le bits
    fun c ↦ ind (firstPositions d n c = (phase.map Opening.leafIndex).take n)
  simp only [GrindHit, ind_and]
  exact h.trans (by gcongr; exact sum_firstPositions_div_le d n hnd _)

/-! ## The deployed shapes -/

/-- The final level's position bits of a shape's ladder are at least `110`. -/
def finalBitsOK (μ R : ℕ) : Bool :=
  match Whir.ladder μ R with
  | some config =>
    decide (110 ≤ min (128 / finalDepth μ 0 config) (finalCount config) * finalDepth μ 0 config)
  | none => true

/-- **Every shape passes.** -/
theorem finalBits_all : ∀ μ < 31, ∀ R < 5, finalBitsOK μ R = true := by
  decide +kernel

theorem admissible_of_ladder {μ R : ℕ} {config : List Whir.Level}
    (h : Whir.ladder μ R = some config) : Whir.Admissible μ R := by
  by_contra hn
  simp [Whir.ladder, hn] at h

/-- **The final proof of work's data has `110` to `128` position bits.** -/
theorem grindData_bits {bc : List K} {pd : Digest256} {π : Proof} {ℓ' : Log} {t : KeccakState}
    {d n : ℕ} {phase : List Opening} (h : grindData bc pd π ℓ' = some (t, d, n, phase)) :
    110 ≤ n * d ∧ n * d ≤ 128 := by
  unfold grindData at h
  obtain ⟨seed, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨config, hconfig, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨sp1, -, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, rfl, -⟩ := he
    have hadm := admissible_of_ladder hconfig
    have hok := finalBits_all r.1.2.1.1.stackLog
      (by have := hadm.2.1; unfold Whir.maxLogStack at this; omega) r.1.2.1.2
      (by have := hadm.2.2.2; omega)
    simp only [finalBitsOK, hconfig, decide_eq_true_eq] at hok
    refine ⟨hok, ?_⟩
    exact (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  · simp at h

/-- **A uniform answer hits the final proof of work after a log with probability at most
`2^-127`.** -/
theorem sum_finalHit_div_le (bc : List K) (pd : Digest256) (π : Proof) (ℓ' : Log)
    (t : KeccakState) :
    (∑ u : KeccakState, ind (FinalHit bc pd π ℓ' t u)) / Fintype.card KeccakState ≤ 2⁻¹ ^ 127 := by
  rcases hD : grindData bc pd π ℓ' with _ | ⟨t', d, n, phase⟩
  · refine (avg_le_of_le fun u ↦ ?_).trans zero_le
    refine (ind_of_not ?_).le
    rintro ⟨d, n, phase, h, -⟩
    rw [hD] at h
    cases h
  · obtain ⟨h110, h128⟩ := grindData_bits hD
    have hle : ∀ u, ind (FinalHit bc pd π ℓ' t u) ≤
        ind (GrindHit Whir.queryGrindingBits d n phase u) := fun u ↦ ind_mono fun ⟨d', n', p', h, hg⟩ ↦ by
      rw [hD] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl, rfl⟩ := h
      exact hg
    calc (∑ u, ind (FinalHit bc pd π ℓ' t u)) / Fintype.card KeccakState
        ≤ (∑ u, ind (GrindHit Whir.queryGrindingBits d n phase u)) / Fintype.card KeccakState := by
          gcongr with u
          exact hle u
      _ ≤ 2⁻¹ ^ min Whir.queryGrindingBits 64 * 2⁻¹ ^ (n * d) := sum_grindHit_div_le _ _ _ h128 _
      _ = 2⁻¹ ^ (17 + n * d) := by
          rw [show min Whir.queryGrindingBits 64 = 17 by decide, pow_add]
      _ ≤ 2⁻¹ ^ 127 := pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) (by omega)

/-! ## Once in all -/

/-- **A permutation entry at or past `k` answers a hit** of the final proof of work after the log
before it. -/
def HitPast (bc : List K) (pd : Digest256) (π : Proof) (k : ℕ) (ℓ : Log) : Prop :=
  ∃ j, k ≤ j ∧ ∃ (hj : j < ℓ.length) (t u : KeccakState), ℓ[j] = .inr (t, u) ∧
    FinalHit bc pd π (ℓ.take j) t u

/-- The final proof of work's input is not a logged input yet. -/
def Pending (bc : List K) (pd : Digest256) (π : Proof) (ℓ : Log) : Prop :=
  ¬ ∃ D, grindData bc pd π ℓ = some D ∧ D.1 ∈ fIns ℓ

theorem hitPast_append {bc : List K} {pd : Digest256} {π : Proof} {k : ℕ} {ℓ : Log} {e : Entry}
    (h : HitPast bc pd π k (ℓ ++ [e])) :
    HitPast bc pd π k ℓ ∨ ∃ t u, e = .inr (t, u) ∧ FinalHit bc pd π ℓ t u := by
  obtain ⟨j, hkj, hj, t, u, hej, hhit⟩ := h
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
  · left
    refine ⟨j, hkj, hlt, t, u, ?_, ?_⟩
    · rwa [List.getElem_append_left hlt] at hej
    · rwa [List.take_append_of_le_length hlt.le] at hhit
  · right
    refine ⟨t, u, ?_, ?_⟩
    · rwa [List.getElem_append_right (le_refl _), List.getElem_singleton] at hej
    · rwa [List.take_left] at hhit

theorem fIns_append (ℓ : Log) (e : Entry) : fIns ℓ ⊆ fIns (ℓ ++ [e]) := by
  intro x hx
  simp only [fIns, List.mem_map] at hx ⊢
  obtain ⟨p, hp, rfl⟩ := hx
  exact ⟨p, mem_rightOf.mpr (List.mem_append_left _ (mem_rightOf.mp hp)), rfl⟩

theorem pending_of_append {bc : List K} {pd : Digest256} {π : Proof} {ℓ : Log} {e : Entry}
    (h : Pending bc pd π (ℓ ++ [e])) : Pending bc pd π ℓ := by
  rintro ⟨D, hD, hin⟩
  exact h ⟨D, grindData_append hD [e], fIns_append ℓ e hin⟩

/-- **The verifier's queries hit the final proof of work with probability at most `2^-127`**: in
the logged experiment, the probability that the verifier's log does not extend the adversary's,
or that a permutation entry past the adversary's log answers a hit, is at most `2^-127`. -/
theorem prEvent_logged2_hit_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (bc : α → List K) (pd : α → Digest256) (π : α → Proof) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      HitPast (bc w.1.1) (pd w.1.1) (π w.1.1) w.1.2.length w.2.2] ≤ 2⁻¹ ^ 127 := by
  unfold logged2
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  set B := bc p.1
  set P := pd p.1
  set Q := π p.1
  let Φ : Log → ℝ≥0∞ := fun ℓ ↦
    ind (HitPast B P Q p.2.length ℓ) + 2⁻¹ ^ 127 * ind (Pending B P Q ℓ)
  have hΦ : LogFreshStepBound Φ 0 := by
    rw [logFreshStepBound_iff]
    refine ⟨fun ℓ x _ ↦ ?_, fun ℓ s hs ↦ ?_⟩
    · rw [add_zero]
      refine avg_le_of_le fun u ↦ add_le_add (ind_mono fun h ↦ ?_) ?_
      · rcases hitPast_append h with h | ⟨t, u', he, -⟩
        · exact h
        · cases he
      · gcongr
        exact ind_mono pending_of_append
    · rw [add_zero]
      by_cases hg : ∃ D, grindData B P Q ℓ = some D ∧ D.1 = s
      · obtain ⟨D, hD, hDs⟩ := hg
        have hpend : Pending B P Q ℓ := by
          rintro ⟨D', hD', hin⟩
          rw [hD] at hD'
          cases hD'
          rw [hDs] at hin
          exact hs hin
        have hstep : ∀ u, Φ (ℓ ++ [.inr (s, u)]) ≤
            (ind (FinalHit B P Q ℓ s u) + ind (HitPast B P Q p.2.length ℓ)) := fun u ↦ by
          have hnp : ¬ Pending B P Q (ℓ ++ [.inr (s, u)]) := fun h ↦ h ⟨D,
            grindData_append hD _, by
              rw [hDs]
              simp only [fIns, rightOf_append, List.map_append, List.mem_append]
              right
              simp [rightOf]⟩
          simp only [Φ, ind_of_not hnp, mul_zero, add_zero]
          refine (ind_mono fun h ↦ ?_).trans (ind_or_le _ _)
          rcases hitPast_append h with h | ⟨t, u', he, hh⟩
          · exact Or.inr h
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact Or.inl hh
        calc (∑ u, Φ (ℓ ++ [.inr (s, u)])) / Fintype.card KeccakState
            ≤ (∑ u, (ind (FinalHit B P Q ℓ s u) + ind (HitPast B P Q p.2.length ℓ))) /
                Fintype.card KeccakState := by
              gcongr with u
              exact hstep u
          _ = (∑ u, ind (FinalHit B P Q ℓ s u)) / Fintype.card KeccakState +
                ind (HitPast B P Q p.2.length ℓ) := avg_add_const _ _
          _ ≤ 2⁻¹ ^ 127 + ind (HitPast B P Q p.2.length ℓ) := by
              gcongr
              exact sum_finalHit_div_le B P Q ℓ s
          _ = Φ ℓ := by simp only [Φ, ind_of hpend, mul_one, add_comm]
      · refine avg_le_of_le fun u ↦ add_le_add (ind_mono fun h ↦ ?_) ?_
        · rcases hitPast_append h with h | ⟨t, u', he, hh⟩
          · exact h
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨d, n, phase, hD, -⟩ := hh
            exact absurd ⟨_, hD, rfl⟩ hg
        · gcongr
          exact ind_mono pending_of_append
  dsimp only
  refine (prEvent_run_loggedRO_le_of_freshStepBound hΦ (V p.1) QV (hV p.1) p.2
    (fun _ ℓ ↦ ¬ p.2 <+: ℓ ∨ HitPast B P Q p.2.length ℓ) ?_).trans ?_
  · intro z hz hev
    have hpre := (simulateQ_look_of_mem_support _ p.2 z hz).1
    rcases hev with hn | hr
    · exact absurd hpre hn
    · exact (ind_of hr).ge.trans le_self_add
  · have h0 : ¬ HitPast B P Q p.2.length p.2 := fun ⟨j, hkj, hj, _⟩ ↦ by omega
    simp only [Φ, ind_of_not h0, zero_add, mul_zero, add_zero]
    exact mul_le_of_le_one_right' (ind_le_one _)

/-! ## The levels' roots -/

/-- At most this many roots in a run of the verifier: every commitment costs two quarters. -/
def rootCap : ℕ := leanVmCost / 2

/-- **A run's commitments are at most half its cost.** -/
theorem commits_length_le_of_costs {α : Type} {height : ℕ} :
    ∀ {p : VerifierProgram α} {n : ℕ} {Q : α → Prop} {l : List Ev} {q : VerifierProgram α},
      VerifierProgram.Costs height p n Q → p.after l = some q → 2 * (commits l).length ≤ n
  | _, _, _, [], _, _, _ => by simp [commits]
  | .ret _, _, _, _ :: _, _, _, ha => by simp [VerifierProgram.after] at ha
  | .fail, _, _, _ :: _, _, _, ha => by simp [VerifierProgram.after] at ha
  | .read k, n, _, e :: es, _, hc, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    have := commits_length_le_of_costs (hc.2 _) ha
    simp only [commits]
    omega
  | .sample k, n, _, e :: es, _, hc, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    have := commits_length_le_of_costs (hc.2 _) ha
    simp only [commits]
    omega
  | .grind b k, n, _, e :: es, _, hc, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    split at ha
    · have := commits_length_le_of_costs hc.2 ha
      simp only [commits]
      omega
    · simp at ha
  | .commit ht w k, n, _, e :: es, _, hc, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    split at ha
    · have := commits_length_le_of_costs hc.2.2 ha
      have h2 := hc.2.1
      simp only [commits, List.length_cons]
      omega
    · simp at ha
  | .query i ps k, n, _, e :: es, _, hc, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    have := commits_length_le_of_costs (hc.2 _) ha
    simp only [commits]
    omega

/-- **The roots the cut verifier's replay reads** on the log `ℓ₀`'s answers, at most `rootCap`. -/
def replayRoots (bc : List K) (pd : Digest256) (π : Proof) (ℓ₀ : Log) : List Digest256 :=
  (((leanVmSeed bc pd).run (lookH ℓ₀) (lookF ℓ₀)).bind fun seed ↦
    (replayU (lookF ℓ₀) (leanVmProgramCut bc pd) (startState π seed)).map fun r ↦
      (r.2.roots.map (·.1)).take rootCap).getD []

theorem length_replayRoots_le (bc : List K) (pd : Digest256) (π : Proof) (ℓ₀ : Log) :
    (replayRoots bc pd π ℓ₀).length ≤ rootCap := by
  unfold replayRoots
  rcases (leanVmSeed bc pd).run (lookH ℓ₀) (lookF ℓ₀) with _ | seed
  · simp
  · rcases h : replayU (lookF ℓ₀) (leanVmProgramCut bc pd) (startState π seed) with _ | r
    · simp [h]
    · simp [h]

/-- A hash entry past the adversary's log answers one of the replay's roots. -/
def RootsAnswered (bc : List K) (pd : Digest256) (π : Proof) (ℓ₀ ℓ : Log) : Prop :=
  ∃ r ∈ replayRoots bc pd π ℓ₀, ∃ x, .inl (x, r) ∈ ℓ.drop ℓ₀.length

/-- **The verifier rarely answers a root afresh**: the probability that a fresh hash answer of
the verifier, past the adversary's log, is one of the roots the cut verifier's replay reads on the
adversary's answers is at most `rootCap · 2^-256` per verifier query. -/
theorem prEvent_logged2_roots_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (bc : α → List K) (pd : α → Digest256) (π : α → Proof) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      RootsAnswered (bc w.1.1) (pd w.1.1) (π w.1.1) w.1.2 w.2.2] ≤
      QV * (rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  unfold logged2
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  set R := replayRoots (bc p.1) (pd p.1) (π p.1) p.2 with hRdef
  have hR : R.length ≤ rootCap := length_replayRoots_le _ _ _ _
  let Φ : Log → ℝ≥0∞ := fun ℓ ↦ ind (∃ r ∈ R, ∃ x, .inl (x, r) ∈ ℓ.drop p.2.length)
  have hdrop : ∀ (ℓ : Log) (e : Entry), (ℓ ++ [e]).drop p.2.length ⊆ ℓ.drop p.2.length ++ [e] := by
    intro ℓ e x hx
    rw [List.drop_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_of_mem_drop hx)
  have hsum : ∑ u : Digest256, ind (u ∈ R) ≤ rootCap := by
    calc ∑ u : Digest256, ind (u ∈ R) ≤ ∑ u : Digest256, (R.map fun r ↦ ind (u = r)).sum := by
          gcongr with u
          exact (ind_mono fun h ↦ ⟨u, h, rfl⟩).trans (ind_exists_le R fun r ↦ u = r)
      _ = (R.map fun r ↦ ∑ u : Digest256, ind (u = r)).sum := sum_list_sum_comm R fun r u ↦ ind (u = r)
      _ ≤ R.length * 1 := list_sum_le _ _ _ fun r _ ↦
          sum_ind_le_one fun a b ha hb ↦ ha.trans hb.symm
      _ ≤ rootCap := by rw [mul_one]; exact_mod_cast hR
  have hΦ : LogFreshStepBound Φ (rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
    rw [logFreshStepBound_iff]
    refine ⟨fun ℓ t _ ↦ ?_, fun ℓ t _ ↦ ?_⟩
    · have hstep : ∀ u, Φ (ℓ ++ [.inl (t, u)]) ≤ ind (u ∈ R) + Φ ℓ := fun u ↦ by
        refine (ind_mono ?_).trans ((ind_or_le _ _).trans (le_of_eq (add_comm _ _)))
        rintro ⟨r, hr, x, hx⟩
        rcases List.mem_append.mp (hdrop ℓ _ hx) with hx | hx
        · exact Or.inl ⟨r, hr, x, hx⟩
        · rw [List.mem_singleton] at hx
          cases hx
          exact Or.inr hr
      calc (∑ u, Φ (ℓ ++ [.inl (t, u)])) / Fintype.card Digest256
          ≤ (∑ u, (ind (u ∈ R) + Φ ℓ)) / Fintype.card Digest256 := by
            gcongr with u
            exact hstep u
        _ = (∑ u, ind (u ∈ R)) / Fintype.card Digest256 + Φ ℓ := avg_add_const _ _
        _ ≤ rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹ + Φ ℓ := by
            gcongr
            rw [card_digest, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
            gcongr
        _ = Φ ℓ + rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹ := add_comm _ _
    · have hstep : ∀ u, Φ (ℓ ++ [.inr (t, u)]) ≤ Φ ℓ := fun u ↦ by
        refine ind_mono ?_
        rintro ⟨r, hr, x, hx⟩
        rcases List.mem_append.mp (hdrop ℓ _ hx) with hx | hx
        · exact ⟨r, hr, x, hx⟩
        · simp at hx
      exact (avg_le_of_le hstep).trans le_self_add
  dsimp only
  refine (prEvent_run_loggedRO_le_of_freshStepBound hΦ (V p.1) QV (hV p.1) p.2
    (fun _ ℓ ↦ ¬ p.2 <+: ℓ ∨ RootsAnswered (bc p.1) (pd p.1) (π p.1) p.2 ℓ) ?_).trans ?_
  · intro z hz hev
    have hpre := (simulateQ_look_of_mem_support _ p.2 z hz).1
    rcases hev with hn | hr
    · exact absurd hpre hn
    · exact (ind_of hr).ge
  · simp [Φ, ind]

end
end LeanVM.Protocol.EndToEnd.Sound

end

-- LeanVM/Protocol/EndToEnd/Sound/AgreementExtractor.lean
section

/-!
# The agreement-set extractor

`extractAS D prog input H F π`, from the adversary's answers `H`, `F` and its proof `π`:

1. the seed, on `ℓ₀`'s answers;
2. the cut verifier's replay (`replayU` on `leanVmProgramCut`), which returns the announced layout
   and rate and the opening's trace, at a state holding the roots read;
3. every root's word, inverted through `ℓ₀`'s hash answers (`Extraction.committedWord`);
4. the descent from the final polynomial (`descendTrace`), each round's near tuple decoded by `D`
   on the agreement set;
5. the stack whose blocks are level 0's tuple's low parts (`tupleStack`), run as the list
   decoder's candidates are (`candidateExecution`).

`extractAS_valid`: without failure, on an accepted proof whose extracted history is a good run,
when `ℓ₀`'s answers cover the seed and the cut verifier's permutations (`Avail`) and no hash
entry past `ℓ₀` answers a root the replay reads (`RootsAnswered`), the extractor returns a valid
execution. The replay is the extracted run's (`replayU_cut`), the words the history's
(`committedWord_eq`), and the descent of a good trace ends on a stack that is not bad
(`descend_good`), whose execution is valid (`Halting.candidateExecution_of_extracted`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open Polynomial

@[expose] public section

/-! ## Level 0's stack -/

/-- **The stack of a level-0 tuple**: block `u` is the `K`-limb of lane `u`'s low part. -/
noncomputable def tupleStack {μ : ℕ} (hμ : laneBits ≤ μ) (U : (Fin laneBits → Bool) → E[X]) :
    Column μ :=
  stackOf hμ fun u x ↦ (lowMsg (μ - laneBits) (U ((bitsEquiv laneBits).symm u)) x).limb 0

/-- A stack whose blocks are a tuple's low parts is the tuple's stack. -/
theorem tupleStack_eq {μ : ℕ} (hμ : laneBits ≤ μ) {U : (Fin laneBits → Bool) → E[X]}
    {q : Column μ} (h : ∀ u, lowMsg (μ - laneBits) (U u) = blockOf q (bitsEquiv laneBits u)) :
    tupleStack hμ U = q := by
  refine eq_of_blockOf_eq hμ fun u ↦ ?_
  rw [tupleStack, blockOf_stackOf]
  funext x
  have hx := congrFun (h ((bitsEquiv laneBits).symm u)) x
  rw [Equiv.apply_symm_apply] at hx
  rw [hx]
  simp [EndToEnd.blockOf, limb_ofK]

/-- **The descent of a good trace ends on a good stack** at the deployed parameters: the
descent returns a tuple of level 0, and its stack is not bad. -/
theorem descend_good {μ R : ℕ} (h : Whir.Admissible μ R) (D : NearDecoder)
    (Bad : Column μ → Prop) (tr : WhirTrace) (cs : List (ℕ × ℕ × Word))
    (hg : traceGood (codesOf μ R) 0 (lvl0Pred μ Bad) tr cs) :
    ∃ m T, descendTrace D (codesOf μ R) cs tr 0 = some ⟨m, T⟩ ∧
      ∃ (hm : m = laneBits) (hμ : laneBits ≤ μ), ¬ Bad (tupleStack hμ (hm ▸ T)) := by
  obtain ⟨level, rest, F⟩ := level0Facts (shapeOK_of_admissible h)
  obtain ⟨T, hd, hT, -⟩ := descendTrace_of_traceGood D (codesOf μ R) cs
    (fun i j h1 h2 ↦ codesOf_thr h i j h1 h2) tr 0 _ hg
  refine ⟨_, T, hd, ?_⟩
  simp only [lvl0Pred] at hT
  push Not at hT
  obtain ⟨hm, q, hq, hb⟩ := hT
  exact ⟨hm, F.hμ, by rwa [tupleStack_eq F.hμ hq]⟩

/-! ## The extractor -/

/-- **The agreement-set extractor**, over the near-tuple decoder `D`: from the adversary's
Keccak-256 and Keccak-f answers `H`, `F` and the proof `π`, the seed and the cut verifier's replay
on them, the roots' words through `H`, the descent of the replay's trace, and the run of level 0's
stack. -/
noncomputable def extractAS (D : NearDecoder) (prog : LeanIsaProgram) (input : PublicInput)
    (H : Bytes → Option Digest256) (keys : List Bytes) (F : KeccakState → Option KeccakState)
    (π : Proof) : Option (Execution prog) :=
  ((leanVmSeed (bytecodeWords prog) (publicInputDigest input)).run H F).bind fun seed ↦
  (replayU F (leanVmProgramCut (bytecodeWords prog) (publicInputDigest input))
    (startState π seed)).bind fun r ↦
  if hμ : laneBits ≤ r.1.2.1.1.stackLog then
    if 2 ^ (r.1.2.1.1.stackLog - laneBits) ≤ (codesOf r.1.2.1.1.stackLog r.1.2.1.2 0).n then
      (descendTrace D (codesOf r.1.2.1.1.stackLog r.1.2.1.2)
        (r.2.roots.map fun x ↦ (x.2.1, x.2.2, Extraction.committedWordC H keys x.1 x.2.1 x.2.2))
        r.1.2.2 0).bind fun T ↦
      if hm : T.1 = laneBits then
        Extraction.candidateExecution prog input r.1.2.1.1 (tupleStack hμ (hm ▸ T.2)).values
      else none
    else none
  else none

/-- **The extraction does not depend on which covering keys it is given.** -/
theorem extractAS_keys_congr (D : NearDecoder) (prog : LeanIsaProgram) (input : PublicInput)
    {H : Bytes → Option Digest256} {keys keys' : List Bytes}
    (hc : Extraction.MerkleProofs.KeysCover H keys) (hc' : Extraction.MerkleProofs.KeysCover H keys')
    (F : KeccakState → Option KeccakState) (π : Proof) :
    extractAS D prog input H keys F π = extractAS D prog input H keys' F π := by
  simp only [extractAS, Extraction.committedWordC,
    Extraction.ExtractProofs.committedLeaves_keys_congr hc hc']

/-- The candidate execution of a stack read on equal variables is the stack's. -/
theorem candidateExecution_cast {prog : LeanIsaProgram} {input : PublicInput} {L : Verifier.Layout}
    {a b : ℕ} (h : a = b) (q : Column a) :
    Extraction.candidateExecution prog input L (castColumn h q).values =
      Extraction.candidateExecution prog input L q.values := by
  subst h
  rfl

variable {X : Type} {σs : Seeds X}

/-- **The extractor returns a valid execution**: without failure, on an accepted proof whose
extracted history is a good run, when the adversary's answers cover the seed and the cut
verifier's permutations and no hash entry past its log answers a root the replay reads. -/
theorem extractAS_valid (D : NearDecoder) {ℓ ℓ₀ : Log} {prog : LeanIsaProgram}
    {input : PublicInput} {π : Proof} (hf : ¬ Fail σs ℓ) (hpre : ℓ₀ <+: ℓ)
    (hv : Rom.verify (lookH ℓ) (lookF ℓ)
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π = some true)
    (hG : stmtG openingIface prog input (extractedHistory (lookH ℓ) (lookF ℓ)
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π))
    (hav : ∀ seed, (leanVmSeed (bytecodeWords prog) (publicInputDigest input)).run
      (lookH ℓ) (lookF ℓ) = some seed →
      Avail (bytecodeWords prog) (publicInputDigest input) π ℓ ℓ₀.length seed)
    (hroots : ¬ RootsAnswered (bytecodeWords prog) (publicInputDigest input) π ℓ₀ ℓ)
    {keys : List Bytes} (hkeys : Extraction.MerkleProofs.KeysCover (lookH ℓ₀) keys) :
    ∃ t, extractAS D prog input (lookH ℓ₀) keys (lookF ℓ₀) π = some t ∧
      ValidExecution prog input t := by
  have hℓ₀ : ℓ₀ = ℓ.take ℓ₀.length := List.prefix_iff_eq_take.mp hpre
  have hinj : Extraction.MerkleProofs.AnswersInj (lookH ℓ₀) := by
    rw [hℓ₀]; exact answersInj_lookH (not_fail_take hf _)
  obtain ⟨seed, s, hseed, hx⟩ := xrun_of_verify hv
  obtain ⟨hseedk, hink⟩ := hav seed hseed
  rw [← hℓ₀] at hseedk hink
  obtain ⟨d, hxg⟩ := xrun_leanVmProgramG hx
  obtain ⟨s₁, h₁, -, hrep, hcomm, -⟩ := replayU_cut (F' := lookF ℓ₀) hxg (by rfl) hink
  have hrep' : replayU (lookF ℓ₀) (leanVmProgramCut (bytecodeWords prog) (publicInputDigest input))
      (startState π seed) = some ((true, d), s₁) := hrep
  -- The good run's data.
  obtain ⟨l, hl, hafter, -⟩ := xrun_after _ _ _ _ _ hxg
  rw [List.nil_append] at hl
  obtain ⟨hadm, hT⟩ := hG d (by rw [hl]; exact hafter)
  obtain ⟨hlay, hs, hwadm⟩ := hadm.choose_spec
  set s0 := hadm.choose
  -- At most `rootCap` roots.
  have hlen : s₁.roots.length ≤ rootCap := by
    have h2 := commits_length_le_of_costs
      (costLE_leanVmProgram (bytecodeWords prog) (publicInputDigest input))
      (after_extractedHistory (lookH ℓ) (lookF ℓ) hv).1
    rw [hcomm, List.length_map] at h2
    unfold rootCap
    omega
  have hRR : replayRoots (bytecodeWords prog) (publicInputDigest input) π ℓ₀ =
      s₁.roots.map (·.1) := by
    simp only [replayRoots, hseedk, Option.bind_some, hrep', Option.map_some, Option.getD_some]
    exact List.take_of_length_le (by rw [List.length_map]; exact hlen)
  -- The words are the history's.
  have hcs : commits (extractedHistory (lookH ℓ) (lookF ℓ)
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π) =
      s₁.roots.map fun x ↦ (x.2.1, x.2.2, Extraction.committedWordC (lookH ℓ₀) keys x.1 x.2.1 x.2.2) := by
    rw [hcomm]
    refine List.map_congr_left fun x hx ↦ ?_
    have hr : ∀ y, Sum.inl (y, x.1) ∉ ℓ.drop ℓ₀.length := fun y hy ↦
      hroots ⟨x.1, by rw [hRR]; exact List.mem_map_of_mem hx, y, hy⟩
    rw [Extraction.MerkleProofs.committedWordC_eq hinj hkeys, hℓ₀,
      committedWord_eq hf hr x.2.1 x.2.2]
  rw [hcs] at hT
  -- The descent.
  have hwadm' : Whir.Admissible (μs prog s0) d.1.2 := by rw [μs, ← hlay]; exact hwadm
  have hT' : traceGood (codesOf (μs prog s0) d.1.2) 0 (lvl0Pred (μs prog s0) (badOf prog input s0))
      d.2 (s₁.roots.map fun x ↦
        (x.2.1, x.2.2, Extraction.committedWordC (lookH ℓ₀) keys x.1 x.2.1 x.2.2)) := hT
  obtain ⟨m, T, hdesc, hm, hμ, hnb⟩ := descend_good hwadm' D _ d.2 _ hT'
  have hM : M3Holds (leanIsaInstance prog s0) input (toI prog s0 (tupleStack hμ (hm ▸ T))) :=
    not_not.mp hnb
  obtain ⟨t, hct, hvt⟩ := Halting.candidateExecution_of_extracted hs hM
  refine ⟨t, ?_, hvt⟩
  rw [toI, candidateExecution_cast] at hct
  have hn : 2 ^ (μs prog s0 - laneBits) ≤ (codesOf (μs prog s0) d.1.2 0).n := by
    obtain ⟨level, rest, F⟩ := level0Facts (shapeOK_of_admissible hwadm')
    rw [LevelCode.n, F.hκ₀]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  simp only [μs] at hdesc hμ hn
  simp only [extractAS, hseedk, Option.bind_some, hrep']
  rw [hlay, dite_eq_left hμ, ite_eq_left hn, hdesc, Option.bind_some, dite_eq_left hm]
  exact hct

end
end LeanVM.Protocol.EndToEnd.Sound

end
