/-
  Snark.Compiler.FiatShamir.Rom.Hit

  The two events where the extractor of a cut may fail on an accepted proof without failure of the
  log: a fresh hit of the final query, `δ` once in all, and a fresh hash answer of the verifier
  that is a root the cut's replay reads, at most `cap · 2^-256` per verifier query.
-/

module

public import Snark.Compiler.FiatShamir.Rom.Avail
import Snark.FiatShamir.Compile.Rom.Step

/-!
# The fresh hit and the fresh roots

**The hit.** Where the extractor cannot read an accepted proof's challenges off the adversary's
queries, a fresh permutation answer of the verifier hit the final query (`avail_or_hit`): its
lane `2` passes the proof of work of `bits` bits and its challenge's `pos` is a prefix of given
leaf indices, with probability at most `2^-min(bits, 64)` times the probability that a uniform
challenge's `pos` is a prefix of them (`sum_powOk_mul_challengeOf_div_le`), at most `δ`
(`FinalQuery`; `sum_finalHit_div_le`). The final proof of work's input is a function of the log
(`grindData`) that persists as the log grows (`grindData_append`), so a fresh query can hit it
only once: the potential, the hit plus `δ` while that input is not yet logged, never rises in
expectation and starts at most at `δ`. So the verifier's queries hit with probability at most `δ`
in all (`prEvent_logged2_hit_le`).

**The roots.** The replay of the cut on the adversary's answers reads at most `cap` roots
(`replayRoots`); a fresh hash answer is one of them with probability at most `cap · 2^-256`, so
the verifier's fresh hash answers are with probability at most `QV · cap · 2^-256`
(`prEvent_logged2_roots_le`).
-/

namespace LeanVM.Protocol.Compiler

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## A uniform answer rarely hits -/

theorem sum_ind_eq_card {γ : Type} [Fintype γ] (p : γ → Prop) {_ : DecidablePred p} :
    ∑ u, ind (p u) = ((Finset.univ.filter p).card : ℝ≥0∞) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : p u <;> simp [ind, h]

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

/-- **A uniform answer hits a final query of error `δ` with probability at most `δ`.** -/
theorem sum_finalHit_le (δ : ℝ≥0∞) (t : VerifierProgram Unit) (L : List ℕ) :
    (∑ u : KeccakState, ind (finalHit δ t L u)) / Fintype.card KeccakState ≤ δ := by
  by_cases hQ : FinalQuery δ t
  · obtain ⟨-, -, hbound⟩ := hQ.choose_spec.choose_spec.choose_spec
    have hle : ∀ u, ind (finalHit δ t L u) ≤
        ind (powOk hQ.choose (Keccak.lane u 2) = true) *
          ind (hQ.choose_spec.choose (challengeOf u) <+: L) := fun u ↦ by
      rw [← ind_and]
      exact ind_mono fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩
    calc (∑ u : KeccakState, ind (finalHit δ t L u)) / Fintype.card KeccakState
        ≤ (∑ u : KeccakState, ind (powOk hQ.choose (Keccak.lane u 2) = true) *
            ind (hQ.choose_spec.choose (challengeOf u) <+: L)) / Fintype.card KeccakState := by
          gcongr with u
          exact hle u
      _ ≤ 2⁻¹ ^ min hQ.choose 64 *
            ((∑ c : E, ind (hQ.choose_spec.choose c <+: L)) / Fintype.card E) :=
          sum_powOk_mul_challengeOf_div_le hQ.choose
            fun c ↦ ind (hQ.choose_spec.choose c <+: L)
      _ ≤ δ := by
          have hb := hbound L
          rw [← sum_ind_eq_card] at hb
          exact hb
  · refine (avg_le_of_le fun u ↦ ?_).trans zero_le
    exact (ind_of_not fun ⟨hq, _⟩ ↦ hQ hq).le

variable {X : Type} (σ : Seeding X) {D : Type}
  (cut : X → VerifierProgram (D × VerifierProgram Unit)) (δ : ℝ≥0∞)

/-- **A uniform answer hits the final query after a log with probability at most `δ`.** -/
theorem sum_FinalHit_div_le (x : X) (π : Proof) (ℓ' : Log) (t : KeccakState) :
    (∑ u : KeccakState, ind (FinalHit σ cut δ x π ℓ' t u)) / Fintype.card KeccakState ≤ δ := by
  rcases hD : grindData σ cut x π ℓ' with _ | ⟨t', q, phase⟩
  · refine (avg_le_of_le fun u ↦ ?_).trans zero_le
    refine (ind_of_not ?_).le
    rintro ⟨q, phase, h, -⟩
    rw [hD] at h
    cases h
  · refine le_trans ?_ (sum_finalHit_le δ q (phase.map Opening.leafIndex))
    gcongr with u
    refine ind_mono fun ⟨q', p', h, hh⟩ ↦ ?_
    rw [hD] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact hh

/-! ## Once in all -/

/-- The final proof of work's input is not a logged input yet. -/
def Pending (x : X) (π : Proof) (ℓ : Log) : Prop :=
  ¬ ∃ Dt, grindData σ cut x π ℓ = some Dt ∧ Dt.1 ∈ fIns ℓ

theorem hitPast_append {x : X} {π : Proof} {k : ℕ} {ℓ : Log} {e : Entry}
    (h : HitPast σ cut δ x π k (ℓ ++ [e])) :
    HitPast σ cut δ x π k ℓ ∨ ∃ t u, e = .inr (t, u) ∧ FinalHit σ cut δ x π ℓ t u := by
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
  intro y hy
  simp only [fIns, List.mem_map] at hy ⊢
  obtain ⟨p, hp, rfl⟩ := hy
  exact ⟨p, mem_rightOf.mpr (List.mem_append_left _ (mem_rightOf.mp hp)), rfl⟩

theorem pending_of_append {x : X} {π : Proof} {ℓ : Log} {e : Entry}
    (h : Pending σ cut x π (ℓ ++ [e])) : Pending σ cut x π ℓ := by
  rintro ⟨Dt, hD, hin⟩
  exact h ⟨Dt, grindData_append σ cut hD [e], fIns_append ℓ e hin⟩

/-- **The verifier's queries hit the final query with probability at most `δ`**: in the logged
experiment, the probability that the verifier's log does not extend the adversary's, or that a
permutation entry past the adversary's log answers a hit, is at most `δ`. -/
theorem prEvent_logged2_hit_le (B : OracleComp KeccakCalls (X × Proof))
    (V : X × Proof → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV) :
    Pr{let w ← logged2 B V}[¬ w.1.2 <+: w.2.2 ∨
      HitPast σ cut δ w.1.1.1 w.1.1.2 w.1.2.length w.2.2] ≤ δ := by
  unfold logged2
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  set x := p.1.1
  set π := p.1.2
  let Φ : Log → ℝ≥0∞ := fun ℓ ↦
    ind (HitPast σ cut δ x π p.2.length ℓ) + δ * ind (Pending σ cut x π ℓ)
  have hΦ : LogFreshStepBound Φ 0 := by
    rw [logFreshStepBound_iff]
    refine ⟨fun ℓ y _ ↦ ?_, fun ℓ s hs ↦ ?_⟩
    · rw [add_zero]
      refine avg_le_of_le fun u ↦ add_le_add (ind_mono fun h ↦ ?_) ?_
      · rcases hitPast_append σ cut δ h with h | ⟨t, u', he, -⟩
        · exact h
        · cases he
      · gcongr
        exact ind_mono (pending_of_append σ cut)
    · rw [add_zero]
      by_cases hg : ∃ Dt, grindData σ cut x π ℓ = some Dt ∧ Dt.1 = s
      · obtain ⟨Dt, hD, hDs⟩ := hg
        have hpend : Pending σ cut x π ℓ := by
          rintro ⟨D', hD', hin⟩
          rw [hD] at hD'
          cases hD'
          rw [hDs] at hin
          exact hs hin
        have hstep : ∀ u, Φ (ℓ ++ [.inr (s, u)]) ≤
            (ind (FinalHit σ cut δ x π ℓ s u) + ind (HitPast σ cut δ x π p.2.length ℓ)) :=
          fun u ↦ by
          have hnp : ¬ Pending σ cut x π (ℓ ++ [.inr (s, u)]) := fun h ↦ h ⟨Dt,
            grindData_append σ cut hD _, by
              rw [hDs]
              simp only [fIns, rightOf_append, List.map_append, List.mem_append]
              right
              simp [rightOf]⟩
          simp only [Φ, ind_of_not hnp, mul_zero, add_zero]
          refine (ind_mono fun h ↦ ?_).trans (ind_or_le _ _)
          rcases hitPast_append σ cut δ h with h | ⟨t, u', he, hh⟩
          · exact Or.inr h
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact Or.inl hh
        calc (∑ u, Φ (ℓ ++ [.inr (s, u)])) / Fintype.card KeccakState
            ≤ (∑ u, (ind (FinalHit σ cut δ x π ℓ s u) +
                ind (HitPast σ cut δ x π p.2.length ℓ))) / Fintype.card KeccakState := by
              gcongr with u
              exact hstep u
          _ = (∑ u, ind (FinalHit σ cut δ x π ℓ s u)) / Fintype.card KeccakState +
                ind (HitPast σ cut δ x π p.2.length ℓ) := Compile.Rom.avg_add_const _ _
          _ ≤ δ + ind (HitPast σ cut δ x π p.2.length ℓ) := by
              gcongr
              exact sum_FinalHit_div_le σ cut δ x π ℓ s
          _ = Φ ℓ := by simp only [Φ, ind_of hpend, mul_one, add_comm]
      · refine avg_le_of_le fun u ↦ add_le_add (ind_mono fun h ↦ ?_) ?_
        · rcases hitPast_append σ cut δ h with h | ⟨t, u', he, hh⟩
          · exact h
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨q, phase, hD, -⟩ := hh
            exact absurd ⟨_, hD, rfl⟩ hg
        · gcongr
          exact ind_mono (pending_of_append σ cut)
  dsimp only
  refine (prEvent_run_loggedRO_le_of_freshStepBound hΦ (V p.1) QV (hV p.1) p.2
    (fun _ ℓ ↦ ¬ p.2 <+: ℓ ∨ HitPast σ cut δ x π p.2.length ℓ) ?_).trans ?_
  · intro z hz hev
    have hpre := (simulateQ_look_of_mem_support _ p.2 z hz).1
    rcases hev with hn | hr
    · exact absurd hpre hn
    · exact (ind_of hr).ge.trans le_self_add
  · have h0 : ¬ HitPast σ cut δ x π p.2.length p.2 := fun ⟨j, hkj, hj, _⟩ ↦ by omega
    simp only [Φ, ind_of_not h0, zero_add, mul_zero, add_zero]
    exact mul_le_of_le_one_right' (ind_le_one _)

/-! ## The roots -/

/-- **The roots the cut's replay reads** on the log `ℓ₀`'s answers, at most `cap`. -/
def replayRoots (cap : ℕ) (x : X) (π : Proof) (ℓ₀ : Log) : List Digest256 :=
  (((σ.toSeed x).run (lookH ℓ₀) (lookF ℓ₀)).bind fun seed ↦
    (replayU (lookF ℓ₀) (cut x) (startState π seed)).map fun r ↦
      (r.2.roots.map (·.1)).take cap).getD []

theorem length_replayRoots_le (cap : ℕ) (x : X) (π : Proof) (ℓ₀ : Log) :
    (replayRoots σ cut cap x π ℓ₀).length ≤ cap := by
  unfold replayRoots
  rcases (σ.toSeed x).run (lookH ℓ₀) (lookF ℓ₀) with _ | seed
  · simp
  · rcases h : replayU (lookF ℓ₀) (cut x) (startState π seed) with _ | r
    · simp [h]
    · simp [h]

/-- A hash entry past the adversary's log answers one of the replay's roots. -/
def RootsAnswered (cap : ℕ) (x : X) (π : Proof) (ℓ₀ ℓ : Log) : Prop :=
  ∃ r ∈ replayRoots σ cut cap x π ℓ₀, ∃ y, .inl (y, r) ∈ ℓ.drop ℓ₀.length

/-- **The verifier rarely answers a root afresh**: the probability that a fresh hash answer of
the verifier, past the adversary's log, is one of the at most `cap` roots the cut's replay reads
on the adversary's answers is at most `cap · 2^-256` per verifier query. -/
theorem prEvent_logged2_roots_le (cap : ℕ) (B : OracleComp KeccakCalls (X × Proof))
    (V : X × Proof → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV) :
    Pr{let w ← logged2 B V}[¬ w.1.2 <+: w.2.2 ∨
      RootsAnswered σ cut cap w.1.1.1 w.1.1.2 w.1.2 w.2.2] ≤
      QV * (cap * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  unfold logged2
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  set R := replayRoots σ cut cap p.1.1 p.1.2 p.2 with hRdef
  have hR : R.length ≤ cap := length_replayRoots_le _ _ _ _ _ _
  let Φ : Log → ℝ≥0∞ := fun ℓ ↦ ind (∃ r ∈ R, ∃ y, .inl (y, r) ∈ ℓ.drop p.2.length)
  have hdrop : ∀ (ℓ : Log) (e : Entry), (ℓ ++ [e]).drop p.2.length ⊆ ℓ.drop p.2.length ++ [e] := by
    intro ℓ e y hy
    rw [List.drop_append] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_append_left _ hy
    · exact List.mem_append_right _ (List.mem_of_mem_drop hy)
  have hsum : ∑ u : Digest256, ind (u ∈ R) ≤ cap := by
    calc ∑ u : Digest256, ind (u ∈ R) ≤ ∑ u : Digest256, (R.map fun r ↦ ind (u = r)).sum := by
          gcongr with u
          exact (ind_mono fun h ↦ ⟨u, h, rfl⟩).trans (ind_exists_le R fun r ↦ u = r)
      _ = (R.map fun r ↦ ∑ u : Digest256, ind (u = r)).sum :=
          sum_list_sum_comm R fun r u ↦ ind (u = r)
      _ ≤ R.length * 1 := list_sum_le _ _ _ fun r _ ↦
          sum_ind_le_one fun a b ha hb ↦ ha.trans hb.symm
      _ ≤ cap := by rw [mul_one]; exact_mod_cast hR
  have hΦ : LogFreshStepBound Φ (cap * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
    rw [logFreshStepBound_iff]
    refine ⟨fun ℓ t _ ↦ ?_, fun ℓ t _ ↦ ?_⟩
    · have hstep : ∀ u, Φ (ℓ ++ [.inl (t, u)]) ≤ ind (u ∈ R) + Φ ℓ := fun u ↦ by
        refine (ind_mono ?_).trans ((ind_or_le _ _).trans (le_of_eq (add_comm _ _)))
        rintro ⟨r, hr, y, hy⟩
        rcases List.mem_append.mp (hdrop ℓ _ hy) with hy | hy
        · exact Or.inl ⟨r, hr, y, hy⟩
        · rw [List.mem_singleton] at hy
          cases hy
          exact Or.inr hr
      calc (∑ u, Φ (ℓ ++ [.inl (t, u)])) / Fintype.card Digest256
          ≤ (∑ u, (ind (u ∈ R) + Φ ℓ)) / Fintype.card Digest256 := by
            gcongr with u
            exact hstep u
        _ = (∑ u, ind (u ∈ R)) / Fintype.card Digest256 + Φ ℓ := Compile.Rom.avg_add_const _ _
        _ ≤ cap * (2 ^ 256 : ℝ≥0∞)⁻¹ + Φ ℓ := by
            gcongr
            rw [card_digest, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
            gcongr
        _ = Φ ℓ + cap * (2 ^ 256 : ℝ≥0∞)⁻¹ := add_comm _ _
    · have hstep : ∀ u, Φ (ℓ ++ [.inr (t, u)]) ≤ Φ ℓ := fun u ↦ by
        refine ind_mono ?_
        rintro ⟨r, hr, y, hy⟩
        rcases List.mem_append.mp (hdrop ℓ _ hy) with hy | hy
        · exact ⟨r, hr, y, hy⟩
        · simp at hy
      exact (avg_le_of_le hstep).trans le_self_add
  dsimp only
  refine (prEvent_run_loggedRO_le_of_freshStepBound hΦ (V p.1) QV (hV p.1) p.2
    (fun _ ℓ ↦ ¬ p.2 <+: ℓ ∨ RootsAnswered σ cut cap p.1.1 p.1.2 p.2 ℓ) ?_).trans ?_
  · intro z hz hev
    have hpre := (simulateQ_look_of_mem_support _ p.2 z hz).1
    rcases hev with hn | hr
    · exact absurd hpre hn
    · exact (ind_of hr).ge
  · simp [Φ, ind]

end
end LeanVM.Protocol.Compiler
