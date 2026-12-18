module

public import LeanVM.Protocol.EndToEnd.Sound.Extractor
import LeanVM.Protocol.Compile.Rom.Step
import LeanVM.Protocol.Compile.Rom.Bridge

/-!
# Fresh hits of targets the log determines

The verifier's permutation queries past the adversary's log `ℓ₀` are answered uniformly. Where
the inputs a bad answer needs are functions of the log that persist as it grows (a *target*), a
potential argument bounds the bad answers once in all, not once per query: a target's term is
paid when its input is first answered, and never again.

* `prEvent_logged2_targetsOn_le`: one hit. Targets `T ℓ i`, `i ∈ J`, with weights `ε i`, where a
  fresh answer at `s` hits with probability at most the weights of the targets at `s`. Some
  permutation entry past `ℓ₀` answers a hit with probability at most `∑ i ∈ J, ε i`. The potential
  is the hit plus the weights of the targets not yet answered.
* `prEvent_logged2_grindTargetsOn_le`: its form for a proof of work of `bits` bits whose challenge
  lands in a bad set, at most `2^-min(bits, 64) · |bad| · 2^-192` a target (`bits = 0` is a plain
  sample).
* `prEvent_logged2_chain_le`: a chain. Targets `G ℓ i`, `i < m`, each defined only once the one
  before is answered, all hit at entries past `ℓ₀`, with probability at most the product of their
  bounds. The potential is a product: a target's factor is `1` once hit there, its bound while
  unanswered, `0` once answered otherwise.
* `prEvent_logged2_grindChain_le`: a chain of proofs of work of at least `N` bits in all passes
  past `ℓ₀` with probability at most `2^-N`.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
  LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Logs -/

/-- **A permutation entry at or past `k` answers a hit**: `Hit ℓ' t u` at its input `t` and
answer `u`, `ℓ'` the log before it. -/
def HitPastG (Hit : Log 4 → KeccakState → KeccakState → Prop) (k : ℕ) (ℓ : Log 4) : Prop :=
  ∃ j, k ≤ j ∧ ∃ (hj : j < ℓ.length) (t u : KeccakState), ℓ[j] = .inr (t, u) ∧ Hit (ℓ.take j) t u

theorem hitPastG_append {Hit : Log 4 → KeccakState → KeccakState → Prop} {k : ℕ} {ℓ : Log 4}
    {e : Entry 4} (h : HitPastG Hit k (ℓ ++ [e])) :
    HitPastG Hit k ℓ ∨ ∃ t u, e = .inr (t, u) ∧ Hit ℓ t u := by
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

theorem not_hitPastG_self (Hit : Log 4 → KeccakState → KeccakState → Prop) (ℓ : Log 4) :
    ¬ HitPastG Hit ℓ.length ℓ := fun ⟨_, hkj, hj, _⟩ ↦ by omega

theorem mem_fIns_append {ℓ : Log 4} {t : KeccakState} (h : t ∈ fIns ℓ) (e : Entry 4) :
    t ∈ fIns (ℓ ++ [e]) := by
  rcases e with p | ⟨s, u⟩
  · rwa [fIns_append_inl]
  · rw [fIns_append_inr]
    exact List.mem_append_left _ h

/-- A value the log determines and that persists one entry at a time persists on every longer
log. -/
theorem some_append_of_persist {β : Type} {ℓ₀ : Log 4} {T : Log 4 → Option β}
    (hT : ∀ ℓ e b, ℓ₀ <+: ℓ → T ℓ = some b → T (ℓ ++ [e]) = some b) {ℓ : Log 4} (hℓ : ℓ₀ <+: ℓ)
    {b : β} (h : T ℓ = some b) (ℓ' : Log 4) : T (ℓ ++ ℓ') = some b := by
  induction ℓ' using List.reverseRecOn with
  | nil => rwa [List.append_nil]
  | append_singleton ℓ' e ih =>
    rw [← List.append_assoc]
    exact hT _ e b (hℓ.trans (List.prefix_append _ _)) ih

/-! ## One hit among targets -/

/-- **Target `i` is answered in the log `ℓ`**: it is defined, and its input is a logged input. -/
def TargetAnswered {ι : Type} (T : Log 4 → ι → Option KeccakState) (ℓ : Log 4) (i : ι) : Prop :=
  ∃ t, T ℓ i = some t ∧ t ∈ fIns ℓ

theorem targetAnswered_append {ι : Type} {ℓ₀ : Log 4} {T : Log 4 → ι → Option KeccakState}
    (hT : ∀ ℓ e i t, ℓ₀ <+: ℓ → T ℓ i = some t → T (ℓ ++ [e]) i = some t) {ℓ : Log 4}
    (hℓ : ℓ₀ <+: ℓ) {i : ι} (h : TargetAnswered T ℓ i) (e : Entry 4) :
    TargetAnswered T (ℓ ++ [e]) i := by
  obtain ⟨t, ht, hin⟩ := h
  exact ⟨t, hT ℓ e i t hℓ ht, mem_fIns_append hin e⟩

/-- **The verifier's queries hit a target at most with the targets' total weight**: in the logged
experiment, with targets `T p ℓ i`, `i ∈ J p`, that persist as the log grows, and where a fresh
answer at `s` hits with probability at most the weights of the targets at `s`, the probability that
the verifier's log does not extend the adversary's, or that a permutation entry past the
adversary's log answers a hit, is at most the bound `B` on the total weight. -/
theorem prEvent_logged2_targetsOn_le {α ι : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (J : α × Log 4 → Finset ι) (T : α × Log 4 → Log 4 → ι → Option KeccakState)
    (hT : ∀ p ℓ e i t, p.2 <+: ℓ → T p ℓ i = some t → T p (ℓ ++ [e]) i = some t)
    (Hit : α × Log 4 → Log 4 → KeccakState → KeccakState → Prop) (ε : α × Log 4 → ι → ℝ≥0∞)
    (hHit : ∀ p ℓ s, p.2 <+: ℓ → s ∉ fIns ℓ →
      (∑ u, ind (Hit p ℓ s u)) / Fintype.card KeccakState ≤
        ∑ i ∈ (J p).filter (T p ℓ · = some s), ε p i)
    (B : ℝ≥0∞) (hB : ∀ p, ∑ i ∈ J p, ε p i ≤ B) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨ HitPastG (Hit w.1) w.1.2.length w.2.2] ≤ B := by
  classical
  unfold logged2
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  let Φ : Log 4 → ℝ≥0∞ := fun ℓ ↦ if p.2 <+: ℓ then
    ind (HitPastG (Hit p) p.2.length ℓ) + ∑ i ∈ J p, ε p i * ind (¬ TargetAnswered (T p) ℓ i)
    else ⊤
  have hpend : ∀ ℓ e i, p.2 <+: ℓ → ε p i * ind (¬ TargetAnswered (T p) (ℓ ++ [e]) i) ≤
      ε p i * ind (¬ TargetAnswered (T p) ℓ i) := fun ℓ e i hℓ ↦ by
    gcongr
    exact ind_mono fun h h' ↦ h (targetAnswered_append (hT p) hℓ h' e)
  have hΦ : LogFreshStepBound Φ 0 := by
    rw [logFreshStepBound_iff]
    refine ⟨fun ℓ x _ ↦ ?_, fun ℓ s hs ↦ ?_⟩
    · rw [add_zero]
      by_cases hℓ : p.2 <+: ℓ
      · refine avg_le_of_le fun u ↦ ?_
        simp only [Φ, hℓ, hℓ.trans (List.prefix_append _ [.inl (x, u)]), ↓reduceIte]
        refine add_le_add (ind_mono fun h ↦ ?_) (Finset.sum_le_sum fun i _ ↦ hpend ℓ _ i hℓ)
        rcases hitPastG_append h with h | ⟨t, u', he, -⟩
        · exact h
        · cases he
      · simp only [Φ, hℓ, ↓reduceIte, le_top]
    · rw [add_zero]
      by_cases hℓ : p.2 <+: ℓ
      · -- The targets at `s` are unanswered at `ℓ`, and answered once `s` is.
        let a : ι → ℝ≥0∞ := fun i ↦ if T p ℓ i = some s then ε p i else 0
        let b : ι → ℝ≥0∞ := fun i ↦
          if T p ℓ i = some s then 0 else ε p i * ind (¬ TargetAnswered (T p) ℓ i)
        have hab : ∀ i, ε p i * ind (¬ TargetAnswered (T p) ℓ i) = a i + b i := fun i ↦ by
          by_cases hi : T p ℓ i = some s
          · have hn : ¬ TargetAnswered (T p) ℓ i := fun ⟨t, ht, hin⟩ ↦ by
              rw [hi] at ht
              cases ht
              exact hs hin
            simp only [a, b, hi, ↓reduceIte, ind_of hn, mul_one, add_zero]
          · simp only [a, b, hi, ↓reduceIte, zero_add]
        have hstep : ∀ u, Φ (ℓ ++ [.inr (s, u)]) ≤
            ind (Hit p ℓ s u) + (ind (HitPastG (Hit p) p.2.length ℓ) + ∑ i ∈ J p, b i) :=
            fun u ↦ by
          simp only [Φ, hℓ.trans (List.prefix_append _ [.inr (s, u)]), ↓reduceIte]
          rw [← add_assoc]
          refine add_le_add ((ind_mono fun h ↦ ?_).trans ((ind_or_le _ _).trans
            (le_of_eq (add_comm _ _)))) (Finset.sum_le_sum fun i _ ↦ ?_)
          · rcases hitPastG_append h with h | ⟨t, u', he, hh⟩
            · exact Or.inl h
            · simp only [Sum.inr.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              exact Or.inr hh
          · by_cases hi : T p ℓ i = some s
            · have hans : TargetAnswered (T p) (ℓ ++ [.inr (s, u)]) i :=
                ⟨s, hT p ℓ _ i s hℓ hi, by rw [fIns_append_inr]; simp⟩
              simp only [b, hi, ↓reduceIte, ind_of_not (not_not.mpr hans), mul_zero, le_refl]
            · simp only [b, hi, ↓reduceIte]
              exact hpend ℓ _ i hℓ
        calc (∑ u, Φ (ℓ ++ [.inr (s, u)])) / Fintype.card KeccakState
            ≤ (∑ u, (ind (Hit p ℓ s u) + (ind (HitPastG (Hit p) p.2.length ℓ) +
                ∑ i ∈ J p, b i))) /
                Fintype.card KeccakState := by
              gcongr with u
              exact hstep u
          _ = (∑ u, ind (Hit p ℓ s u)) / Fintype.card KeccakState +
                (ind (HitPastG (Hit p) p.2.length ℓ) + ∑ i ∈ J p, b i) := avg_add_const _ _
          _ ≤ ∑ i ∈ J p, a i + (ind (HitPastG (Hit p) p.2.length ℓ) + ∑ i ∈ J p, b i) := by
              gcongr
              refine (hHit p ℓ s hℓ hs).trans (le_of_eq ?_)
              rw [Finset.sum_filter]
          _ = Φ ℓ := by
              simp only [Φ, hℓ, ↓reduceIte, hab, Finset.sum_add_distrib]
              ring
      · simp only [Φ, hℓ, ↓reduceIte, le_top]
  dsimp only
  refine (prEvent_run_loggedRO_le_of_freshStepBound hΦ (V p.1) QV (hV p.1) p.2
    (fun _ ℓ ↦ ¬ p.2 <+: ℓ ∨ HitPastG (Hit p) p.2.length ℓ) ?_).trans ?_
  · intro z hz hev
    have hpre := (simulateQ_look_of_mem_support _ p.2 z hz).1
    rcases hev with hn | hr
    · exact absurd hpre hn
    · simp only [Φ, hpre, ↓reduceIte, ind_of hr]
      exact le_self_add
  · simp only [Φ, List.prefix_refl, ↓reduceIte, ind_of_not (not_hitPastG_self (Hit p) p.2),
      zero_add, mul_zero, add_zero]
    exact (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right' (ind_le_one _)).trans (hB p)

/-! ## Proofs of work into a bad set -/

/-- **A proof of work whose challenge must avoid a set**: the permutation input, the proof of
work's bits (`0` for a plain sample) and the challenges that are bad. -/
structure GrindTarget where
  input : KeccakState
  bits : ℕ
  bad : Finset E

/-- **The answer `u` at `s` hits a target of `T` after the log `ℓ`**: some target at `s` whose
proof of work `u` passes, with a bad challenge. -/
def GrindTargetHit {ι : Type} (T : Log 4 → ι → Option GrindTarget) (ℓ : Log 4)
    (s u : KeccakState) : Prop :=
  ∃ i g, T ℓ i = some g ∧ g.input = s ∧ powOk g.bits (Keccak.lane u 3) = true ∧
    challengeOf u ∈ g.bad

theorem ind_exists_le_sum {ι : Type} (J : Finset ι) (q : ι → Prop) (hq : ∀ i, q i → i ∈ J) :
    ind (∃ i, q i) ≤ ∑ i ∈ J, ind (q i) := by
  by_cases h : ∃ i, q i
  · obtain ⟨i, hi⟩ := h
    rw [ind_of ⟨i, hi⟩, ← ind_of hi]
    exact Finset.single_le_sum (f := fun i ↦ ind (q i)) (fun _ _ ↦ zero_le) (hq i hi)
  · rw [ind_of_not h]
    exact zero_le

/-- **A uniform answer passes a proof of work of `bits` bits with a challenge in `bad`** with
probability at most `2^-min(bits, 64) · |bad| · 2^-192`. -/
theorem sum_powOk_challengeOf_mem_div_le (bits : ℕ) (bad : Finset E) :
    (∑ u : KeccakState, ind (powOk bits (Keccak.lane u 3) = true ∧ challengeOf u ∈ bad)) /
        Fintype.card KeccakState ≤ 2⁻¹ ^ min bits 64 * bad.card * 2⁻¹ ^ 192 := by
  classical
  have h := sum_powOk_mul_challengeOf_div_le bits fun c ↦ ind (c ∈ bad)
  have hand : ∀ u : KeccakState, ind (powOk bits (Keccak.lane u 3) = true ∧ challengeOf u ∈ bad) =
      ind (powOk bits (Keccak.lane u 3) = true) * ind (challengeOf u ∈ bad) := fun u ↦ by
    by_cases h1 : powOk bits (Keccak.lane u 3) = true <;> by_cases h2 : challengeOf u ∈ bad <;>
      simp [ind, h1, h2]
  have hcard : ∑ c : E, ind (c ∈ bad) = bad.card := by
    rw [← Finset.sum_subset (Finset.subset_univ bad) fun c _ hc ↦ ind_of_not hc,
      Finset.sum_congr rfl fun c hc ↦ ind_of hc]
    simp
  simp only [hand]
  refine h.trans (le_of_eq ?_)
  rw [hcard, LeanVM.Protocol.card_E, mul_assoc, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.inv_pow]

/-- **The verifier's queries hit a proof-of-work target with a bad challenge at most with the
targets' total weight**: as `prEvent_logged2_targetsOn_le`, for targets that are proofs of work with
bad challenges, a target's weight at least `2^-min(bits, 64) · |bad| · 2^-192`. -/
theorem prEvent_logged2_grindTargetsOn_le {α ι : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (J : α × Log 4 → Finset ι) (T : α × Log 4 → Log 4 → ι → Option GrindTarget)
    (hT : ∀ p ℓ e i g, p.2 <+: ℓ → T p ℓ i = some g → T p (ℓ ++ [e]) i = some g)
    (hJ : ∀ p ℓ i g, p.2 <+: ℓ → T p ℓ i = some g → i ∈ J p)
    (ε : α × Log 4 → ι → ℝ≥0∞)
    (hε : ∀ p ℓ i g, p.2 <+: ℓ → T p ℓ i = some g →
      2⁻¹ ^ min g.bits 64 * g.bad.card * 2⁻¹ ^ 192 ≤ ε p i)
    (B : ℝ≥0∞) (hB : ∀ p, ∑ i ∈ J p, ε p i ≤ B) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      HitPastG (GrindTargetHit (T w.1)) w.1.2.length w.2.2] ≤ B := by
  classical
  refine prEvent_logged2_targetsOn_le A V QV hV J (fun p ℓ i ↦ (T p ℓ i).map GrindTarget.input)
    (fun p ℓ e i t hℓ h ↦ ?_) (fun p ↦ GrindTargetHit (T p)) ε (fun p ℓ s hℓ _ ↦ ?_) B hB
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hT p ℓ e i g hℓ hg, Option.map_some]
  · -- One term a target, each at most its weight where the target is at `s`, else zero.
    have hi : ∀ i, (∑ u, ind (∃ g, T p ℓ i = some g ∧ g.input = s ∧
        powOk g.bits (Keccak.lane u 3) = true ∧ challengeOf u ∈ g.bad)) /
          Fintype.card KeccakState ≤
        if (T p ℓ i).map GrindTarget.input = some s then ε p i else 0 := fun i ↦ by
      rcases hTi : T p ℓ i with _ | g
      · refine (avg_le_of_le fun u ↦ (ind_of_not ?_).le).trans zero_le
        rintro ⟨g, h, -⟩
        cases h
      · by_cases hs : g.input = s
        · simp only [Option.map_some, hs, ↓reduceIte]
          refine le_trans ?_ ((sum_powOk_challengeOf_mem_div_le g.bits g.bad).trans
            (hε p ℓ i g hℓ hTi))
          gcongr with u
          refine ind_mono fun ⟨g', h, _, hh⟩ ↦ ?_
          cases h
          exact hh
        · refine (avg_le_of_le fun u ↦ (ind_of_not ?_).le).trans zero_le
          rintro ⟨g', h, hs', -⟩
          cases h
          exact hs hs'
    calc (∑ u, ind (GrindTargetHit (T p) ℓ s u)) / Fintype.card KeccakState
        ≤ (∑ u, ∑ i ∈ J p, ind (∃ g, T p ℓ i = some g ∧ g.input = s ∧
            powOk g.bits (Keccak.lane u 3) = true ∧ challengeOf u ∈ g.bad)) /
              Fintype.card KeccakState := by
          gcongr with u
          exact ind_exists_le_sum _ _ fun i ⟨g, hg, _⟩ ↦ hJ p ℓ i g hℓ hg
      _ = ∑ i ∈ J p, (∑ u, ind (∃ g, T p ℓ i = some g ∧ g.input = s ∧
            powOk g.bits (Keccak.lane u 3) = true ∧ challengeOf u ∈ g.bad)) /
              Fintype.card KeccakState := by
          rw [Finset.sum_comm, ENNReal.sum_div]
      _ ≤ ∑ i ∈ J p, if (T p ℓ i).map GrindTarget.input = some s then ε p i else 0 :=
          Finset.sum_le_sum fun i _ ↦ hi i
      _ = ∑ i ∈ (J p).filter (fun i ↦ (T p ℓ i).map GrindTarget.input = some s), ε p i :=
          (Finset.sum_filter _ _).symm

/-! ## A chain of hits -/

/-- **Target `i` of the chain is hit past `k`**: a permutation entry at or past `k` answers it,
with `Hit` of the log before it and the answer. -/
def ChainHit (G : Log 4 → ℕ → Option KeccakState) (Hit : Log 4 → ℕ → KeccakState → Prop) (k : ℕ)
    (ℓ : Log 4) (i : ℕ) : Prop :=
  HitPastG (fun ℓ' t u ↦ G ℓ' i = some t ∧ Hit ℓ' i u) k ℓ

section Chain

variable {ℓ₀ : Log 4} {G : Log 4 → ℕ → Option KeccakState}

/-- In a chain, a defined target's predecessors are all answered. -/
theorem answered_of_lt
    (hseq : ∀ ℓ i t, ℓ₀ <+: ℓ → G ℓ (i + 1) = some t → TargetAnswered G ℓ i) {ℓ : Log 4}
    (hℓ : ℓ₀ <+: ℓ) : ∀ {i' : ℕ} {t : KeccakState}, G ℓ i' = some t → ∀ i < i',
      TargetAnswered G ℓ i
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | i' + 1, _, h, i, hi => by
    obtain ⟨t', ht', hin⟩ := hseq ℓ i' _ hℓ h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact answered_of_lt hseq hℓ ht' i hi
    · exact ⟨t', ht', hin⟩

/-- In a chain, at most one target has a given unanswered input. -/
theorem eq_of_chain_input
    (hseq : ∀ ℓ i t, ℓ₀ <+: ℓ → G ℓ (i + 1) = some t → TargetAnswered G ℓ i) {ℓ : Log 4}
    (hℓ : ℓ₀ <+: ℓ) {s : KeccakState} (hs : s ∉ fIns ℓ) {i i' : ℕ} (h : G ℓ i = some s)
    (h' : G ℓ i' = some s) : i = i' := by
  have key : ∀ {a b : ℕ}, G ℓ a = some s → G ℓ b = some s → ¬ a < b := fun ha hb hab ↦ by
    obtain ⟨t, ht, hin⟩ := answered_of_lt hseq hℓ hb _ hab
    rw [ha] at ht
    cases ht
    exact hs hin
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd hlt (key h h')
  · exact heq
  · exact absurd hgt (key h' h)

/-- A target hit past `ℓ₀` is answered. -/
theorem answered_of_chainHit
    (hG : ∀ ℓ e i t, ℓ₀ <+: ℓ → G ℓ i = some t → G (ℓ ++ [e]) i = some t)
    {Hit : Log 4 → ℕ → KeccakState → Prop} {ℓ : Log 4} (hℓ : ℓ₀ <+: ℓ) {i : ℕ}
    (h : ChainHit G Hit ℓ₀.length ℓ i) : TargetAnswered G ℓ i := by
  obtain ⟨j, hkj, hj, t, u, hej, hg, -⟩ := h
  have hpj : ℓ₀ <+: ℓ.take j := by
    rw [List.prefix_iff_eq_take.mp hℓ]
    exact List.take_prefix_take_left hkj
  refine ⟨t, ?_, ?_⟩
  · have := some_append_of_persist (T := (G · i)) (fun ℓ e b h1 h2 ↦ hG ℓ e i b h1 h2) hpj hg
      (ℓ.drop j)
    rwa [List.take_append_drop] at this
  · simp only [fIns, List.mem_map]
    refine ⟨(t, u), mem_rightOf.mpr ?_, rfl⟩
    rw [← hej]
    exact List.getElem_mem hj

end Chain

/-- **The verifier's queries hit a whole chain at most with the product of its bounds**: in the
logged experiment, with targets `G p ℓ i`, `i < m p`, that persist as the log grows, each
defined only once the one before is answered, and a fresh answer hitting target `i` with
probability at most `c p i`, the probability that `S p` holds and every target is hit at a
permutation entry past the adversary's log is at most the bound `B` on the product. -/
theorem prEvent_logged2_chain_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (S : α × Log 4 → Prop) (m : α × Log 4 → ℕ) (G : α × Log 4 → Log 4 → ℕ → Option KeccakState)
    (hG : ∀ p ℓ e i t, p.2 <+: ℓ → G p ℓ i = some t → G p (ℓ ++ [e]) i = some t)
    (hseq : ∀ p ℓ i t, p.2 <+: ℓ → G p ℓ (i + 1) = some t → TargetAnswered (G p) ℓ i)
    (Hit : α × Log 4 → Log 4 → ℕ → KeccakState → Prop) (c : α × Log 4 → ℕ → ℝ≥0∞)
    (hHit : ∀ p ℓ i, p.2 <+: ℓ → i < m p →
      (∑ u, ind (Hit p ℓ i u)) / Fintype.card KeccakState ≤ c p i)
    (B : ℝ≥0∞) (hB : ∀ p, S p → ∏ i ∈ Finset.range (m p), c p i ≤ B) :
    Pr{let w ← logged2 A V}[S w.1 ∧
      ∀ i < m w.1, ChainHit (G w.1) (Hit w.1) w.1.2.length w.2.2 i] ≤ B := by
  classical
  unfold logged2
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  by_cases hS : S p
  swap
  · simp [hS]
  set k := p.2.length
  let φ : ℕ → Log 4 → ℝ≥0∞ := fun i ℓ ↦
    ind (ChainHit (G p) (Hit p) k ℓ i) + c p i * ind (¬ TargetAnswered (G p) ℓ i)
  let Φ : Log 4 → ℝ≥0∞ := fun ℓ ↦ if p.2 <+: ℓ then ∏ i ∈ Finset.range (m p), φ i ℓ else ⊤
  -- A target whose input the new entry does not answer gains nothing.
  have hφ : ∀ ℓ e i, p.2 <+: ℓ → (¬ ∃ t u, e = .inr (t, u) ∧ G p ℓ i = some t) →
      φ i (ℓ ++ [e]) ≤ φ i ℓ := fun ℓ e i hℓ hne ↦ by
    refine add_le_add (ind_mono fun h ↦ ?_) ?_
    · rcases hitPastG_append h with h | ⟨t, u, he, hg, -⟩
      · exact h
      · exact absurd ⟨t, u, he, hg⟩ hne
    · gcongr
      exact ind_mono fun h h' ↦ h (targetAnswered_append (hG p) hℓ h' e)
  have hΦ : LogFreshStepBound Φ 0 := by
    rw [logFreshStepBound_iff]
    refine ⟨fun ℓ x _ ↦ ?_, fun ℓ s hs ↦ ?_⟩
    · rw [add_zero]
      by_cases hℓ : p.2 <+: ℓ
      · refine avg_le_of_le fun u ↦ ?_
        simp only [Φ, hℓ, hℓ.trans (List.prefix_append _ [.inl (x, u)]), ↓reduceIte]
        exact Finset.prod_le_prod fun i _ ↦ hφ ℓ _ i hℓ fun ⟨_, _, he, _⟩ ↦ by cases he
      · simp only [Φ, hℓ, ↓reduceIte, le_top]
    · rw [add_zero]
      by_cases hℓ : p.2 <+: ℓ
      · by_cases hex : ∃ i₀ ∈ Finset.range (m p), G p ℓ i₀ = some s
        · obtain ⟨i₀, hi₀, hg₀⟩ := hex
          have hans₀ : ¬ TargetAnswered (G p) ℓ i₀ := fun ⟨t, ht, hin⟩ ↦ by
            rw [hg₀] at ht
            cases ht
            exact hs hin
          have hφ₀ : φ i₀ ℓ = c p i₀ := by
            have hnh : ¬ ChainHit (G p) (Hit p) k ℓ i₀ := fun h ↦
              hans₀ (answered_of_chainHit (hG p) hℓ h)
            simp only [φ, ind_of_not hnh, ind_of hans₀, zero_add, mul_one]
          set C := ∏ i ∈ (Finset.range (m p)).erase i₀, φ i ℓ
          have hstep : ∀ u, Φ (ℓ ++ [.inr (s, u)]) ≤ ind (Hit p ℓ i₀ u) * C := fun u ↦ by
            simp only [Φ, hℓ.trans (List.prefix_append _ [.inr (s, u)]), ↓reduceIte]
            rw [← Finset.mul_prod_erase _ _ hi₀]
            refine mul_le_mul' ?_ (Finset.prod_le_prod fun i hi ↦ hφ ℓ _ i hℓ ?_)
            · -- The new target is answered, and hit only by this answer.
              have hans : TargetAnswered (G p) (ℓ ++ [.inr (s, u)]) i₀ :=
                ⟨s, hG p ℓ _ i₀ s hℓ hg₀, by rw [fIns_append_inr]; simp⟩
              simp only [φ, ind_of_not (not_not.mpr hans), mul_zero, add_zero]
              refine ind_mono fun h ↦ ?_
              rcases hitPastG_append h with h | ⟨t, u', he, -, hh⟩
              · exact absurd (answered_of_chainHit (hG p) hℓ h) hans₀
              · simp only [Sum.inr.injEq, Prod.mk.injEq] at he
                obtain ⟨-, rfl⟩ := he
                exact hh
            · rintro ⟨t, u', he, hg⟩
              simp only [Sum.inr.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, -⟩ := he
              exact Finset.ne_of_mem_erase hi (eq_of_chain_input (hseq p) hℓ hs hg hg₀)
          calc (∑ u, Φ (ℓ ++ [.inr (s, u)])) / Fintype.card KeccakState
              ≤ (∑ u, ind (Hit p ℓ i₀ u) * C) / Fintype.card KeccakState := by
                gcongr with u
                exact hstep u
            _ = (∑ u, ind (Hit p ℓ i₀ u)) / Fintype.card KeccakState * C := by
                rw [← Finset.sum_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc]
            _ ≤ c p i₀ * C := by
                gcongr
                exact hHit p ℓ i₀ hℓ (Finset.mem_range.mp hi₀)
            _ = Φ ℓ := by
                simp only [Φ, hℓ, ↓reduceIte]
                rw [← Finset.mul_prod_erase _ _ hi₀, hφ₀]
        · refine avg_le_of_le fun u ↦ ?_
          simp only [Φ, hℓ, hℓ.trans (List.prefix_append _ [.inr (s, u)]), ↓reduceIte]
          refine Finset.prod_le_prod fun i hi ↦ hφ ℓ _ i hℓ ?_
          rintro ⟨t, u', he, hg⟩
          simp only [Sum.inr.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, -⟩ := he
          exact hex ⟨i, hi, hg⟩
      · simp only [Φ, hℓ, ↓reduceIte, le_top]
  dsimp only
  refine (prEvent_run_loggedRO_le_of_freshStepBound hΦ (V p.1) QV (hV p.1) p.2
    (fun _ ℓ ↦ S p ∧ ∀ i < m p, ChainHit (G p) (Hit p) k ℓ i) ?_).trans ?_
  · intro z hz hev
    have hpre := (simulateQ_look_of_mem_support _ p.2 z hz).1
    simp only [Φ, hpre, ↓reduceIte]
    refine Finset.one_le_prod fun i hi ↦ ?_
    simp only [φ, ind_of (hev.2 i (Finset.mem_range.mp hi))]
    exact le_self_add
  · simp only [Φ, List.prefix_refl, ↓reduceIte, mul_zero, add_zero]
    refine le_trans (Finset.prod_le_prod fun i _ ↦ ?_) (hB p hS)
    have h0 : ¬ ChainHit (G p) (Hit p) k p.2 i := not_hitPastG_self _ p.2
    simp only [φ, ind_of_not h0, zero_add]
    exact mul_le_of_le_one_right' (ind_le_one _)

/-- **A chain of proofs of work past the adversary's log passes at most with `2^-N`**: as
`prEvent_logged2_chain_le`, for targets that are proofs of work of `b p i` bits, at least `N` bits
in all where `S p` holds. -/
theorem prEvent_logged2_grindChain_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (S : α × Log 4 → Prop) (m : α × Log 4 → ℕ) (G : α × Log 4 → Log 4 → ℕ → Option KeccakState)
    (hG : ∀ p ℓ e i t, p.2 <+: ℓ → G p ℓ i = some t → G p (ℓ ++ [e]) i = some t)
    (hseq : ∀ p ℓ i t, p.2 <+: ℓ → G p ℓ (i + 1) = some t → TargetAnswered (G p) ℓ i)
    (b : α × Log 4 → ℕ → ℕ) (N : ℕ)
    (hN : ∀ p, S p → N ≤ ∑ i ∈ Finset.range (m p), min (b p i) 64) :
    Pr{let w ← logged2 A V}[S w.1 ∧ ∀ i < m w.1, ChainHit (G w.1)
      (fun _ i u ↦ powOk (b w.1 i) (Keccak.lane u 3) = true) w.1.2.length w.2.2 i] ≤
      2⁻¹ ^ N :=
  prEvent_logged2_chain_le A V QV hV S m G hG hseq
    (fun p _ i u ↦ powOk (b p i) (Keccak.lane u 3) = true) (fun p i ↦ 2⁻¹ ^ min (b p i) 64)
    (fun p _ i _ _ ↦ sum_powOk_div_le _) _ fun p hS ↦ by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) (hN p hS)

end
end LeanVM.Protocol.EndToEnd.Sound
