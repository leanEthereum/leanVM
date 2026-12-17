module

public import LeanVM.Protocol.EndToEnd.Sound.ReplayUpTo
public import LeanVM.Protocol.Whir.Sound.Lift

/-!
# The bad rounds of a trace, one at a time

`NoBadTrace` asks of every lifted round that it is not bad (`BadPair`). `RoundBad t i g rs α` is
round `g`'s bad predicate, counted from level `i` of the trace `t`, at the challenge `α`, the
rounds before it being those of `rs`: it reads of `t` only its shape and final polynomial, and of
`rs` only the rounds before `g` (`roundBad_take`).

* `exists_roundBad`: where `NoBadTrace` fails at the known count `kn`, some round from `kn` on is
  bad, read off any trace that agrees with the true one but in its rounds from `kn` on.
* `card_roundBadA_le`: the bad `α`s of a round are at most the round's list.
* `roundStarts`: where each round's operations start in the levels' skeleton, a fold round's two
  reads and its sample (`skLevels_ops`), three operations apart (`roundStarts_sep`); the trace's
  rounds are read there (`decLevels_rounds`), and the rounds wholly among the first `n` events are
  those ending by `n` (`lt_levelsKnown_iff`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Sound Polynomial Finset

@[expose] public section

/-! ## A round's bad predicate -/

section Bad

variable (D : ExactDecoder) (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Word))

/-- **Round `g` is bad at `α`**, counted from level `i` of the trace `t`, the rounds before it those
of `rs`: in its level, followed by `k` rounds, a tuple of its list with differing halves folds at
`α` to the lift of the level's start. -/
def RoundBad : WhirTrace → ℕ → ℕ → List E → E → Prop
  | .final rounds folded, i, g, rs, α => ∃ k, g + k + 1 = rounds.length ∧
      BadPair (codes i).dom (codes i).deg (codes i).A
        (rowsOf (k + 1) (foldsA (rs.take g) (laneO i cs (codes i).n)))
        (liftsT (fun _ ↦ polyOf folded) k) α
  | .mid rounds rest, i, g, rs, α => (∃ k, g + k + 1 = rounds.length ∧
      ∃ T', ∃ hc : T'.1 = (codes (i + 1)).ℓ ∧ (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ,
        descendTraceL D codes cs 0 rest (i + 1) = some T' ∧
        BadPair (codes i).dom (codes i).deg (codes i).A
          (rowsOf (k + 1) (foldsA (rs.take g) (laneO i cs (codes i).n)))
          (liftsT (midStart codes i T' hc) k) α) ∨
      (rounds.length ≤ g ∧
        RoundBad rest (i + 1) (g - rounds.length) (rs.drop rounds.length) α)

/-- **A round's bad predicate reads only the rounds before it.** -/
theorem roundBad_take : ∀ (t : WhirTrace) (i g : ℕ) (rs : List E) (α : E),
    RoundBad D codes cs t i g rs α ↔ RoundBad D codes cs t i g (rs.take g) α
  | .final rounds folded, i, g, rs, α => by
    simp only [RoundBad, List.take_take, min_self]
  | .mid rounds rest, i, g, rs, α => by
    simp only [RoundBad, List.take_take, min_self, List.drop_take]
    rw [roundBad_take rest (i + 1) (g - rounds.length) (rs.drop rounds.length)]

/-- The fully lifted descent reads no round's challenges. -/
theorem descendTraceL_zero_congr : ∀ (t' t : WhirTrace) (i : ℕ), TraceAgree 0 t' t →
    descendTraceL D codes cs 0 t' i = descendTraceL D codes cs 0 t i
  | .final r f, .final r' f', i, ⟨hl, _, hf⟩ => by
    simp only [descendTraceL, List.take_zero, hf]
    rw [hl]
  | .mid r t', .mid r' t, i, ⟨hl, _, hrest⟩ => by
    rw [Nat.zero_sub] at hrest
    simp only [descendTraceL, Nat.zero_sub, List.take_zero,
      descendTraceL_zero_congr t' t (i + 1) hrest]
    rw [hl]
  | .final _ _, .mid _ _, _, h => h.elim
  | .mid _ _, .final _ _, _, h => h.elim

/-- The split of a level's rounds at a bad round past the first `kn`. -/
theorem split_drop {rounds B C : List E} {r : E} {kn : ℕ}
    (h : rounds.drop kn = B ++ r :: C) :
    kn ≤ (rounds.take kn ++ B).length ∧ rounds.take (rounds.take kn ++ B).length =
      rounds.take kn ++ B ∧ rounds[(rounds.take kn ++ B).length]? = some r ∧
      (rounds.take kn ++ B).length + C.length + 1 = rounds.length := by
  have hkn : kn < rounds.length := by
    by_contra hk
    rw [List.drop_eq_nil_of_le (by omega)] at h
    simp at h
  have hl : (rounds.take kn).length = kn := List.length_take_of_le hkn.le
  obtain ⟨P, hP, hr⟩ : ∃ P, P = rounds.take kn ++ B ∧ rounds = P ++ r :: C :=
    ⟨_, rfl, by rw [List.append_assoc, ← h, List.take_append_drop]⟩
  have hPl : P.length = kn + B.length := by rw [hP, List.length_append, hl]
  rw [← hP]
  subst hr
  refine ⟨by omega, List.take_left, by simp, ?_⟩
  simp only [List.length_append, List.length_cons]
  omega

/-- **Where no round is bad from `kn` on fails, some round is**: where `NoBadTrace` fails on the
trace `tr` at the known count `kn`, some round `g ≥ kn` of `tr` is bad at its challenges, read off
a trace `t'` that agrees with `tr` but in its rounds from `kn` on. -/
theorem exists_roundBad : ∀ (tr t' : WhirTrace) (i kn : ℕ), TraceAgree kn t' tr →
    ¬ NoBadTrace D codes cs kn tr i →
      ∃ g r, kn ≤ g ∧ (traceRounds tr)[g]? = some r ∧
        RoundBad D codes cs t' i g (traceRounds tr) r
  | .final rounds folded, .final rT fT, i, kn, ⟨hl, _, hf⟩, hnb => by
    simp only [NoBadTrace, NoBadRounds, not_forall, not_not] at hnb
    obtain ⟨B, C, r, hd, hb⟩ := hnb
    obtain ⟨hkn, htake, hget, hlen⟩ := split_drop hd
    refine ⟨_, r, hkn, hget, C.length, by rw [hl]; exact hlen, ?_⟩
    simp only [traceRounds, htake, hf]
    rw [Nat.zero_add] at hb
    exact hb
  | .mid rounds rest, .mid rT restT, i, kn, ⟨hl, _, hrest⟩, hnb => by
    simp only [NoBadTrace, not_and_or, not_forall] at hnb
    rcases hnb with hnb | ⟨T', hT', hc, hnb⟩
    · rw [hl] at hrest
      obtain ⟨g, r, hg, hget, hb⟩ := exists_roundBad rest restT (i + 1) _ hrest hnb
      refine ⟨rounds.length + g, r, by omega, ?_, Or.inr ⟨by omega, ?_⟩⟩
      · simp only [traceRounds]
        rw [List.getElem?_append_right (by omega)]
        simpa using hget
      · simp only [traceRounds, hl, Nat.add_sub_cancel_left, List.drop_left]
        exact hb
    · simp only [NoBadRounds, not_forall, not_not] at hnb
      obtain ⟨B, C, r, hd, hb⟩ := hnb
      obtain ⟨hkn, htake, hget, hlen⟩ := split_drop hd
      have hk0 : kn - rounds.length = 0 := by omega
      rw [hk0] at hT'
      rw [hl, hk0] at hrest
      refine ⟨_, r, hkn, ?_, Or.inl ⟨C.length, by rw [hl]; exact hlen, T', hc, ?_, ?_⟩⟩
      · simp only [traceRounds]
        rw [List.getElem?_append_left (by omega)]
        exact hget
      · rw [descendTraceL_zero_congr D codes cs restT rest (i + 1) hrest]
        exact hT'
      · have ht : (traceRounds (.mid rounds rest)).take (rounds.take kn ++ B).length =
            rounds.take kn ++ B := by
          simp only [traceRounds]
          rw [List.take_append_of_le_length (by omega), htake]
        rw [ht]
        rw [Nat.zero_add] at hb
        exact hb
  | .final _ _, .mid _ _, _, _, h, _ => h.elim
  | .mid _ _, .final _ _, _, _, h, _ => h.elim

/-! ## The bad challenges are few -/

variable {D codes cs}

/-- **A round's list bound**, counted from level `i` of the trace `t`: the bound `capL i j` of
its level `i` and its index `j` there. -/
def roundCap (capL : ℕ → ℕ → ℕ) : WhirTrace → ℕ → ℕ → ℕ
  | .final _ _, i, g => capL i g
  | .mid rounds rest, i, g =>
    if g < rounds.length then capL i g else roundCap capL rest (i + 1) (g - rounds.length)

/-- **The trace has `L - i` levels from level `i`, each folding its code's variables.** -/
def TraceShape (codes : ℕ → LevelCode) (L : ℕ) : WhirTrace → ℕ → Prop
  | .final rounds _, i => i + 1 = L ∧ rounds.length = (codes i).ℓ
  | .mid rounds rest, i => rounds.length = (codes i).ℓ ∧ TraceShape codes L rest (i + 1)

theorem TraceShape.lt {codes : ℕ → LevelCode} {L : ℕ} :
    ∀ {t : WhirTrace} {i : ℕ}, TraceShape codes L t i → i < L
  | .final _ _, _, h => by have := h.1; omega
  | .mid _ _, _, h => by have := TraceShape.lt h.2; omega

/-- **The sum of the rounds' list bounds** is the sum over the levels' rounds. -/
theorem sum_roundCap (capL : ℕ → ℕ → ℕ) {L : ℕ} : ∀ (t : WhirTrace) (i : ℕ),
    TraceShape codes L t i →
      ∑ g ∈ range (traceRounds t).length, roundCap capL t i g =
        ∑ k ∈ range (L - i), ∑ j ∈ range (codes (i + k)).ℓ, capL (i + k) j
  | .final rounds folded, i, ⟨hL, hl⟩ => by
    rw [show L - i = 1 by omega, sum_range_one, Nat.add_zero, ← hl]
    rfl
  | .mid rounds rest, i, ⟨hl, hr⟩ => by
    have hi := hr.lt
    simp only [traceRounds, List.length_append]
    rw [sum_range_add, show L - i = L - (i + 1) + 1 by omega, sum_range_succ']
    simp only [Nat.add_zero]
    have hA : ∑ g ∈ range rounds.length, roundCap capL (.mid rounds rest) i g =
        ∑ j ∈ range (codes i).ℓ, capL i j := by
      rw [← hl]
      refine sum_congr rfl fun g hg ↦ ?_
      simp only [roundCap, mem_range.mp hg, ↓reduceIte]
    have hB : ∑ g ∈ range (traceRounds rest).length,
        roundCap capL (.mid rounds rest) i (rounds.length + g) =
        ∑ k ∈ range (L - (i + 1)), ∑ j ∈ range (codes (i + (k + 1))).ℓ, capL (i + (k + 1)) j := by
      have hr' := sum_roundCap capL rest (i + 1) hr
      have he : ∑ k ∈ range (L - (i + 1)), ∑ j ∈ range (codes (i + 1 + k)).ℓ, capL (i + 1 + k) j =
          ∑ k ∈ range (L - (i + 1)), ∑ j ∈ range (codes (i + (k + 1))).ℓ, capL (i + (k + 1)) j :=
        sum_congr rfl fun k _ ↦ by rw [show i + 1 + k = i + (k + 1) by omega]
      rw [← he, ← hr']
      refine sum_congr rfl fun g _ ↦ ?_
      have hn : ¬ rounds.length + g < rounds.length := by omega
      simp only [roundCap, hn, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hA, hB, add_comm]

theorem card_le_of_subset_filter {s t : Finset E} {cap : ℕ} (h : s ⊆ t) (ht : t.card ≤ cap) :
    s.card ≤ cap :=
  (card_le_card h).trans ht

open Classical in
/-- **A round's bad `α`s are at most its list.** -/
theorem card_roundBadA_le {capL : ℕ → ℕ → ℕ} {L : ℕ}
    (hcap : ∀ i j m (Q : (Fin (m + 1) → Bool) → Fin (codes i).n → E), i < L → j < (codes i).ℓ →
      (tlist (codes i).dom Q (codes i).A (codes i).deg).card ≤ capL i j) :
    ∀ (t : WhirTrace) (i g : ℕ) (rs : List E), TraceShape codes L t i →
      (univ.filter fun α ↦ RoundBad D codes cs t i g rs α).card ≤ roundCap capL t i g
  | .final rounds folded, i, g, rs, ⟨hL, hl⟩ => by
    by_cases hg : g < rounds.length
    swap
    · refine card_le_of_subset_filter (t := ∅) (fun α hα ↦ ?_) (by simp)
      obtain ⟨k, hk, -⟩ := (mem_filter.mp hα).2
      omega
    refine card_le_of_subset_filter (t := univ.filter fun α ↦
      BadPair (codes i).dom (codes i).deg (codes i).A
        (rowsOf (rounds.length - g - 1 + 1) (foldsA (rs.take g) (laneO i cs (codes i).n)))
        (liftsT (fun _ ↦ polyOf folded) (rounds.length - g - 1)) α) (fun α hα ↦ ?_)
      ((card_badAlpha_le _ _ _ _ _).trans (hcap _ _ _ _ (by omega) (by omega)))
    obtain ⟨k, hk, hb⟩ := (mem_filter.mp hα).2
    obtain rfl : k = rounds.length - g - 1 := by omega
    exact mem_filter.mpr ⟨mem_univ _, hb⟩
  | .mid rounds rest, i, g, rs, hsh => by
    have hl := hsh.1
    by_cases hg : g < rounds.length
    · simp only [roundCap, hg, ↓reduceIte]
      rcases hd : descendTraceL D codes cs 0 rest (i + 1) with _ | T0
      · refine card_le_of_subset_filter (t := ∅) (fun α hα ↦ ?_) (by simp)
        obtain ⟨k, -, T', hc, hT', -⟩ | ⟨hle, -⟩ := (mem_filter.mp hα).2
        · rw [hd] at hT'
          cases hT'
        · omega
      · by_cases hc0 : T0.1 = (codes (i + 1)).ℓ ∧ (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ
        · refine card_le_of_subset_filter (t := univ.filter fun α ↦
            BadPair (codes i).dom (codes i).deg (codes i).A
              (rowsOf (rounds.length - g - 1 + 1) (foldsA (rs.take g) (laneO i cs (codes i).n)))
              (liftsT (midStart codes i T0 hc0) (rounds.length - g - 1)) α)
            (fun α hα ↦ ?_) ((card_badAlpha_le _ _ _ _ _).trans
              (hcap _ _ _ _ (by have := hsh.2.lt; omega) (by omega)))
          obtain ⟨k, hk, T', hc, hT', hb⟩ | ⟨hle, -⟩ := (mem_filter.mp hα).2
          · rw [hd] at hT'
            cases hT'
            obtain rfl : k = rounds.length - g - 1 := by omega
            exact mem_filter.mpr ⟨mem_univ _, hb⟩
          · omega
        · refine card_le_of_subset_filter (t := ∅) (fun α hα ↦ ?_) (by simp)
          obtain ⟨k, -, T', hc, hT', -⟩ | ⟨hle, -⟩ := (mem_filter.mp hα).2
          · rw [hd] at hT'
            cases hT'
            exact absurd hc hc0
          · omega
    · simp only [roundCap, hg, ↓reduceIte]
      refine card_le_of_subset_filter (fun α hα ↦ ?_)
        (card_roundBadA_le hcap rest (i + 1) (g - rounds.length) (rs.drop rounds.length) hsh.2)
      obtain ⟨k, hk, -⟩ | ⟨-, hb⟩ := (mem_filter.mp hα).2
      · omega
      · exact mem_filter.mpr ⟨mem_univ _, hb⟩

end Bad

/-! ## Where the rounds sit -/

/-- A fold round's operations: its two reads and its challenge. -/
def skFoldRound : List Op := skRound 3 false ++ [Op.sample]

theorem length_skFoldRound : skFoldRound.length = 3 := rfl

theorem skFolds_succ (n : ℕ) : skFolds (n + 1) = skFoldRound ++ skFolds n := by
  simp [skFolds, skSum, skFoldRound, List.replicate_succ]

/-- **Where the fold rounds start** in the skeleton of the levels from level `index`, `A` the folds
made before them, in order. -/
def roundStarts (logN : ℕ) : ℕ → ℕ → List Whir.Level → List ℕ
  | _, _, [] => []
  | _, _, [level] => (List.range level.fold).map (· * 3)
  | index, A, level :: next :: rest => (List.range level.fold).map (· * 3) ++
      (roundStarts logN (index + 1) (A + level.fold) (next :: rest)).map
        (· + (level.fold * 3 + (skMidTail logN index (A + level.fold) level next).length))

theorem getElem?_range_mul {n g p : ℕ} (h : ((List.range n).map (· * 3))[g]? = some p) :
    g < n ∧ p = g * 3 := by
  rw [List.getElem?_map] at h
  by_cases hg : g < n
  · rw [List.getElem?_range hg, Option.map_some, Option.some.injEq] at h
    exact ⟨hg, h.symm⟩
  · rw [List.getElem?_eq_none (by simpa using hg), Option.map_none] at h
    cases h

/-- A start in the levels from the first one's rounds or the rest's. -/
theorem getElem?_roundStarts_cons {logN index A : ℕ} {level next : Whir.Level}
    {rest : List Whir.Level} {g p : ℕ}
    (h : (roundStarts logN index A (level :: next :: rest))[g]? = some p) :
    (g < level.fold ∧ p = g * 3) ∨ (level.fold ≤ g ∧ ∃ p',
      (roundStarts logN (index + 1) (A + level.fold) (next :: rest))[g - level.fold]? = some p' ∧
      p = p' + (level.fold * 3 + (skMidTail logN index (A + level.fold) level next).length)) := by
  simp only [roundStarts] at h
  by_cases hg : g < level.fold
  · rw [List.getElem?_append_left (by simpa using hg)] at h
    exact Or.inl (getElem?_range_mul h)
  · rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_range,
      List.getElem?_map] at h
    obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inr ⟨by omega, p', hp', rfl⟩

theorem skFolds_getElem? : ∀ (n j c : ℕ), j < n → c < 3 →
    (skFolds n)[j * 3 + c]? = skFoldRound[c]?
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, 0, c, _, hc => by
    rw [skFolds_succ, Nat.zero_mul, Nat.zero_add,
      List.getElem?_append_left (by rw [length_skFoldRound]; exact hc)]
  | n + 1, j + 1, c, hj, hc => by
    rw [skFolds_succ, List.getElem?_append_right (by rw [length_skFoldRound]; omega),
      length_skFoldRound, show (j + 1) * 3 + c - 3 = j * 3 + c by omega]
    exact skFolds_getElem? n j c (by omega) hc

theorem getElem?_append_add {β : Type} (l₁ l₂ : List β) (i : ℕ) :
    (l₁ ++ l₂)[l₁.length + i]? = l₂[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- **A fold round's operations at its start**: its two reads, then its sample. -/
theorem skLevels_ops (logN : ℕ) : ∀ (index A : ℕ) (levels : List Whir.Level) (g p : ℕ),
    (roundStarts logN index A levels)[g]? = some p → ∀ c < 3,
      (skLevels logN index A levels)[p + c]? = skFoldRound[c]?
  | _, _, [], g, p, h, _, _ => by simp [roundStarts] at h
  | _, A, [level], g, p, h, c, hc => by
    obtain ⟨hg, rfl⟩ := getElem?_range_mul h
    rw [skLevels, List.getElem?_append_left (by rw [length_skFolds]; omega)]
    exact skFolds_getElem? _ _ _ hg hc
  | index, A, level :: next :: rest, g, p, h, c, hc => by
    rcases getElem?_roundStarts_cons h with ⟨hg, rfl⟩ | ⟨hg, p', hp', rfl⟩
    · rw [skLevels, List.append_assoc, List.getElem?_append_left (by rw [length_skFolds]; omega)]
      exact skFolds_getElem? _ _ _ hg hc
    · rw [skLevels, List.append_assoc, show p' + (level.fold * 3 + (skMidTail logN index (A + level.fold) level next).length)
          + c = (skFolds level.fold).length +
            ((skMidTail logN index (A + level.fold) level next).length + (p' + c)) by
          rw [length_skFolds]; omega,
        getElem?_append_add, getElem?_append_add]
      exact skLevels_ops logN (index + 1) (A + level.fold) (next :: rest) _ p' hp' c hc

/-- **Rounds start three operations apart**, in order. -/
theorem roundStarts_sep (logN : ℕ) : ∀ (index A : ℕ) (levels : List Whir.Level) (g g' p p' : ℕ),
    (roundStarts logN index A levels)[g]? = some p →
    (roundStarts logN index A levels)[g']? = some p' → g < g' → p + 3 ≤ p'
  | _, _, [], g, _, _, _, h, _, _ => by simp [roundStarts] at h
  | _, A, [level], g, g', p, p', h, h', hgg => by
    obtain ⟨-, rfl⟩ := getElem?_range_mul h
    obtain ⟨-, rfl⟩ := getElem?_range_mul h'
    omega
  | index, A, level :: next :: rest, g, g', p, p', h, h', hgg => by
    rcases getElem?_roundStarts_cons h with ⟨hg, rfl⟩ | ⟨hg, q, hq, rfl⟩ <;>
      rcases getElem?_roundStarts_cons h' with ⟨hg', rfl⟩ | ⟨hg', q', hq', rfl⟩
    · omega
    · omega
    · omega
    · have := roundStarts_sep logN (index + 1) (A + level.fold) (next :: rest) _ _ q q' hq hq'
        (by omega)
      omega

/-- A fold round's challenge, read off its events: the third. -/
def decRound (h : List Ev) : Option E := h[2]?.bind Ev.sampleVal

/-- **A round read off a part of a history is read off the history.** -/
theorem decRound_of_take {h : List Ev} {n : ℕ} {r : E} (hd : decRound (h.take n) = some r) :
    decRound h = some r := by
  unfold decRound at hd ⊢
  simp only [List.getElem?_take] at hd
  split_ifs at hd <;> simp_all

/-- A round read off the history is read off a part of it holding the round's three events. -/
theorem decRound_take {h : List Ev} {n p : ℕ} (hn : p + 3 ≤ n) :
    decRound ((h.take n).drop p) = decRound (h.drop p) := by
  have h2 : p + 2 < n := by omega
  unfold decRound
  simp only [List.getElem?_drop, List.getElem?_take, h2, ↓reduceIte]

/-- The first round of a fold history, read by `decFolds`, is `decRound`'s. -/
theorem sample_eq_decRound (h : List Ev) :
    ((h.drop (skRound 3 false).length).take 1).head?.bind Ev.sampleVal = decRound h := by
  unfold decRound
  simp only [List.head?_take, Nat.one_ne_zero, ↓reduceIte, List.head?_drop]
  rfl

/-- **The challenges read off fold rounds' history**, at three events apart. -/
theorem decFolds_get : ∀ {n : ℕ} {h : List Ev} {rs : List E}, decFolds n h = some rs →
    rs.length = n ∧ ∀ j r, rs[j]? = some r → decRound (h.drop (j * 3)) = some r
  | 0, h, rs, hd => by
    simp only [decFolds, Option.some.injEq] at hd
    subst hd
    exact ⟨rfl, fun _ _ h ↦ by simp at h⟩
  | n + 1, h, rs, hd => by
    simp only [decFolds] at hd
    obtain ⟨r, hr, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨rs', hrs', rfl⟩ := Option.map_eq_some_iff.mp hd
    rw [sample_eq_decRound] at hr
    obtain ⟨hl, hget⟩ := decFolds_get hrs'
    refine ⟨by simp [hl], fun j r' hj ↦ ?_⟩
    rcases j with _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simpa using hr
    · simp only [List.getElem?_cons_succ] at hj
      have h1 := hget j r' hj
      rw [List.drop_take] at h1
      have h2 := decRound_of_take h1
      simp only [List.drop_drop] at h2
      convert h2 using 3
      simp [skRound]
      omega

/-- **The trace's rounds sit at the rounds' starts**: the levels' trace has a round per start, read
off the history there. -/
theorem decLevels_rounds (logN : ℕ) : ∀ (index A : ℕ) (levels : List Whir.Level) {h : List Ev}
    {tr : WhirTrace}, decLevels logN index A levels h = some tr →
      (traceRounds tr).length = (roundStarts logN index A levels).length ∧
      ∀ (g : ℕ) (r : E), (traceRounds tr)[g]? = some r →
        ∃ p, (roundStarts logN index A levels)[g]? = some p ∧ decRound (h.drop p) = some r
  | _, _, [], h, tr, hd => by simp [decLevels] at hd
  | _, A, [level], h, tr, hd => by
    simp only [decLevels] at hd
    obtain ⟨rounds, hr, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨folded, -, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨hl, hget⟩ := decFolds_get hr
    refine ⟨by simp [traceRounds, roundStarts, hl], fun g r hg ↦ ?_⟩
    simp only [traceRounds] at hg
    have hglt : g < level.fold := by
      have := (List.getElem?_eq_some_iff.mp hg).1
      omega
    refine ⟨g * 3, by simp [roundStarts, hglt],
      decRound_of_take (n := (skFolds level.fold).length - g * 3) ?_⟩
    rw [← List.drop_take]
    exact hget g r hg
  | index, A, level :: next :: rest, h, tr, hd => by
    simp only [decLevels] at hd
    obtain ⟨rounds, hr, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨tr', htr', rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨hl, hget⟩ := decFolds_get hr
    obtain ⟨hl', hget'⟩ := decLevels_rounds logN (index + 1) (A + level.fold) (next :: rest) htr'
    refine ⟨by simp [traceRounds, roundStarts, hl, hl'], fun g r hg ↦ ?_⟩
    simp only [traceRounds] at hg
    by_cases hglt : g < level.fold
    · rw [List.getElem?_append_left (by omega)] at hg
      refine ⟨g * 3, ?_, decRound_of_take (n := (skFolds level.fold).length - g * 3) ?_⟩
      · simp only [roundStarts]
        rw [List.getElem?_append_left (by simpa using hglt)]
        simp [hglt]
      · rw [← List.drop_take]
        exact hget g r hg
    · rw [List.getElem?_append_right (by omega), hl] at hg
      obtain ⟨p', hp', hdec⟩ := hget' _ r hg
      refine ⟨p' + (level.fold * 3 + (skMidTail logN index (A + level.fold) level next).length),
        ?_, ?_⟩
      · simp only [roundStarts]
        rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_range,
          List.getElem?_map, hp', Option.map_some]
      · rw [List.drop_take] at hdec
        have h2 := decRound_of_take hdec
        simp only [List.drop_drop] at h2
        have hL : (skFolds level.fold).length = level.fold * 3 := length_skFolds _
        convert h2 using 3
        omega

/-- **A round is wholly among the first `n` events exactly when it ends by `n`.** -/
theorem lt_levelsKnown_iff (logN : ℕ) : ∀ (index A : ℕ) (levels : List Whir.Level) (n g p : ℕ),
    (roundStarts logN index A levels)[g]? = some p → (g < levelsKnown logN index A levels n ↔
      p + 3 ≤ n)
  | _, _, [], _, _, _, h => by simp [roundStarts] at h
  | _, A, [level], n, g, p, h => by
    obtain ⟨-, rfl⟩ := getElem?_range_mul h
    rw [levelsKnown, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
    constructor <;> intro h <;> omega
  | index, A, level :: next :: rest, n, g, p, h => by
    rw [levelsKnown, length_skFolds]
    rcases getElem?_roundStarts_cons h with ⟨hg, rfl⟩ | ⟨hg, p', hp', rfl⟩
    · split_ifs with hn
      · rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
        constructor <;> intro h <;> omega
      · constructor <;> intro _ <;> omega
    · have ih := lt_levelsKnown_iff logN (index + 1) (A + level.fold) (next :: rest)
        (n - level.fold * 3 - (skMidTail logN index (A + level.fold) level next).length)
        (g - level.fold) p' hp'
      split_ifs with hn
      · have : n / 3 < level.fold := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        constructor <;> intro _ <;> omega
      · constructor
        · intro hlt
          have := ih.mp (by omega)
          omega
        · intro hle
          have := ih.mpr (by omega)
          omega

end
end LeanVM.Protocol.EndToEnd.Sound
