/-
  LeanVM.Protocol.Whir.Sound.Descent

  A good trace descends to a level-0 list member whose stack is not bad.
-/

module

public import LeanVM.Protocol.Whir.Sound.Spec

/-!
# The descent of a good trace

`traceGood codes 0 (lvl0Pred μ Bad) tr cs` (`Spec`) says that the final polynomial of the trace
does not satisfy level 0's predicate pulled back through every round and level. Unfolding the
pull-backs gives the descent the agreement-set extractor computes:

* `exists_of_not_predFrom`: within a level, a tuple failing the predicate after its rounds has,
  at each round going back, a tuple agreeing with the unfolded word on all of the agreement set
  with the fold, failing the predicate before it, down to a tuple of the level's lanes of degree
  at most `d` agreeing with the level's oracle on at least the threshold `A`.
* `exists_of_traceGood`: across levels, through the polynomial of each next tuple's message
  (`nextPred`), down to level `i`'s lanes.
* `exists_good_candidate`: at level 0, a list member at level 0's threshold, so its stack is a
  candidate of the committed word, and not bad.

The descent as an algorithm (`descendRounds`, `descendTrace`) decodes each round's tuple from the
agreement set with an `ExactDecoder`: the tuple of degree at most `d` agreeing with the word on a
set of more than `d` columns is unique (`exact_unique`), and erasure decoding finds it.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.EndToEnd Polynomial Finset

@[expose] public section

/-- **The descent within a level**: a tuple failing the predicate after the rounds `rs` has a
tuple of `m + |rs|` lanes failing the level's predicate, of degree at most `d` and agreeing with
the oracle on at least `A` columns when `rs` is not empty. -/
theorem exists_of_not_predFrom {n : ℕ} (dom : Fin n ↪ E) (d A : ℕ) (O : ℕ → Fin n → E)
    (B : TPred) :
    ∀ (rs : List E) (m : ℕ) (U : (Fin m → Bool) → E[X]), ¬ predFrom dom d A O rs B m U →
      ∃ k, ∃ T : (Fin k → Bool) → E[X], k = m + rs.length ∧ ¬ B k T ∧
        (rs ≠ [] → DegLE d T ∧ A ≤ (agreeT dom T (rowsOf k O)).card) := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil => intro m U h; exact ⟨m, U, rfl, h, fun h' ↦ absurd rfl h'⟩
  | append_singleton rs r ih =>
    intro m U h
    rw [predFrom_concat] at h
    simp only [pullT, not_imp, not_forall] at h
    obtain ⟨hA, T₁, hd₁, hsub, hT₁⟩ := h
    by_cases hne : rs = []
    · subst hne
      refine ⟨m + 1, T₁, by simp, hT₁, fun _ ↦ ⟨hd₁, ?_⟩⟩
      simp only [foldsA_nil] at hA hsub
      exact hA.trans (card_le_card hsub)
    · obtain ⟨k, T, hk, hT, hrest⟩ := ih (m + 1) T₁ hT₁
      exact ⟨k, T, by rw [hk]; simp; omega, hT, fun _ ↦ hrest hne⟩

/-- Within a level: a tuple failing the predicate after the level's rounds descends to one of the
level's lanes failing it before them, close to the oracle when the level folds. -/
private theorem exists_of_not_roundPred (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Word))
    {i : ℕ} {B : List (ℕ × ℕ × Word) → TPred} {rounds : List E}
    {U : (Fin 0 → Bool) → E[X]} (hlen : rounds.length = (codes i).ℓ)
    (hbad : ¬ roundPred i (codes i) B rounds cs 0 U) :
    ∃ T : (Fin (codes i).ℓ → Bool) → E[X], ¬ B cs (codes i).ℓ T ∧
      (1 ≤ (codes i).ℓ → DegLE (codes i).deg T ∧
        (codes i).A ≤ (agreeT (codes i).dom T (rowsOf (codes i).ℓ (laneO i cs (codes i).n))).card) := by
  obtain ⟨k, T, hk, hT, hrest⟩ := exists_of_not_predFrom (codes i).dom (codes i).deg
    (codes i).A (laneO i cs (codes i).n) (B cs) rounds 0 U hbad
  rw [hlen, zero_add] at hk
  subst hk
  refine ⟨T, hT, fun h1 ↦ hrest ?_⟩
  intro h0; rw [h0] at hlen; simp at hlen; omega

/-- The start tuple of level `i` below the next level's tuple `T'`: the polynomial of `T'`'s
message on level `i`'s variables. -/
noncomputable def midStart (codes : ℕ → LevelCode) (i : ℕ) (T' : Σ k, (Fin k → Bool) → E[X])
    (h : T'.1 = (codes (i + 1)).ℓ ∧ (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ) :
    (Fin 0 → Bool) → E[X] :=
  fun _ ↦ msgPoly (codes i).κ (joinMsg h.2 (msgT (codes (i + 1)).κ (h.1 ▸ T'.2)))

/-- **The descent across levels**: a good trace from level `i` has a tuple of level `i`'s lanes
failing its predicate, of the level's degree and agreeing with its oracle on at least its
threshold when the level folds at least once. -/
theorem exists_of_traceGood (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Word)) :
    ∀ (tr : WhirTrace) (i : ℕ) (B : List (ℕ × ℕ × Word) → TPred), traceGood codes i B tr cs →
      ∃ T : (Fin (codes i).ℓ → Bool) → E[X], ¬ B cs (codes i).ℓ T ∧
        (1 ≤ (codes i).ℓ → DegLE (codes i).deg T ∧
          (codes i).A ≤
            (agreeT (codes i).dom T (rowsOf (codes i).ℓ (laneO i cs (codes i).n))).card) := by
  intro tr
  induction tr with
  | final rounds folded =>
    intro i B h
    obtain ⟨⟨-, hlen, hbad⟩, -⟩ := h
    exact exists_of_not_roundPred codes cs hlen hbad
  | mid rounds rest ih =>
    intro i B h
    obtain ⟨hκ, hlen, h⟩ := h
    obtain ⟨T', hT', -⟩ := ih (i + 1) _ h
    have hbad : ¬ roundPred i (codes i) B rounds cs 0 fun _ ↦
        msgPoly (codes i).κ (joinMsg hκ (msgT (codes (i + 1)).κ T')) := fun hb ↦ hT' fun h' ↦ by
      cases h'
      exact hb
    exact exists_of_not_roundPred codes cs hlen hbad

/-- A good trace has commitments. -/
theorem traceGood_ne_nil (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Word)) :
    ∀ (tr : WhirTrace) (i : ℕ) (B : List (ℕ × ℕ × Word) → TPred), traceGood codes i B tr cs →
      cs ≠ []
  | .final _ _, _, _, h => List.ne_nil_of_length_pos (by have := h.1.1; omega)
  | .mid _ rest, i, _, h => traceGood_ne_nil codes cs rest (i + 1) _ h.2.2

/-- A level-0 tuple at level 0's threshold whose stacks are not all bad has a candidate of the
committed word that is not bad. -/
theorem good_candidate_of_tuple {μ R : ℕ} (P₀ : LevelCode) (hμ : laneBits ≤ μ)
    (hκ : P₀.κ = μ - laneBits) (hR : P₀.R = R) (hℓ : P₀.ℓ = laneBits) (hthr : P₀.deg < P₀.A)
    (Bad : Column μ → Prop) (cs : List (ℕ × ℕ × Word)) (T : (Fin P₀.ℓ → Bool) → E[X])
    (hT : ¬ lvl0Pred μ Bad cs P₀.ℓ T) (hd : DegLE P₀.deg T)
    (hag : P₀.A ≤ (agreeT P₀.dom T (rowsOf P₀.ℓ (laneO 0 cs P₀.n))).card) :
    ∃ q ∈ Candidates μ R P₀.A (wordOf cs 0), ¬ Bad q := by
  obtain ⟨κ, R', ℓ, A, h64, hR1⟩ := P₀
  dsimp only at hκ hR hℓ hthr hT hd hag ⊢
  subst hκ hR hℓ
  obtain ⟨q, hq, hUq⟩ := exists_candidate_of_tuple hμ h64 hthr cs T hd hag
  refine ⟨q, hq, fun hb ↦ hT fun _ q' hq' ↦ ?_⟩
  have : q' = q := eq_of_blockOf_eq hμ fun u ↦ by
    have h1 := hq' ((bitsEquiv laneBits).symm u)
    have h2 := hUq ((bitsEquiv laneBits).symm u)
    rw [Equiv.apply_symm_apply] at h1 h2
    exact h1.symm.trans h2
  rw [this]
  exact hb

/-- **A good trace ends on a good candidate**: at level 0, with level 0's code on the stack's
`μ` variables and `2^6` lanes and its threshold above its degree, some candidate of the committed
word at level 0's threshold is not bad. -/
theorem exists_good_candidate (codes : ℕ → LevelCode) {μ R : ℕ} (hμ : laneBits ≤ μ)
    (hκ₀ : (codes 0).κ = μ - laneBits) (hR₀ : (codes 0).R = R) (hℓ₀ : (codes 0).ℓ = laneBits)
    (hthr : (codes 0).deg < (codes 0).A) (Bad : Column μ → Prop) (tr : WhirTrace)
    (cs : List (ℕ × ℕ × Word)) (h : traceGood codes 0 (lvl0Pred μ Bad) tr cs) :
    ∃ q ∈ Candidates μ R (codes 0).A (wordOf cs 0), ¬ Bad q := by
  obtain ⟨T, hT, hrest⟩ := exists_of_traceGood codes cs tr 0 (lvl0Pred μ Bad) h
  obtain ⟨hd, hag⟩ := hrest (by rw [hℓ₀]; native_decide)
  exact good_candidate_of_tuple (codes 0) hμ hκ₀ hR₀ hℓ₀ hthr Bad cs T hT hd hag

/-! ## The descent as an algorithm -/

/-- **Tuples agreeing on a set are unique** on a set of more than `d` columns. -/
theorem exact_unique {n m : ℕ} {dom : Fin n ↪ E} {Q : (Fin m → Bool) → Fin n → E} {d : ℕ}
    {S : Finset (Fin n)} (hS : d + 1 ≤ S.card) {T T' : (Fin m → Bool) → E[X]}
    (hT : DegLE d T) (hT' : DegLE d T') (hs : S ⊆ agreeT dom T Q) (hs' : S ⊆ agreeT dom T' Q) :
    T = T' := by
  by_contra hne
  have := card_le_card (subset_inter hs hs')
  have := card_agreeT_inter_le dom hT hT' hne Q
  omega

/-- **A decoder of tuples on a set**: on a word and a set of columns, only tuples of degree at
most `d` agreeing with the word on all of the set, and one whenever one exists, the set having
more than `d` columns. -/
structure ExactDecoder where
  /-- The decoder. -/
  dec : ∀ {n m : ℕ}, (Fin n ↪ E) → ℕ → ((Fin (m + 1) → Bool) → Fin n → E) → Finset (Fin n) →
    Option ((Fin (m + 1) → Bool) → E[X])
  /-- It returns only tuples of degree at most `d` agreeing on the set. -/
  sound : ∀ {n m : ℕ} (dom : Fin n ↪ E) (d : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E) S T,
    dec dom d Q S = some T → DegLE d T ∧ S ⊆ agreeT dom T Q
  /-- It returns one whenever one exists on more than `d` columns. -/
  complete : ∀ {n m : ℕ} (dom : Fin n ↪ E) (d : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E) S T,
    d + 1 ≤ S.card → DegLE d T → S ⊆ agreeT dom T Q → (dec dom d Q S).isSome

open Classical in
/-- **The descent within a level**: from a tuple after the rounds `rs`, at each round going back
the tuple of the unfolded word on its agreement set with the fold, if that set reaches the
threshold `A`. -/
noncomputable def descendRounds (D : ExactDecoder) {n : ℕ} (dom : Fin n ↪ E) (d A : ℕ)
    (O : ℕ → Fin n → E) (rs : List E) (m : ℕ) (U : (Fin m → Bool) → E[X]) :
    Option (Σ k, (Fin k → Bool) → E[X]) :=
  match _h : rs.getLast? with
  | none => some ⟨m, U⟩
  | some α =>
    let Q := rowsOf (m + 1) (foldsA rs.dropLast O)
    let S := agreeT dom U (foldQ α Q)
    if A ≤ S.card then
      (D.dec dom d Q S).bind fun T ↦ descendRounds D dom d A O rs.dropLast (m + 1) T
    else none
termination_by rs.length
decreasing_by
  have : rs ≠ [] := fun h0 ↦ by simp [h0] at _h
  simp only [List.length_dropLast]
  have := List.length_pos_of_ne_nil this
  omega

theorem descendRounds_nil (D : ExactDecoder) {n : ℕ} (dom : Fin n ↪ E) (d A : ℕ)
    (O : ℕ → Fin n → E) (m : ℕ) (U : (Fin m → Bool) → E[X]) :
    descendRounds D dom d A O [] m U = some ⟨m, U⟩ := by
  rw [descendRounds]; rfl

theorem descendRounds_concat (D : ExactDecoder) {n : ℕ} (dom : Fin n ↪ E) (d A : ℕ)
    (O : ℕ → Fin n → E) (rs : List E) (α : E) (m : ℕ) (U : (Fin m → Bool) → E[X]) :
    descendRounds D dom d A O (rs ++ [α]) m U =
      if A ≤ (agreeT dom U (foldQ α (rowsOf (m + 1) (foldsA rs O)))).card then
        (D.dec dom d (rowsOf (m + 1) (foldsA rs O))
          (agreeT dom U (foldQ α (rowsOf (m + 1) (foldsA rs O))))).bind
          fun T ↦ descendRounds D dom d A O rs (m + 1) T
      else none := by
  rw [descendRounds]
  split
  · rename_i h; simp at h
  · rename_i α' h
    simp only [List.getLast?_concat, Option.some.injEq] at h
    subst h
    simp only [List.dropLast_concat]

/-- **The algorithm finds the descent**: a tuple failing the predicate after the rounds `rs`, the
threshold above the degree, descends to a tuple of `m + |rs|` lanes failing the level's predicate,
of degree at most `d` and agreeing with the oracle on at least `A` columns when `rs` is not
empty. -/
theorem descendRounds_of_not_predFrom (D : ExactDecoder) {n : ℕ} (dom : Fin n ↪ E) (d A : ℕ)
    (hA : d + 1 ≤ A) (O : ℕ → Fin n → E) (B : TPred) :
    ∀ (rs : List E) (m : ℕ) (U : (Fin m → Bool) → E[X]), ¬ predFrom dom d A O rs B m U →
      ∃ k, ∃ T : (Fin k → Bool) → E[X], descendRounds D dom d A O rs m U = some ⟨k, T⟩ ∧
        k = m + rs.length ∧ ¬ B k T ∧
        (rs ≠ [] → DegLE d T ∧ A ≤ (agreeT dom T (rowsOf k O)).card) := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil =>
    intro m U h
    exact ⟨m, U, descendRounds_nil D dom d A O m U, rfl, h, fun h' ↦ absurd rfl h'⟩
  | append_singleton rs α ih =>
    intro m U h
    rw [predFrom_concat] at h
    simp only [pullT, not_imp, not_forall] at h
    obtain ⟨hA', T₁, hd₁, hsub, hT₁⟩ := h
    obtain ⟨T', hT'⟩ := Option.isSome_iff_exists.mp
      (D.complete dom d _ _ T₁ (hA.trans hA') hd₁ hsub)
    obtain ⟨hd', hsub'⟩ := D.sound dom d _ _ _ hT'
    have hT'eq : T' = T₁ := exact_unique (hA.trans hA') hd' hd₁ hsub' hsub
    subst hT'eq
    rw [descendRounds_concat]
    simp only [hA', ↓reduceIte, hT', Option.bind_some]
    by_cases hne : rs = []
    · subst hne
      rw [descendRounds_nil]
      refine ⟨m + 1, T', rfl, by simp, hT₁, fun _ ↦ ⟨hd', ?_⟩⟩
      simp only [foldsA_nil] at hA' hsub' ⊢
      exact hA'.trans (card_le_card hsub')
    · obtain ⟨k, T, hdesc, hk, hT, hrest⟩ := ih (m + 1) T' hT₁
      exact ⟨k, T, hdesc, by rw [hk]; simp; omega, hT, fun _ ↦ hrest hne⟩

open Classical in
/-- **The descent across levels**: the final polynomial descended through the last level, then at
each level going back the polynomial of the message reached, descended through that level's
rounds. -/
noncomputable def descendTrace (D : ExactDecoder) (codes : ℕ → LevelCode)
    (cs : List (ℕ × ℕ × Word)) : WhirTrace → ℕ → Option (Σ k, (Fin k → Bool) → E[X])
  | .final rounds folded, i => descendRounds D (codes i).dom (codes i).deg (codes i).A
      (laneO i cs (codes i).n) rounds 0 fun _ ↦ polyOf folded
  | .mid rounds rest, i => (descendTrace D codes cs rest (i + 1)).bind fun T' ↦
      if h : T'.1 = (codes (i + 1)).ℓ ∧ (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ then
        descendRounds D (codes i).dom (codes i).deg (codes i).A (laneO i cs (codes i).n) rounds 0
          (midStart codes i T' h)
      else none

/-- **The algorithm descends a good trace**: with every folding level's threshold above its
degree, the descent returns a tuple of level `i`'s lanes failing its predicate, of the level's
degree and agreeing with its oracle on its threshold when it folds. -/
theorem descendTrace_of_traceGood (D : ExactDecoder) (codes : ℕ → LevelCode)
    (cs : List (ℕ × ℕ × Word)) (hthr : ∀ i, 1 ≤ (codes i).ℓ → (codes i).deg + 1 ≤ (codes i).A) :
    ∀ (tr : WhirTrace) (i : ℕ) (B : List (ℕ × ℕ × Word) → TPred), traceGood codes i B tr cs →
      ∃ T : (Fin (codes i).ℓ → Bool) → E[X], descendTrace D codes cs tr i = some ⟨_, T⟩ ∧
        ¬ B cs (codes i).ℓ T ∧
        (1 ≤ (codes i).ℓ → DegLE (codes i).deg T ∧
          (codes i).A ≤
            (agreeT (codes i).dom T (rowsOf (codes i).ℓ (laneO i cs (codes i).n))).card) := by
  have hdesc : ∀ (i : ℕ) (B : List (ℕ × ℕ × Word) → TPred) (rounds : List E)
      (U : (Fin 0 → Bool) → E[X]), rounds.length = (codes i).ℓ →
      ¬ roundPred i (codes i) B rounds cs 0 U →
      ∃ T : (Fin (codes i).ℓ → Bool) → E[X],
        descendRounds D (codes i).dom (codes i).deg (codes i).A (laneO i cs (codes i).n) rounds 0
          U = some ⟨_, T⟩ ∧ ¬ B cs (codes i).ℓ T ∧
        (1 ≤ (codes i).ℓ → DegLE (codes i).deg T ∧ (codes i).A ≤
          (agreeT (codes i).dom T (rowsOf (codes i).ℓ (laneO i cs (codes i).n))).card) := by
    intro i B rounds U hlen hbad
    by_cases h1 : 1 ≤ (codes i).ℓ
    · obtain ⟨k, T, hd, hk, hT, hrest⟩ := descendRounds_of_not_predFrom D (codes i).dom
        (codes i).deg (codes i).A (hthr i h1) (laneO i cs (codes i).n) (B cs) rounds 0 U hbad
      rw [hlen, zero_add] at hk
      subst hk
      refine ⟨T, hd, hT, fun _ ↦ hrest ?_⟩
      intro h0; rw [h0] at hlen; simp at hlen; omega
    · have h0 : rounds = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h0
      have hℓ : (codes i).ℓ = 0 := by simp at hlen; omega
      rw [descendRounds_nil]
      revert hbad h1
      generalize (codes i).ℓ = l at hℓ ⊢
      subst hℓ
      intro h1 hbad
      exact ⟨U, rfl, hbad, fun h ↦ absurd h h1⟩
  intro tr
  induction tr with
  | final rounds folded =>
    intro i B h
    obtain ⟨⟨-, hlen, hbad⟩, -⟩ := h
    exact hdesc i B rounds _ hlen hbad
  | mid rounds rest ih =>
    intro i B h
    obtain ⟨hκ, hlen, h⟩ := h
    obtain ⟨T', hdesc', hT', -⟩ := ih (i + 1) _ h
    have hc : (codes (i + 1)).ℓ = (codes (i + 1)).ℓ ∧
        (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ := ⟨rfl, hκ⟩
    have hbad : ¬ roundPred i (codes i) B rounds cs 0 (midStart codes i ⟨_, T'⟩ hc) :=
      fun hb ↦ hT' fun h' ↦ by
        cases h'
        exact hb
    obtain ⟨T, hd, hT, hrest⟩ := hdesc i B rounds _ hlen hbad
    refine ⟨T, ?_, hT, hrest⟩
    rw [descendTrace, hdesc', Option.bind_some, dite_eq_left hc]
    exact hd

end
end LeanVM.Protocol.Whir.Sound
