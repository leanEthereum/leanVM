/-
  LeanVM.Protocol.Whir.Sound.Lift

  The descent through fold rounds whose challenges the extractor does not know: the lift.
-/

module

public import LeanVM.Protocol.Whir.Sound.Descent

/-!
# The lift

A fold round folds a tuple `T` on `m + 1` lane variables to `foldT α β T`: lane `u` is
`G_u + (α + β X) F_u`, with `G_u`, `F_u` the lanes `(1, u)` and `(0, u)`, as `foldQ` folds a word.
`liftT W` has `W` as its `1` half and zero as its `0` half, so every fold takes it back to `W`.
A tuple whose `0` half is not zero folds to a given tuple at most at one challenge pair
(`foldT_challenge_unique`).

The descent decodes a round's tuple from the next round's and the round's challenges. Where the
challenges are unknown, the extractor lifts instead (`liftsT`):

* `foldT_eq_of_nearT`: a near tuple on a fold's agreement set folds to the tuple it agrees with;
* `decode_eq_liftT`: so the decoded tuple is the lift, unless a tuple of the round's list with a
  nonzero `0` half folds to the next tuple at the round's challenges (`BadPair`);
* `descendRounds_lifts`: the descent through rounds none of which is bad is the descent through the
  rounds before them from the lift;
* `card_badAlpha_le`, `card_badBeta_le`: the challenges `α`, and given `α` the challenges `β`, that
  make a round bad are at most the round's list.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.EndToEnd Polynomial Finset

@[expose] public section

variable {n m : ℕ}

/-! ## The fold of a tuple and the lift -/

/-- **The affine fold of a tuple**: lane `u` is `G_u + (α + β X) F_u`, with `G_u` and `F_u` the
lanes `(1, u)` and `(0, u)`. -/
noncomputable def foldT (α β : E) (T : (Fin (m + 1) → Bool) → E[X]) : (Fin m → Bool) → E[X] :=
  fun u ↦ T (Fin.cons true u) + (C α + C β * X) * T (Fin.cons false u)

/-- **The lift** of a tuple: `W` as its `1` half, zero as its `0` half. -/
noncomputable def liftT (W : (Fin m → Bool) → E[X]) : (Fin (m + 1) → Bool) → E[X] := joinT 0 W

/-- A tuple on no lane variable lifted `u` times. -/
noncomputable def liftsT (W : (Fin 0 → Bool) → E[X]) : (u : ℕ) → (Fin u → Bool) → E[X]
  | 0 => W
  | u + 1 => liftT (liftsT W u)

/-- A tuple whose `0` half is zero is the lift of each of its folds. -/
theorem eq_liftT_foldT {T : (Fin (m + 1) → Bool) → E[X]} (h : ∀ u, T (Fin.cons false u) = 0)
    (α β : E) : T = liftT (foldT α β T) := by
  funext v
  obtain ⟨b, u, rfl⟩ : ∃ b u, v = Fin.cons b u := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
  cases b <;> simp [liftT, foldT, h]

/-- **A tuple with a nonzero `0` half folds to a given tuple at one challenge pair at most.** -/
theorem foldT_challenge_unique {T : (Fin (m + 1) → Bool) → E[X]}
    (hF : ∃ u, T (Fin.cons false u) ≠ 0) {α β α' β' : E} (h : foldT α β T = foldT α' β' T) :
    α = α' ∧ β = β' := by
  obtain ⟨u, hu⟩ := hF
  have h1 := congrFun h u
  simp only [foldT, add_right_inj] at h1
  have h2 : C α + C β * X = C α' + C β' * X := mul_right_cancel₀ hu h1
  have hα : α = α' := by simpa using congrArg (eval 0) h2
  subst hα
  exact ⟨rfl, C_injective (mul_right_cancel₀ X_ne_zero (add_left_cancel h2))⟩

theorem degLE_liftT {d : ℕ} {W : (Fin m → Bool) → E[X]} (hW : DegLE d W) : DegLE d (liftT W) :=
  degLE_joinT (fun _ ↦ by simp) hW

theorem degLE_liftsT {d : ℕ} {W : (Fin 0 → Bool) → E[X]} (hW : DegLE d W) :
    ∀ u, DegLE d (liftsT W u)
  | 0 => hW
  | u + 1 => degLE_liftT (degLE_liftsT hW u)

theorem degLE_foldT {d : ℕ} {T : (Fin (m + 1) → Bool) → E[X]} (hT : DegLE d T) (α β : E) :
    DegLE (d + 1) (foldT α β T) := fun u ↦ by
  have hl : (C α + C β * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  refine (natDegree_add_le _ _).trans (max_le ((hT _).trans (Nat.le_succ d)) ?_)
  refine natDegree_mul_le.trans ?_
  have := hT (Fin.cons false u)
  omega

/-- The fold of a tuple, where it agrees with a word, is the fold of the word. -/
theorem eval_foldT {dom : Fin n ↪ E} {Q : (Fin (m + 1) → Bool) → Fin n → E}
    {T : (Fin (m + 1) → Bool) → E[X]} {x : Fin n} (hx : ∀ v, (T v).eval (dom x) = Q v x)
    (α β : E) (u : Fin m → Bool) : (foldT α β T u).eval (dom x) = foldQ dom α β Q u x := by
  simp [foldT, foldQ, hx]

/-- **A near tuple folds to the tuple it agrees with**: on the agreement set of `W` with the fold
of `Q`, of at least `d + 3` columns, a near tuple of `Q` of degree at most `d` folds to `W`, of
degree at most `d`. -/
theorem foldT_eq_of_nearT {dom : Fin n ↪ E} {d : ℕ} {Q : (Fin (m + 1) → Bool) → Fin n → E}
    {W : (Fin m → Bool) → E[X]} {α β : E} {T : (Fin (m + 1) → Bool) → E[X]} (hW : DegLE d W)
    (hS : d + 3 ≤ (agreeT dom W (foldQ dom α β Q)).card)
    (hT : NearT dom Q d (agreeT dom W (foldQ dom α β Q)) T) : foldT α β T = W := by
  classical
  set S := agreeT dom W (foldQ dom α β Q)
  set G := S.filter fun x ↦ ¬ ∃ v, (T v).eval (dom x) ≠ Q v x
  have hG : d + 2 ≤ G.card := by
    have h1 := card_filter_add_card_filter_not (s := S) fun x ↦ ∃ v, (T v).eval (dom x) ≠ Q v x
    have h2 := hT.2
    simp only [G] at *
    omega
  funext u
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (ι := G) (f := fun x ↦ dom x.1)
    (fun x y h ↦ Subtype.ext (dom.injective h)) (fun x ↦ ?_) ?_
  · obtain ⟨hxS, hx⟩ := mem_filter.mp x.2
    simp only [not_exists, not_not] at hx
    rw [eval_foldT hx]
    exact (((mem_agreeT _ _ _ _).mp hxS) u).symm
  · rw [Fintype.card_coe]
    have := degLE_foldT hT.1 α β u
    have := hW u
    omega

/-! ## A bad round -/

/-- **A bad round**: a tuple of the list of `Q` at threshold `a` and degree `d`, with a nonzero `0`
half, folds to `W` at `(α, β)`. -/
def BadPair (dom : Fin n ↪ E) (d a : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (W : (Fin m → Bool) → E[X]) (α β : E) : Prop :=
  ∃ T, DegLE d T ∧ a ≤ (agreeT dom T Q).card ∧ (∃ u, T (Fin.cons false u) ≠ 0) ∧ foldT α β T = W

/-- **Where the round is not bad, the decoded tuple is the lift.** -/
theorem decode_eq_liftT (D : NearDecoder) {dom : Fin n ↪ E} {d a : ℕ}
    {Q : (Fin (m + 1) → Bool) → Fin n → E} {W : (Fin m → Bool) → E[X]} {α β : E}
    {T : (Fin (m + 1) → Bool) → E[X]} (hW : DegLE d W)
    (hS : d + 3 ≤ (agreeT dom W (foldQ dom α β Q)).card)
    (ha : a ≤ (agreeT dom W (foldQ dom α β Q)).card - 1)
    (hT : D.dec dom d Q (agreeT dom W (foldQ dom α β Q)) = some T)
    (hnb : ¬ BadPair dom d a Q W α β) : T = liftT W := by
  have hN := D.sound dom d Q _ T hT
  have hf := foldT_eq_of_nearT hW hS hN
  by_cases hF : ∃ u, T (Fin.cons false u) ≠ 0
  · exact absurd ⟨T, hN.1, ha.trans (card_agreeT_of_near hN), hF, hf⟩ hnb
  · push Not at hF
    rw [← hf]
    exact eq_liftT_foldT hF α β

open Classical in
/-- **The bad `α`s of a round are at most its list**: each tuple of the list leaves at most one. -/
theorem card_badAlpha_le (dom : Fin n ↪ E) (d a : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (W : (Fin m → Bool) → E[X]) :
    (univ.filter fun α : E ↦ ∃ β, BadPair dom d a Q W α β).card ≤ (tlist dom Q a d).card := by
  classical
  let f : ((Fin (m + 1) → Bool) → E[X]) → E := fun T ↦
    if h : ∃ α β, (∃ u, T (Fin.cons false u) ≠ 0) ∧ foldT α β T = W then h.choose else 0
  refine (card_le_card fun α hα ↦ ?_).trans (card_image_le (s := tlist dom Q a d) (f := f))
  obtain ⟨β, T, hd, hag, hF, hf⟩ := (mem_filter.mp hα).2
  refine mem_image.mpr ⟨T, (mem_tlist _ _ _ _ _).mpr ⟨hd, hag⟩, ?_⟩
  have hex : ∃ α β, (∃ u, T (Fin.cons false u) ≠ 0) ∧ foldT α β T = W := ⟨α, β, hF, hf⟩
  simp only [f, hex, ↓reduceDIte]
  obtain ⟨β', -, hf'⟩ := hex.choose_spec
  exact (foldT_challenge_unique hF (hf'.trans hf.symm)).1

open Classical in
/-- **The bad `β`s of a round at a known `α` are at most its list.** -/
theorem card_badBeta_le (dom : Fin n ↪ E) (d a : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (W : (Fin m → Bool) → E[X]) (α : E) :
    (univ.filter fun β : E ↦ BadPair dom d a Q W α β).card ≤ (tlist dom Q a d).card := by
  classical
  let f : ((Fin (m + 1) → Bool) → E[X]) → E := fun T ↦
    if h : ∃ β, (∃ u, T (Fin.cons false u) ≠ 0) ∧ foldT α β T = W then h.choose else 0
  refine (card_le_card fun β hβ ↦ ?_).trans (card_image_le (s := tlist dom Q a d) (f := f))
  obtain ⟨T, hd, hag, hF, hf⟩ := (mem_filter.mp hβ).2
  refine mem_image.mpr ⟨T, (mem_tlist _ _ _ _ _).mpr ⟨hd, hag⟩, ?_⟩
  have hex : ∃ β, (∃ u, T (Fin.cons false u) ≠ 0) ∧ foldT α β T = W := ⟨β, hF, hf⟩
  simp only [f, hex, ↓reduceDIte]
  obtain ⟨-, hf'⟩ := hex.choose_spec
  exact (foldT_challenge_unique hF (hf'.trans hf.symm)).2

/-! ## The descent through lifted rounds -/

variable (D : NearDecoder) (dom : Fin n ↪ E) (d : ℕ) (thr : ℕ → ℕ) (O : ℕ → Fin n → E)

/-- **No round of `A` is bad** after `known`, the descent from `W` reaching them lifted: round `r`
of `A = B ++ [r] ++ C` is not bad at the lift of `W` through the `j + |C|` rounds after it. -/
def NoBadRounds (known A : List FoldRound) (j : ℕ) (W : (Fin 0 → Bool) → E[X]) : Prop :=
  ∀ (B C : List FoldRound) (r : FoldRound), A = B ++ r :: C →
    ¬ BadPair dom d (thr ((known ++ B).length + 1) - 1)
      (rowsOf (j + C.length + 1) (foldsA dom (known ++ B) O)) (liftsT W (j + C.length))
      r.alpha r.beta

/-- One lifted round: where the last round is not bad, the descent from the lift through it is the
descent from the next lift through the rounds before it. -/
theorem descendRounds_lift_step (known : List FoldRound) (r : FoldRound) (j : ℕ)
    (W : (Fin 0 → Bool) → E[X]) (hW : DegLE d W) (hthr : d + 3 ≤ thr (known.length + 1))
    (hnb : ¬ BadPair dom d (thr (known.length + 1) - 1) (rowsOf (j + 1) (foldsA dom known O))
      (liftsT W j) r.alpha r.beta)
    {x : Σ k, (Fin k → Bool) → E[X]}
    (h : descendRounds D dom d thr O (known ++ [r]) j (liftsT W j) = some x) :
    descendRounds D dom d thr O known (j + 1) (liftsT W (j + 1)) = some x := by
  rw [descendRounds_concat] at h
  split_ifs at h with hA
  obtain ⟨T, hT, h⟩ := Option.bind_eq_some_iff.mp h
  have hTl := decode_eq_liftT D (degLE_liftsT hW j) (hthr.trans hA) (by omega) hT hnb
  rw [hTl] at h
  exact h

/-- **The descent through rounds none of which is bad**, from the lift, is the descent through the
rounds before them from the lift past them. -/
theorem descendRounds_lifts (known : List FoldRound) (W : (Fin 0 → Bool) → E[X]) (hW : DegLE d W) :
    ∀ (A : List FoldRound) (j : ℕ), (∀ i, 1 ≤ i → i ≤ known.length + A.length → d + 3 ≤ thr i) →
      NoBadRounds dom d thr O known A j W →
      ∀ {x : Σ k, (Fin k → Bool) → E[X]},
      descendRounds D dom d thr O (known ++ A) j (liftsT W j) = some x →
      descendRounds D dom d thr O known (j + A.length) (liftsT W (j + A.length)) = some x := by
  intro A
  induction A using List.reverseRecOn with
  | nil => intro j _ _ x h; simpa using h
  | append_singleton A r ih =>
    intro j hthrA hnb x h
    have hlast := hnb A [] r rfl
    simp only [List.length_nil, Nat.add_zero] at hlast
    rw [← List.append_assoc] at h
    have h1 := descendRounds_lift_step D dom d thr O (known ++ A) r j W hW
      (hthrA _ (by omega) (by simp)) hlast h
    have hnb' : NoBadRounds dom d thr O known A (j + 1) W := by
      intro B C r' hA
      have := hnb B (C ++ [r]) r' (by rw [hA]; simp)
      rwa [List.length_append, List.length_singleton, ← Nat.add_assoc,
        Nat.add_right_comm j] at this
    have h2 := ih (j + 1) (fun i h1 h2 ↦ hthrA i h1 (by simp at h2 ⊢; omega)) hnb' h1
    rwa [List.length_append, List.length_singleton, ← Nat.add_assoc, Nat.add_right_comm j]

/-! ## The descent of a trace whose last rounds are unknown -/

/-- The start tuple of level `i` below the next level's tuple `T'`: the polynomial with `T'`'s
message as low part and the high part `high`, as `descendTrace` starts a level with a next one. -/
noncomputable def midStart (codes : ℕ → LevelCode) (i : ℕ) (high : List E)
    (T' : Σ k, (Fin k → Bool) → E[X])
    (h : T'.1 = (codes (i + 1)).ℓ ∧ (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ) :
    (Fin 0 → Bool) → E[X] :=
  fun _ ↦ msgPoly (codes i).κ (joinMsg h.2 (msgT (codes (i + 1)).κ (h.1 ▸ T'.2))) +
    hatE (codes i).κ * polyOf high

open Classical in
/-- **The descent with the rounds from global index `kn` on lifted**: as `descendTrace`, but at
each level the rounds past the first `kn` of the trace are lifted (`liftsT`), the rest decoded. -/
noncomputable def descendTraceL (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Word)) :
    ℕ → WhirTrace → ℕ → Option (Σ k, (Fin k → Bool) → E[X])
  | kn, .final rounds folded, i => descendRounds D (codes i).dom (codes i).deg (codes i).thr
      (laneO i cs (codes i).n) (rounds.take kn) (rounds.length - kn)
      (liftsT (fun _ ↦ polyOf folded) (rounds.length - kn))
  | kn, .mid rounds high rest, i => (descendTraceL codes cs (kn - rounds.length) rest (i + 1)).bind
      fun T' ↦
      if h : T'.1 = (codes (i + 1)).ℓ ∧ (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ then
        descendRounds D (codes i).dom (codes i).deg (codes i).thr (laneO i cs (codes i).n)
          (rounds.take kn) (rounds.length - kn)
          (liftsT (midStart codes i high T' h) (rounds.length - kn))
      else none

/-- **No lifted round of a trace is bad**: at each level, the rounds past the first `kn` are not
bad, from the level's start tuple below the lifted descent of the levels after it. -/
def NoBadTrace (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Word)) :
    ℕ → WhirTrace → ℕ → Prop
  | kn, .final rounds folded, i => NoBadRounds (codes i).dom (codes i).deg (codes i).thr
      (laneO i cs (codes i).n) (rounds.take kn) (rounds.drop kn) 0 (fun _ ↦ polyOf folded)
  | kn, .mid rounds high rest, i => NoBadTrace codes cs (kn - rounds.length) rest (i + 1) ∧
      ∀ T', descendTraceL D codes cs (kn - rounds.length) rest (i + 1) = some T' → ∀ h,
        NoBadRounds (codes i).dom (codes i).deg (codes i).thr (laneO i cs (codes i).n)
          (rounds.take kn) (rounds.drop kn) 0 (midStart codes i high T' h)

/-- **The start tuples have the levels' degrees**: the final polynomial, and at a level with a
next one its start below every next tuple. -/
def StartDegs (codes : ℕ → LevelCode) : WhirTrace → ℕ → Prop
  | .final rounds folded, i => rounds.length = (codes i).ℓ ∧
      DegLE (codes i).deg (fun _ : Fin 0 → Bool ↦ polyOf folded)
  | .mid rounds high rest, i => rounds.length = (codes i).ℓ ∧ StartDegs codes rest (i + 1) ∧
      ∀ T' h, DegLE (codes i).deg (midStart codes i high T' h)

/-- The descent through a level's rounds, the last `kn`-past ones lifted. -/
theorem descendRounds_take_lift (dom : Fin n ↪ E) (d : ℕ) (thr : ℕ → ℕ) (O : ℕ → Fin n → E)
    (rounds : List FoldRound) (hthr : ∀ j, 1 ≤ j → j ≤ rounds.length → d + 3 ≤ thr j) (kn : ℕ)
    (W : (Fin 0 → Bool) → E[X]) (hW : DegLE d W)
    (hnb : NoBadRounds dom d thr O (rounds.take kn) (rounds.drop kn) 0 W)
    {x : Σ k, (Fin k → Bool) → E[X]} (h : descendRounds D dom d thr O rounds 0 W = some x) :
    descendRounds D dom d thr O (rounds.take kn) (rounds.length - kn)
      (liftsT W (rounds.length - kn)) = some x := by
  rw [← List.take_append_drop kn rounds] at h
  have h2 := descendRounds_lifts D dom d thr O (rounds.take kn) W hW (rounds.drop kn) 0
    (fun i h1 h2 ↦ hthr i h1 (by rw [← List.length_append, List.take_append_drop] at h2; exact h2))
    hnb h
  rwa [List.length_drop, Nat.zero_add] at h2

/-- **L2: the lifted descent is the descent** where no lifted round is bad. -/
theorem descendTraceL_eq (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Word))
    (hthr : ∀ i j, 1 ≤ j → j ≤ (codes i).ℓ → (codes i).deg + 3 ≤ (codes i).thr j) :
    ∀ (tr : WhirTrace) (i kn : ℕ) {x : Σ k, (Fin k → Bool) → E[X]},
      NoBadTrace D codes cs kn tr i → StartDegs codes tr i →
      descendTrace D codes cs tr i = some x → descendTraceL D codes cs kn tr i = some x := by
  intro tr
  induction tr with
  | final rounds folded =>
    intro i kn x hnb hdeg h
    exact descendRounds_take_lift D _ _ _ _ rounds (fun j h1 h2 ↦ hthr i j h1 (hdeg.1 ▸ h2)) kn _
      hdeg.2 hnb h
  | mid rounds high rest ih =>
    intro i kn x hnb hdeg h
    obtain ⟨T', hT', h⟩ := Option.bind_eq_some_iff.mp h
    have hL := ih (i + 1) (kn - rounds.length) hnb.1 hdeg.2.1 hT'
    simp only [descendTraceL, hL, Option.bind_some]
    split_ifs at h ⊢ with hc
    exact descendRounds_take_lift D _ _ _ _ rounds (fun j h1 h2 ↦ hthr i j h1 (hdeg.1 ▸ h2)) kn _
      (hdeg.2.2 T' hc) (hnb.2 T' hL hc) h

/-! ## The start tuples' degrees -/

theorem natDegree_le_of_degree_lt {P : E[X]} {k : ℕ} (h : P.degree < (k : ℕ)) :
    P.natDegree ≤ k - 1 := by
  by_cases hP : P = 0
  · simp [hP]
  · have := (natDegree_lt_iff_degree_lt hP).mpr h
    omega

/-- A level's start below a next tuple has the level's degree, its high part the level's length. -/
theorem degLE_midStart (codes : ℕ → LevelCode) (i : ℕ) (high : List E)
    (T' : Σ k, (Fin k → Bool) → E[X])
    (h : T'.1 = (codes (i + 1)).ℓ ∧ (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ)
    (hhigh : high.length = (codes i).ℓ) (hℓ : (codes i).ℓ ≤ 2 ^ 63) :
    DegLE (codes i).deg (midStart codes i high T' h) := fun _ ↦ by
  have hκ := (codes i).κ_lt
  have hp : 1 ≤ 2 ^ (codes i).κ := Nat.one_le_two_pow
  have hm := natDegree_le_of_degree_lt (natDegree_msgPoly_lt (le_of_lt hκ)
    (joinMsg h.2 (msgT (codes (i + 1)).κ (h.1 ▸ T'.2))))
  have hh : (hatE (codes i).κ * polyOf high).natDegree ≤ 2 ^ (codes i).κ - 1 + (codes i).ℓ := by
    rcases Nat.eq_zero_or_pos high.length with h0 | hpos
    · simp [List.length_eq_zero_iff.mp h0, polyOf]
    · have h1 := natDegree_hatE_mul_le hκ (polyOf high)
      have h2 := natDegree_polyOf_le high (by
        rw [hhigh]; exact hℓ.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
      rw [max_eq_left hpos, hhigh] at h2
      omega
  unfold midStart LevelCode.deg
  exact (natDegree_add_le _ _).trans (max_le (by omega) hh)

/-- **A good trace's start tuples have their levels' degrees.** -/
theorem startDegs_of_traceGood (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Word))
    (hℓκ : ∀ i, (codes i).ℓ ≤ 2 ^ (codes i).κ) :
    ∀ (tr : WhirTrace) (i : ℕ) (B : List (ℕ × ℕ × Word) → TPred), traceGood codes i B tr cs →
      StartDegs codes tr i := by
  have hℓ : ∀ i, (codes i).ℓ ≤ 2 ^ 63 := fun i ↦
    (hℓκ i).trans (Nat.pow_le_pow_right (by norm_num) (by have := (codes i).κ_lt; omega))
  intro tr
  induction tr with
  | final rounds folded =>
    intro i B h
    have hlen := h.2
    have hr := h.1.2.1
    have hκ := (codes i).κ_lt
    have hp : 1 ≤ 2 ^ (codes i).κ := Nat.one_le_two_pow
    have h63 : 2 ^ (codes i).κ ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 := natDegree_polyOf_le folded (by
      rw [hlen]; have := hℓ i; have : (2 : ℕ) ^ 64 = 2 ^ 63 + 2 ^ 63 := by norm_num
      omega)
    rw [hlen, max_eq_left (by omega)] at h2
    refine ⟨hr, fun _ ↦ ?_⟩
    simp only [LevelCode.deg]
    omega
  | mid rounds high rest ih =>
    intro i B h
    obtain ⟨hκ, hr, hh, hrest⟩ := h
    exact ⟨hr, ih (i + 1) _ hrest, fun T' h' ↦ degLE_midStart codes i high T' h' hh (hℓ i)⟩

end

end LeanVM.Protocol.Whir.Sound
