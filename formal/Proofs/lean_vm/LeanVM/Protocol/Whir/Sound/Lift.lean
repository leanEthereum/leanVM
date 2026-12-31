/-
  LeanVM.Protocol.Whir.Sound.Lift

  The descent through fold rounds whose challenges the extractor does not know: the lift.
-/

module

public import LeanVM.Protocol.Whir.Sound.Descent

/-!
# The lift

A fold round folds a tuple `T` on `m + 1` lane variables to `foldT α T`: lane `u` is
`(1 − α) F_u + α G_u`, with `F_u`, `G_u` the lanes `(0, u)` and `(1, u)`, as `foldQ` folds a word.
`liftT W` has `W` as both halves, so every fold takes it back to `W`. A tuple whose halves differ
folds to a given tuple at one challenge at most (`foldT_challenge_unique`).

The descent decodes a round's tuple from the next round's and the round's challenge. Where the
challenge is unknown, the extractor lifts instead (`liftsT`):

* `foldT_eq_of_agree`: a tuple agreeing with the word on all of a fold's agreement set folds to
  the tuple it agrees with;
* `decode_eq_liftT`: so the decoded tuple is the lift, unless a tuple of the round's list with
  differing halves folds to the next tuple at the round's challenge (`BadPair`);
* `descendRounds_lifts`: the descent through rounds none of which is bad is the descent through the
  rounds before them from the lift;
* `card_badAlpha_le`: the challenges that make a round bad are at most the round's list.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.EndToEnd Polynomial Finset

@[expose] public section

variable {n m : ℕ}

/-! ## The fold of a tuple and the lift -/

/-- **The fold of a tuple**: lane `u` is `(1 − α) F_u + α G_u`, with `F_u` and `G_u` the lanes
`(0, u)` and `(1, u)`. -/
noncomputable def foldT (α : E) (T : (Fin (m + 1) → Bool) → E[X]) : (Fin m → Bool) → E[X] :=
  fun u ↦ (1 - C α) * T (Fin.cons false u) + C α * T (Fin.cons true u)

/-- **The lift** of a tuple: `W` as both halves. -/
noncomputable def liftT (W : (Fin m → Bool) → E[X]) : (Fin (m + 1) → Bool) → E[X] := joinT W W

/-- A tuple on no lane variable lifted `u` times. -/
noncomputable def liftsT (W : (Fin 0 → Bool) → E[X]) : (u : ℕ) → (Fin u → Bool) → E[X]
  | 0 => W
  | u + 1 => liftT (liftsT W u)

/-- A tuple whose halves are equal is the lift of each of its folds. -/
theorem eq_liftT_foldT {T : (Fin (m + 1) → Bool) → E[X]}
    (h : ∀ u, T (Fin.cons false u) = T (Fin.cons true u)) (α : E) : T = liftT (foldT α T) := by
  funext v
  obtain ⟨b, u, rfl⟩ : ∃ b u, v = Fin.cons b u := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
  cases b <;> simp only [liftT, foldT, joinT_false, joinT_true, h u] <;> ring

/-- **A tuple whose halves differ folds to a given tuple at one challenge at most.** -/
theorem foldT_challenge_unique {T : (Fin (m + 1) → Bool) → E[X]}
    (hF : ∃ u, T (Fin.cons false u) ≠ T (Fin.cons true u)) {α α' : E}
    (h : foldT α T = foldT α' T) : α = α' := by
  obtain ⟨u, hu⟩ := hF
  have h1 := congrFun h u
  simp only [foldT] at h1
  have h2 : C α * (T (Fin.cons true u) - T (Fin.cons false u)) =
      C α' * (T (Fin.cons true u) - T (Fin.cons false u)) := by
    linear_combination h1
  exact C_injective (mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hu)) h2)

theorem degLE_liftT {d : ℕ} {W : (Fin m → Bool) → E[X]} (hW : DegLE d W) : DegLE d (liftT W) :=
  degLE_joinT hW hW

theorem degLE_liftsT {d : ℕ} {W : (Fin 0 → Bool) → E[X]} (hW : DegLE d W) :
    ∀ u, DegLE d (liftsT W u)
  | 0 => hW
  | u + 1 => degLE_liftT (degLE_liftsT hW u)

theorem degLE_foldT {d : ℕ} {T : (Fin (m + 1) → Bool) → E[X]} (hT : DegLE d T) (α : E) :
    DegLE d (foldT α T) := fun u ↦ by
  have h1 : (1 - C α : E[X]) = C (1 - α) := by simp
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [h1]; exact (natDegree_C_mul_le _ _).trans (hT _)
  · exact (natDegree_C_mul_le _ _).trans (hT _)

/-- The fold of a tuple, where it agrees with a word, is the fold of the word. -/
theorem eval_foldT {dom : Fin n ↪ E} {Q : (Fin (m + 1) → Bool) → Fin n → E}
    {T : (Fin (m + 1) → Bool) → E[X]} {x : Fin n} (hx : ∀ v, (T v).eval (dom x) = Q v x)
    (α : E) (u : Fin m → Bool) : (foldT α T u).eval (dom x) = foldQ α Q u x := by
  simp [foldT, foldQ, hx]

/-- **A tuple agreeing on a fold's agreement set folds to the tuple it agrees with**: on the
agreement set of `W` with the fold of `Q`, of more than `d` columns, a tuple of `Q` of degree at
most `d` agreeing with `Q` there folds to `W`, of degree at most `d`. -/
theorem foldT_eq_of_agree {dom : Fin n ↪ E} {d : ℕ} {Q : (Fin (m + 1) → Bool) → Fin n → E}
    {W : (Fin m → Bool) → E[X]} {α : E} {T : (Fin (m + 1) → Bool) → E[X]} (hW : DegLE d W)
    (hS : d + 1 ≤ (agreeT dom W (foldQ α Q)).card) (hT : DegLE d T)
    (hsub : agreeT dom W (foldQ α Q) ⊆ agreeT dom T Q) : foldT α T = W := by
  refine exact_unique hS (degLE_foldT hT α) hW (fun x hx ↦ ?_) subset_rfl
  rw [mem_agreeT]
  intro u
  rw [eval_foldT (fun v ↦ (mem_agreeT _ _ _ _).mp (hsub hx) v)]

/-! ## A bad round -/

/-- **A bad round**: a tuple of the list of `Q` at threshold `a` and degree `d`, with differing
halves, folds to `W` at `α`. -/
def BadPair (dom : Fin n ↪ E) (d a : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (W : (Fin m → Bool) → E[X]) (α : E) : Prop :=
  ∃ T, DegLE d T ∧ a ≤ (agreeT dom T Q).card ∧
    (∃ u, T (Fin.cons false u) ≠ T (Fin.cons true u)) ∧ foldT α T = W

/-- **Where the round is not bad, the decoded tuple is the lift.** -/
theorem decode_eq_liftT (D : ExactDecoder) {dom : Fin n ↪ E} {d a : ℕ}
    {Q : (Fin (m + 1) → Bool) → Fin n → E} {W : (Fin m → Bool) → E[X]} {α : E}
    {T : (Fin (m + 1) → Bool) → E[X]} (hW : DegLE d W)
    (hS : d + 1 ≤ (agreeT dom W (foldQ α Q)).card)
    (ha : a ≤ (agreeT dom W (foldQ α Q)).card)
    (hT : D.dec dom d Q (agreeT dom W (foldQ α Q)) = some T)
    (hnb : ¬ BadPair dom d a Q W α) : T = liftT W := by
  obtain ⟨hd, hsub⟩ := D.sound dom d Q _ T hT
  have hf := foldT_eq_of_agree hW hS hd hsub
  by_cases hF : ∃ u, T (Fin.cons false u) ≠ T (Fin.cons true u)
  · exact absurd ⟨T, hd, ha.trans (card_le_card hsub), hF, hf⟩ hnb
  · push Not at hF
    rw [← hf]
    exact eq_liftT_foldT hF α

open Classical in
/-- **The bad challenges of a round are at most its list**: each tuple of the list leaves at most
one. -/
theorem card_badAlpha_le (dom : Fin n ↪ E) (d a : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (W : (Fin m → Bool) → E[X]) :
    (univ.filter fun α : E ↦ BadPair dom d a Q W α).card ≤ (tlist dom Q a d).card := by
  classical
  let f : ((Fin (m + 1) → Bool) → E[X]) → E := fun T ↦
    if h : ∃ α, (∃ u, T (Fin.cons false u) ≠ T (Fin.cons true u)) ∧ foldT α T = W then h.choose
    else 0
  refine (card_le_card fun α hα ↦ ?_).trans (card_image_le (s := tlist dom Q a d) (f := f))
  obtain ⟨T, hd, hag, hF, hf⟩ := (mem_filter.mp hα).2
  refine mem_image.mpr ⟨T, (mem_tlist _ _ _ _ _).mpr ⟨hd, hag⟩, ?_⟩
  have hex : ∃ α, (∃ u, T (Fin.cons false u) ≠ T (Fin.cons true u)) ∧ foldT α T = W :=
    ⟨α, hF, hf⟩
  simp only [f, hex, ↓reduceDIte]
  exact foldT_challenge_unique hF (hex.choose_spec.2.trans hf.symm)

/-! ## The descent through lifted rounds -/

variable (D : ExactDecoder) (dom : Fin n ↪ E) (d A : ℕ) (O : ℕ → Fin n → E)

/-- **No round of `rs` is bad** after `known`, the descent from `W` reaching them lifted: round
`α` of `rs = B ++ [α] ++ C` is not bad at the lift of `W` through the `j + |C|` rounds after it. -/
def NoBadRounds (known rs : List E) (j : ℕ) (W : (Fin 0 → Bool) → E[X]) : Prop :=
  ∀ (B C : List E) (α : E), rs = B ++ α :: C →
    ¬ BadPair dom d A (rowsOf (j + C.length + 1) (foldsA (known ++ B) O)) (liftsT W (j + C.length))
      α

/-- One lifted round: where the last round is not bad, the descent from the lift through it is the
descent from the next lift through the rounds before it. -/
theorem descendRounds_lift_step (known : List E) (α : E) (j : ℕ) (W : (Fin 0 → Bool) → E[X])
    (hW : DegLE d W) (hA : d + 1 ≤ A)
    (hnb : ¬ BadPair dom d A (rowsOf (j + 1) (foldsA known O)) (liftsT W j) α)
    {x : Σ k, (Fin k → Bool) → E[X]}
    (h : descendRounds D dom d A O (known ++ [α]) j (liftsT W j) = some x) :
    descendRounds D dom d A O known (j + 1) (liftsT W (j + 1)) = some x := by
  rw [descendRounds_concat] at h
  split_ifs at h with hS
  obtain ⟨T, hT, h⟩ := Option.bind_eq_some_iff.mp h
  have hTl := decode_eq_liftT D (degLE_liftsT hW j) (hA.trans hS) hS hT hnb
  rw [hTl] at h
  exact h

/-- **The descent through rounds none of which is bad**, from the lift, is the descent through the
rounds before them from the lift past them. -/
theorem descendRounds_lifts (known : List E) (W : (Fin 0 → Bool) → E[X]) (hW : DegLE d W)
    (hA : d + 1 ≤ A) :
    ∀ (rs : List E) (j : ℕ), NoBadRounds dom d A O known rs j W →
      ∀ {x : Σ k, (Fin k → Bool) → E[X]},
      descendRounds D dom d A O (known ++ rs) j (liftsT W j) = some x →
      descendRounds D dom d A O known (j + rs.length) (liftsT W (j + rs.length)) = some x := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil => intro j _ x h; simpa using h
  | append_singleton rs α ih =>
    intro j hnb x h
    have hlast := hnb rs [] α rfl
    simp only [List.length_nil, Nat.add_zero] at hlast
    rw [← List.append_assoc] at h
    have h1 := descendRounds_lift_step D dom d A O (known ++ rs) α j W hW hA hlast h
    have hnb' : NoBadRounds dom d A O known rs (j + 1) W := by
      intro B C α' hrs
      have := hnb B (C ++ [α]) α' (by rw [hrs]; simp)
      rwa [List.length_append, List.length_singleton, ← Nat.add_assoc,
        Nat.add_right_comm j] at this
    have h2 := ih (j + 1) hnb' h1
    rwa [List.length_append, List.length_singleton, ← Nat.add_assoc, Nat.add_right_comm j]

/-! ## The descent of a trace whose last rounds are unknown -/

open Classical in
/-- **The descent with the rounds from global index `kn` on lifted**: as `descendTrace`, but at
each level the rounds past the first `kn` of the trace are lifted (`liftsT`), the rest decoded. -/
noncomputable def descendTraceL (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Word)) :
    ℕ → WhirTrace → ℕ → Option (Σ k, (Fin k → Bool) → E[X])
  | kn, .final rounds folded, i => descendRounds D (codes i).dom (codes i).deg (codes i).A
      (laneO i cs (codes i).n) (rounds.take kn) (rounds.length - kn)
      (liftsT (fun _ ↦ polyOf folded) (rounds.length - kn))
  | kn, .mid rounds rest, i => (descendTraceL codes cs (kn - rounds.length) rest (i + 1)).bind
      fun T' ↦
      if h : T'.1 = (codes (i + 1)).ℓ ∧ (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ then
        descendRounds D (codes i).dom (codes i).deg (codes i).A (laneO i cs (codes i).n)
          (rounds.take kn) (rounds.length - kn)
          (liftsT (midStart codes i T' h) (rounds.length - kn))
      else none

/-- **No lifted round of a trace is bad**: at each level, the rounds past the first `kn` are not
bad, from the level's start tuple below the lifted descent of the levels after it. -/
def NoBadTrace (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Word)) :
    ℕ → WhirTrace → ℕ → Prop
  | kn, .final rounds folded, i => NoBadRounds (codes i).dom (codes i).deg (codes i).A
      (laneO i cs (codes i).n) (rounds.take kn) (rounds.drop kn) 0 (fun _ ↦ polyOf folded)
  | kn, .mid rounds rest, i => NoBadTrace codes cs (kn - rounds.length) rest (i + 1) ∧
      ∀ T', descendTraceL D codes cs (kn - rounds.length) rest (i + 1) = some T' → ∀ h,
        NoBadRounds (codes i).dom (codes i).deg (codes i).A (laneO i cs (codes i).n)
          (rounds.take kn) (rounds.drop kn) 0 (midStart codes i T' h)

/-- **The start tuples have the levels' degrees**: the final polynomial, and at a level with a
next one its start below every next tuple. -/
def StartDegs (codes : ℕ → LevelCode) : WhirTrace → ℕ → Prop
  | .final rounds folded, i => rounds.length = (codes i).ℓ ∧
      DegLE (codes i).deg (fun _ : Fin 0 → Bool ↦ polyOf folded)
  | .mid rounds rest, i => rounds.length = (codes i).ℓ ∧ StartDegs codes rest (i + 1) ∧
      ∀ T' h, DegLE (codes i).deg (midStart codes i T' h)

/-- The descent through a level's rounds, the last `kn`-past ones lifted. -/
theorem descendRounds_take_lift (dom : Fin n ↪ E) (d A : ℕ) (O : ℕ → Fin n → E)
    (rounds : List E) (hA : d + 1 ≤ A) (kn : ℕ) (W : (Fin 0 → Bool) → E[X]) (hW : DegLE d W)
    (hnb : NoBadRounds dom d A O (rounds.take kn) (rounds.drop kn) 0 W)
    {x : Σ k, (Fin k → Bool) → E[X]} (h : descendRounds D dom d A O rounds 0 W = some x) :
    descendRounds D dom d A O (rounds.take kn) (rounds.length - kn)
      (liftsT W (rounds.length - kn)) = some x := by
  rw [← List.take_append_drop kn rounds] at h
  have h2 := descendRounds_lifts D dom d A O (rounds.take kn) W hW hA (rounds.drop kn) 0 hnb h
  rwa [List.length_drop, Nat.zero_add] at h2

/-- **The lifted descent is the descent** where no lifted round is bad. -/
theorem descendTraceL_eq (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Word))
    (hthr : ∀ i, 1 ≤ (codes i).ℓ → (codes i).deg + 1 ≤ (codes i).A) :
    ∀ (tr : WhirTrace) (i kn : ℕ) {x : Σ k, (Fin k → Bool) → E[X]},
      NoBadTrace D codes cs kn tr i → StartDegs codes tr i →
      descendTrace D codes cs tr i = some x → descendTraceL D codes cs kn tr i = some x := by
  have hlev : ∀ (i : ℕ) (rounds : List E) (kn : ℕ) (W : (Fin 0 → Bool) → E[X]),
      rounds.length = (codes i).ℓ → DegLE (codes i).deg W →
      NoBadRounds (codes i).dom (codes i).deg (codes i).A (laneO i cs (codes i).n)
        (rounds.take kn) (rounds.drop kn) 0 W → ∀ {x : Σ k, (Fin k → Bool) → E[X]},
      descendRounds D (codes i).dom (codes i).deg (codes i).A (laneO i cs (codes i).n) rounds 0 W =
        some x →
      descendRounds D (codes i).dom (codes i).deg (codes i).A (laneO i cs (codes i).n)
        (rounds.take kn) (rounds.length - kn) (liftsT W (rounds.length - kn)) = some x := by
    intro i rounds kn W hlen hW hnb x h
    by_cases h1 : 1 ≤ (codes i).ℓ
    · exact descendRounds_take_lift D _ _ _ _ rounds (hthr i h1) kn W hW hnb h
    · have h0 : rounds = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h0
      rw [List.take_nil, List.length_nil, Nat.zero_sub]
      exact h
  intro tr
  induction tr with
  | final rounds folded =>
    intro i kn x hnb hdeg h
    exact hlev i rounds kn _ hdeg.1 hdeg.2 hnb h
  | mid rounds rest ih =>
    intro i kn x hnb hdeg h
    obtain ⟨T', hT', h⟩ := Option.bind_eq_some_iff.mp h
    have hL := ih (i + 1) (kn - rounds.length) hnb.1 hdeg.2.1 hT'
    simp only [descendTraceL, hL, Option.bind_some]
    split_ifs at h ⊢ with hc
    exact hlev i rounds kn _ hdeg.1 (hdeg.2.2 T' hc) (hnb.2 T' hL hc) h

/-! ## The start tuples' degrees -/

/-- A level's start below a next tuple has the level's degree. -/
theorem degLE_midStart (codes : ℕ → LevelCode) (i : ℕ) (T' : Σ k, (Fin k → Bool) → E[X])
    (h : T'.1 = (codes (i + 1)).ℓ ∧ (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ) :
    DegLE (codes i).deg (midStart codes i T' h) := fun _ ↦ by
  have hκ := (codes i).κ_lt
  have hm := natDegree_le_of_degree_lt (natDegree_msgPoly_lt (le_of_lt hκ)
    (joinMsg h.2 (msgT (codes (i + 1)).κ (h.1 ▸ T'.2))))
  exact hm

/-- **A good trace's start tuples have their levels' degrees.** -/
theorem startDegs_of_traceGood (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Word)) :
    ∀ (tr : WhirTrace) (i : ℕ) (B : List (ℕ × ℕ × Word) → TPred), traceGood codes i B tr cs →
      StartDegs codes tr i := by
  intro tr
  induction tr with
  | final rounds folded =>
    intro i B h
    have hlen := h.2
    have hr := h.1.2.1
    have hκ := (codes i).κ_lt
    have hp : 1 ≤ 2 ^ (codes i).κ := Nat.one_le_two_pow
    have h2 := natDegree_polyOf_le folded (by
      rw [hlen]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [hlen, max_eq_left hp] at h2
    refine ⟨hr, fun _ ↦ ?_⟩
    simp only [LevelCode.deg]
    omega
  | mid rounds rest ih =>
    intro i B h
    obtain ⟨hκ, hr, hrest⟩ := h
    exact ⟨hr, ih (i + 1) _ hrest, fun T' h' ↦ degLE_midStart codes i T' h'⟩

end

end LeanVM.Protocol.Whir.Sound
