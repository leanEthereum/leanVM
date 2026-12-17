module

public import LeanVM.Privacy.Stopped

/-!
# Labelled queries, programmed replies and the world `W1`

The native layer (`doc/zk/recursion/paper/10-native.md`) compares worlds that answer the
queries of the prover and of the observer differently. This module states the comparisons
for any querier, with no reference to the specification.

**Labelled queriers.** An `LQuerier L α β` is a `Querier α β` whose forward queries carry a
label of `L`, such as the role of a call in an attempt. `LQuerier.forget` drops the labels and
`LQuerier.forget_bind` says it commutes with sequencing.

**Programmed replies (N.2.5, N.3.2).** `LQuerier.world prog P q σ bad k` answers the queries
of `q` from the record `σ` (pairs, the latest first) when the record determines them, and with
an independent uniform state otherwise, recording each new exchange, then hands the value, the
final record and a flag to the continuation `k`. A forward query whose label `P` selects is
*programmed*. When the record already determines a programmed query, the flag is raised; with
`prog = false` the query is answered from the record, and with `prog = true` it gets an
independent uniform state that is not recorded, as the independent tape experiment answers a
programmed call that is not fresh. The two worlds agree until the flag is raised, so their
distance is at most the probability of the flag (`LQuerier.tv_world_le_bad`), which is the
same in both (`LQuerier.flag_world_false`). With `prog = false` the world is the memoized
querier answered independently with its record (`LQuerier.world_false`), hence
`Querier.memo.indep` for a continuation that returns the value (`LQuerier.world_false_fixed`).

**The world `W1` (N.2.3, N.2.4).** `Querier.W1 q k` answers the memoized `q` independently,
keeps its record, and runs the continuation `k` against the lazy completion of the record when
the record is a partial injection (`Querier.Distinct`), against an independent uniform
permutation otherwise; it tags the outcome with that test. Against one uniform permutation,
`q` followed by `k` gives each outcome at least its mass in `W1` with a partial injection
(`Querier.W1_inj_le_perm`), and at most `∏ i < n, (1 - i / N)⁻¹` times it when `q` makes at
most `n ≤ N` queries (`Querier.perm_le_W1`). Both directions hold for forward and inverse
queries of `q`.
-/

@[expose] public section

namespace LeanVM.Privacy

universe u

/-- A computation asking adaptive forward and inverse queries of one permutation of `α`, each
forward query carrying a label of `L`, and returning a value of `β`. -/
inductive LQuerier (L α β : Type u) : Type u
  /-- Return a value. -/
  | done (b : β) : LQuerier L α β
  /-- Ask the image of `x` under the label `ℓ`, then continue with the answer. -/
  | forward (ℓ : L) (x : α) (next : α → LQuerier L α β) : LQuerier L α β
  /-- Ask the preimage of `y`, then continue with the answer. -/
  | inverse (y : α) (next : α → LQuerier L α β) : LQuerier L α β

namespace LQuerier

variable {L α β γ δ : Type u}

/-- Continue every leaf with another labelled querier. -/
protected def bind : LQuerier L α β → (β → LQuerier L α γ) → LQuerier L α γ
  | done b, k => k b
  | forward ℓ x f, k => forward ℓ x fun y ↦ (f y).bind k
  | inverse y f, k => inverse y fun x ↦ (f x).bind k

/-- Labelled queriers form a monad: `pure` returns, `bind` continues every leaf. -/
instance : Monad (LQuerier L α) where
  pure := done
  bind := LQuerier.bind

/-- Continuing with the leaves themselves changes nothing. -/
theorem bind_done (q : LQuerier L α β) : q.bind done = q := by
  induction q with
  | done b => rfl
  | forward ℓ x f ih => exact congrArg (forward ℓ x) (funext ih)
  | inverse y f ih => exact congrArg (inverse y) (funext ih)

/-- Two successive continuations are one continuation. -/
theorem bind_assoc (q : LQuerier L α β) (k : β → LQuerier L α γ) (l : γ → LQuerier L α δ) :
    (q.bind k).bind l = q.bind fun b ↦ (k b).bind l := by
  induction q with
  | done b => rfl
  | forward ℓ x f ih => exact congrArg (forward ℓ x) (funext ih)
  | inverse y f ih => exact congrArg (inverse y) (funext ih)

/-- The monad laws hold. -/
instance : LawfulMonad (LQuerier L α) := LawfulMonad.mk' (LQuerier L α)
  (id_map := fun q ↦ bind_done q)
  (pure_bind := fun _ _ ↦ rfl)
  (bind_assoc := bind_assoc)

/-- Binding in the monad is `LQuerier.bind`. -/
@[simp] theorem bind_eq (q : LQuerier L α β) (k : β → LQuerier L α γ) : q >>= k = q.bind k :=
  rfl

/-- Returning in the monad is `done`. -/
@[simp] theorem pure_eq (b : β) : (pure b : LQuerier L α β) = done b := rfl

/-- The querier with the labels dropped. -/
def forget : LQuerier L α β → Querier α β
  | done b => .done b
  | forward _ x f => .forward x fun y ↦ (f y).forget
  | inverse y f => .inverse y fun x ↦ (f x).forget

/-- Dropping the labels commutes with sequencing. -/
theorem forget_bind (q : LQuerier L α β) (k : β → LQuerier L α γ) :
    (q >>= k).forget = q.forget >>= fun b ↦ (k b).forget := by
  induction q with
  | done b => rfl
  | forward ℓ x f ih => exact congrArg (Querier.forward x) (funext ih)
  | inverse y f ih => exact congrArg (Querier.inverse y) (funext ih)

end LQuerier

noncomputable section

variable {α β γ : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
variable {Z : Type*} [Fintype Z]

/-! ## Independent replies with a record -/

namespace Querier

/-- **Independent replies with a record.** Every query of `q` gets an independent uniform
state; the exchanges are added to the record `σ`, the latest first, and the continuation `k`
receives the value and the final record. -/
def withRecord : Querier α β → List (α × α) → (β → List (α × α) → Law Z) → Law Z
  | done b, σ, k => k b σ
  | forward x f, σ, k => step (uniform α) fun y ↦ (f y).withRecord ((x, y) :: σ) k
  | inverse y f, σ, k => step (uniform α) fun x ↦ (f x).withRecord ((x, y) :: σ) k

omit [DecidableEq α] in
/-- With a continuation that returns the value, independent replies with a record are
independent replies. -/
theorem withRecord_fixed [Fintype β] [DecidableEq β] (q : Querier α β) (σ : List (α × α)) :
    q.withRecord σ (fun b _ ↦ fixed b) = q.indep := by
  induction q generalizing σ with
  | done b => rfl
  | forward x f ih => exact congrArg (step (uniform α)) (funext fun y ↦ ih y _)
  | inverse y f ih => exact congrArg (step (uniform α)) (funext fun x ↦ ih x _)

end Querier

/-! ## Programmed replies -/

namespace LQuerier

variable {L : Type u}

/-- **The world with programmed labels.** A query that the record `σ` determines is answered
from it, a forward query by the latest pair with its input and an inverse query by the latest
pair with its output, as `Querier.memoAt` does; any other query gets an independent uniform
state and its exchange is recorded. A forward query whose label `P` selects and that the record
determines raises the flag; with `prog = true` it gets an independent uniform state instead,
not recorded. The continuation `k` receives the value, the final record and the flag. -/
def world (prog : Bool) (P : L → Bool) :
    LQuerier L α β → List (α × α) → Bool → (β → List (α × α) → Bool → Law Z) → Law Z
  | done b, σ, bad, k => k b σ bad
  | forward ℓ x f, σ, bad, k =>
    match σ.find? (fun p ↦ p.1 = x) with
    | some p =>
      if prog && P ℓ then step (uniform α) fun y ↦ (f y).world prog P σ true k
      else (f p.2).world prog P σ (bad || P ℓ) k
    | none => step (uniform α) fun y ↦ (f y).world prog P ((x, y) :: σ) bad k
  | inverse y f, σ, bad, k =>
    match σ.find? (fun p ↦ p.2 = y) with
    | some p => (f p.1).world prog P σ bad k
    | none => step (uniform α) fun x ↦ (f x).world prog P ((x, y) :: σ) bad k

/-- A kernel that ignores its input is its row. -/
private theorem step_ignore {X Y : Type*} [Fintype X] [Fintype Y] (p : Law X) (q : Law Y) :
    step p (fun _ ↦ q) = q :=
  Law.ext_mass fun y ↦ by simp only [step, ← Finset.sum_mul, p.total, one_mul]

/-- A law is at distance zero from itself. -/
private theorem tv_self {X : Type*} [Fintype X] (p : Law X) : tv p p = 0 := by
  simp [tv]

/-- A raised flag stays raised. -/
theorem world_flag (prog : Bool) (P : L → Bool) (q : LQuerier L α β) (σ : List (α × α)) :
    q.world prog P σ true (fun _ _ bad ↦ fixed bad) = fixed true := by
  induction q generalizing σ with
  | done b => rfl
  | forward ℓ x f ih =>
    cases h : σ.find? (fun p ↦ p.1 = x) with
    | some p =>
      simp only [world, h, Bool.true_or]
      split
      · simp only [ih, step_ignore]
      · exact ih p.2 σ
    | none =>
      simp only [world, h, ih, step_ignore]
  | inverse y f ih =>
    cases h : σ.find? (fun p ↦ p.2 = y) with
    | some p => simp only [world, h, ih]
    | none => simp only [world, h, ih, step_ignore]

/-- **Programmed replies agree until the flag.** For every continuation, the world that answers
a determined programmed query from the record and the world that answers it independently are
within the probability that a programmed query is determined, computed in the second world. -/
theorem tv_world_le_bad (P : L → Bool) (q : LQuerier L α β) (σ : List (α × α)) (bad : Bool)
    (k : β → List (α × α) → Bool → Law Z) :
    tv (q.world false P σ bad k) (q.world true P σ bad k) ≤
      (q.world true P σ bad (fun _ _ b ↦ fixed b)).mass true := by
  induction q generalizing σ bad with
  | done b =>
    rw [world, world, tv_self]
    exact (fixed bad).nonneg true
  | forward ℓ x f ih =>
    cases h : σ.find? (fun p ↦ p.1 = x) with
    | some p =>
      cases hP : P ℓ with
      | true =>
        simp only [world, h, hP, Bool.and_true, Bool.false_eq_true, ↓reduceIte, world_flag,
          step_ignore]
        simpa [fixed] using tv_le_one _ _
      | false =>
        simp only [world, h, hP, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
        exact ih p.2 σ bad
    | none =>
      simp only [world, h]
      refine (tv_mixture _ _ _).trans ?_
      exact Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (ih y _ bad) ((uniform α).nonneg y)
  | inverse y f ih =>
    cases h : σ.find? (fun p ↦ p.2 = y) with
    | some p =>
      simp only [world, h]
      exact ih p.1 σ bad
    | none =>
      simp only [world, h]
      refine (tv_mixture _ _ _).trans ?_
      exact Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (ih x _ bad) ((uniform α).nonneg x)

/-- The flag has the same probability in both worlds: they agree until it is raised. -/
theorem flag_world_false (P : L → Bool) (q : LQuerier L α β) (σ : List (α × α))
    (bad : Bool) :
    (q.world false P σ bad (fun _ _ b ↦ fixed b)).mass true =
      (q.world true P σ bad (fun _ _ b ↦ fixed b)).mass true := by
  induction q generalizing σ bad with
  | done b => rfl
  | forward ℓ x f ih =>
    cases h : σ.find? (fun p ↦ p.1 = x) with
    | some p =>
      cases hP : P ℓ with
      | true =>
        simp only [world, h, hP, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Bool.or_true,
          world_flag, step_ignore]
      | false =>
        simp only [world, h, hP, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
        exact ih p.2 σ bad
    | none =>
      simp only [world, h]
      exact Finset.sum_congr rfl fun y _ ↦ congrArg ((uniform α).mass y * ·) (ih y _ bad)
  | inverse y f ih =>
    cases h : σ.find? (fun p ↦ p.2 = y) with
    | some p =>
      simp only [world, h]
      exact ih p.1 σ bad
    | none =>
      simp only [world, h]
      exact Finset.sum_congr rfl fun x _ ↦ congrArg ((uniform α).mass x * ·) (ih x _ bad)

/-- **Without programming, the world is the memoized querier answered independently.** For a
continuation that ignores the flag, answering determined queries from the record and the others
independently is answering the memoized querier from the record independently. -/
theorem world_false (P : L → Bool) (q : LQuerier L α β) (σ : List (α × α)) (bad : Bool)
    (k : β → List (α × α) → Law Z) :
    q.world false P σ bad (fun b σ' _ ↦ k b σ') = (q.forget.memoAt σ).withRecord σ k := by
  induction q generalizing σ bad with
  | done b => rfl
  | forward ℓ x f ih =>
    cases h : σ.find? (fun p ↦ p.1 = x) with
    | some p =>
      simp only [world, forget, Querier.memoAt, h, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      exact ih p.2 σ _
    | none =>
      simp only [world, forget, Querier.memoAt, h, Querier.withRecord]
      exact congrArg (step (uniform α)) (funext fun y ↦ ih y _ bad)
  | inverse y f ih =>
    cases h : σ.find? (fun p ↦ p.2 = y) with
    | some p =>
      simp only [world, forget, Querier.memoAt, h]
      exact ih p.1 σ bad
    | none =>
      simp only [world, forget, Querier.memoAt, h, Querier.withRecord]
      exact congrArg (step (uniform α)) (funext fun x ↦ ih x _ bad)

/-- Without programming and with a continuation that returns the value, the world is the
memoized querier answered independently, `Querier.memo.indep`. -/
theorem world_false_fixed [Fintype β] [DecidableEq β] (P : L → Bool) (q : LQuerier L α β)
    (bad : Bool) :
    q.world false P [] bad (fun b _ _ ↦ fixed b) = q.forget.memo.indep := by
  rw [world_false P q [] bad (fun b _ ↦ fixed b), Querier.memo, Querier.withRecord_fixed]

end LQuerier

/-! ## The world `W1` -/

namespace Querier

/-- A record is a partial injection: its inputs are distinct and its outputs are distinct. -/
def Distinct (σ : List (α × α)) : Prop :=
  (σ.map Prod.fst).Nodup ∧ (σ.map Prod.snd).Nodup

/-- Being a partial injection is decidable. -/
instance (σ : List (α × α)) : Decidable (Distinct σ) :=
  inferInstanceAs (Decidable (_ ∧ _))

omit [Fintype α] [DecidableEq α] [Nonempty α] in
/-- A new pair keeps a record a partial injection exactly when its input and its output are
new. -/
theorem distinct_cons {x y : α} {σ : List (α × α)} :
    Distinct ((x, y) :: σ) ↔ x ∉ σ.map Prod.fst ∧ y ∉ σ.map Prod.snd ∧ Distinct σ := by
  simp only [Distinct, List.map_cons, List.nodup_cons]
  tauto

variable [Fintype γ] [DecidableEq γ]

/-- The continuation of `W1` after the record `σ`: the lazy completion of `σ` if it is a
partial injection, an independent uniform permutation otherwise, the outcome tagged with the
test. -/
def completeW1 (k : β → Querier α γ) (b : β) (σ : List (α × α)) : Law (γ × Bool) :=
  if Distinct σ then step ((k b).lazy σ) fun c ↦ fixed (c, true)
  else step ((k b).lazy []) fun c ↦ fixed (c, false)

/-- **The world `W1`** (N.2.3). The memoized querier `q` gets independent uniform replies and
keeps its record; the continuation `k` then runs against the lazy completion of the record if
it is a partial injection, and against an independent uniform permutation otherwise. The
outcome is tagged with whether the record is a partial injection. -/
def W1 (q : Querier α β) (k : β → Querier α γ) : Law (γ × Bool) :=
  q.memo.withRecord [] (completeW1 k)

/-- Tagging every outcome of a law with one flag puts its mass on that flag. -/
private theorem mass_tag {Y : Type*} [Fintype Y] [DecidableEq Y] (p : Law Y) (t t' : Bool)
    (c : Y) : (step p fun c ↦ fixed (c, t)).mass (c, t') = if t = t' then p.mass c else 0 := by
  simp only [step, fixed, Prod.mk.injEq]
  by_cases h : t = t'
  · simp [h]
  · simp [h]

/-- The mass of `W1`'s continuation on a partial injection. -/
private theorem completeW1_mass (k : β → Querier α γ) (b : β) (σ : List (α × α)) (c : γ) :
    (completeW1 k b σ).mass (c, true) = if Distinct σ then ((k b).lazy σ).mass c else 0 := by
  unfold completeW1
  split_ifs <;> simp [mass_tag]

/-- From a record that is no partial injection, no outcome is tagged as one. -/
private theorem withRecord_not_distinct (k : β → Querier α γ) (q : Querier α β)
    {σ : List (α × α)} (hσ : ¬Distinct σ) (c : γ) :
    (q.withRecord σ (completeW1 k)).mass (c, true) = 0 := by
  induction q generalizing σ with
  | done b => simp [withRecord, completeW1_mass, hσ]
  | forward x f ih =>
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [ih y fun h ↦ hσ (distinct_cons.mp h).2.2, mul_zero]
  | inverse y f ih =>
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [ih x fun h ↦ hσ (distinct_cons.mp h).2.2, mul_zero]

/-- One fresh query, lower side: a uniform reply weighs each unused answer no more than a
reply uniform among the unused answers. -/
private theorem lower_step (s : Finset α) (W V : α → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hV : ∀ z, 0 ≤ V z) (hs : ∀ z ∈ s, W z = 0) (h : ∀ z ∉ s, W z ≤ V z) :
    ∑ z, (uniform α).mass z * W z ≤ ∑ z, (uniformOn sᶜ).mass z * V z := by
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hz : z ∈ s
  · rw [hs z hz, mul_zero]
    exact mul_nonneg ((uniformOn sᶜ).nonneg z) (hV z)
  · have hne : (sᶜ).Nonempty := ⟨z, Finset.mem_compl.mpr hz⟩
    have hw : (uniform α).mass z ≤ (uniformOn sᶜ).mass z := by
      simp only [uniformOn_mass hne, Finset.mem_compl, hz, not_false_eq_true, ↓reduceIte]
      exact inv_anti₀ (Nat.cast_pos.mpr hne.card_pos) (by exact_mod_cast Finset.card_le_univ _)
    exact mul_le_mul hw (h z hz) (hW z) ((uniformOn sᶜ).nonneg z)


/-- One fresh query, upper side: a reply uniform among the answers outside `s`, with `s` of at
most `k < N` elements, weighs each of them at most `N / (N - k)` times a uniform reply. -/
private theorem upper_step (s : Finset α) {k : ℕ} (hs : s.card ≤ k)
    (hk : k < Fintype.card α) (W V : α → ℝ) (hW : ∀ z, 0 ≤ W z) {P : ℝ} (hP : 0 ≤ P)
    (h : ∀ z ∉ s, V z ≤ P * W z) :
    ∑ z, (uniformOn sᶜ).mass z * V z ≤
      (P * ((Fintype.card α : ℝ) / (Fintype.card α - k))) * ∑ z, (uniform α).mass z * W z := by
  have hN : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (sᶜ).Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
  have hpos : (0 : ℝ) < Fintype.card α - k := sub_pos.mpr (by exact_mod_cast hk)
  have hle : (Fintype.card α : ℝ) - k ≤ (sᶜ).card := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ s)]
    exact sub_le_sub_left (by exact_mod_cast hs) _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hr : P * ((Fintype.card α : ℝ) / (Fintype.card α - k)) * ((uniform α).mass z * W z) =
      ((Fintype.card α : ℝ) - k)⁻¹ * (P * W z) := by
    show P * ((Fintype.card α : ℝ) / (Fintype.card α - k)) *
      ((Fintype.card α : ℝ)⁻¹ * W z) = _
    rw [div_eq_mul_inv]
    calc _ = ((Fintype.card α : ℝ) * (Fintype.card α : ℝ)⁻¹) *
          (((Fintype.card α : ℝ) - k)⁻¹ * (P * W z)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hN.ne', one_mul]
  rw [hr, uniformOn_mass hne]
  by_cases hz : z ∈ s
  · simp only [Finset.mem_compl, hz, not_true_eq_false, ↓reduceIte, zero_mul]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (mul_nonneg hP (hW z))
  · simp only [Finset.mem_compl, hz, not_false_eq_true, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_left (h z hz) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ hpos hle) (mul_nonneg hP (hW z)))

omit [DecidableEq α] [Nonempty α] in
/-- Each factor `N / (N - k - i)` is at least one while `k + n ≤ N`. -/
private theorem one_le_prod {k n : ℕ} (h : k + n ≤ Fintype.card α) :
    (1 : ℝ) ≤ ∏ i ∈ Finset.range n, (Fintype.card α : ℝ) / (Fintype.card α - (k + i)) := by
  refine Finset.one_le_prod₀ fun i hi ↦ ?_
  have hi' : k + i < Fintype.card α := by
    have := Finset.mem_range.mp hi
    omega
  rw [one_le_div (sub_pos.mpr (by exact_mod_cast hi'))]
  exact sub_le_self _ (by positivity)

omit [DecidableEq α] [Nonempty α] in
/-- The product of the factors `N / (N - k - i)` over `i ≤ m`: the first factor, then the
product from `k + 1`. -/
private theorem prod_succ (k m : ℕ) :
    ∏ i ∈ Finset.range (m + 1), (Fintype.card α : ℝ) / (Fintype.card α - (k + i)) =
      (∏ i ∈ Finset.range m, (Fintype.card α : ℝ) / (Fintype.card α - ((k + 1 : ℕ) + i))) *
        ((Fintype.card α : ℝ) / (Fintype.card α - k)) := by
  rw [Finset.prod_range_succ']
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring_nf
  · simp

/-- From a partial injection `σ`, a querier asking no determined question, followed by `k`
against the lazy permutation, gives each outcome at least its mass under independent replies
with a partial injection. -/
private theorem withRecord_le_lazy (k : β → Querier α γ) (q : Querier α β) {σ : List (α × α)}
    (hf : q.Fresh σ) (hσ : Distinct σ) (c : γ) :
    (q.withRecord σ (completeW1 k)).mass (c, true) ≤ ((q >>= k).lazy σ).mass c := by
  induction q generalizing σ with
  | done b =>
    show (completeW1 k b σ).mass (c, true) ≤ ((k b).lazy σ).mass c
    simp only [completeW1_mass, hσ, ↓reduceIte, le_refl]
  | forward x f ih =>
    show (step (uniform α) fun y ↦ (f y).withRecord ((x, y) :: σ) (completeW1 k)).mass (c, true)
      ≤ (step (forwardReply σ x) fun y ↦ (f y >>= k).lazy ((x, y) :: σ)).mass c
    rw [forwardReply_fresh hf.1]
    refine lower_step (outputs σ)
      (fun y ↦ ((f y).withRecord ((x, y) :: σ) (completeW1 k)).mass (c, true))
      (fun y ↦ ((f y >>= k).lazy ((x, y) :: σ)).mass c) (fun _ ↦ Law.nonneg _ _)
      (fun _ ↦ Law.nonneg _ _) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · exact withRecord_not_distinct k _
        (fun h ↦ (distinct_cons.mp h).2.1 (List.mem_toFinset.mp hy)) c
    · exact ih y (hf.2 y) (distinct_cons.mpr ⟨hf.1, fun h ↦ hy (List.mem_toFinset.mpr h), hσ⟩)
  | inverse y f ih =>
    show (step (uniform α) fun x ↦ (f x).withRecord ((x, y) :: σ) (completeW1 k)).mass (c, true)
      ≤ (step (inverseReply σ y) fun x ↦ (f x >>= k).lazy ((x, y) :: σ)).mass c
    rw [inverseReply_fresh hf.1]
    refine lower_step (inputs σ)
      (fun x ↦ ((f x).withRecord ((x, y) :: σ) (completeW1 k)).mass (c, true))
      (fun x ↦ ((f x >>= k).lazy ((x, y) :: σ)).mass c) (fun _ ↦ Law.nonneg _ _)
      (fun _ ↦ Law.nonneg _ _) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · exact withRecord_not_distinct k _
        (fun h ↦ (distinct_cons.mp h).1 (List.mem_toFinset.mp hx)) c
    · exact ih x (hf.2 x) (distinct_cons.mpr ⟨fun h ↦ hx (List.mem_toFinset.mpr h), hf.1, hσ⟩)

/-- From a partial injection `σ`, with `|σ| + n ≤ N`, a querier asking no determined question
within `n` queries, followed by `k` against the lazy permutation, gives each outcome at most
`∏ i < n, N / (N - |σ| - i)` times its mass under independent replies with a partial
injection. -/
private theorem lazy_le_withRecord (k : β → Querier α γ) (q : Querier α β) {n : ℕ}
    (hq : q.AtMost n) {σ : List (α × α)} (hf : q.Fresh σ) (hσ : Distinct σ)
    (hN : σ.length + n ≤ Fintype.card α) (c : γ) :
    ((q >>= k).lazy σ).mass c ≤ (∏ i ∈ Finset.range n,
      (Fintype.card α : ℝ) / (Fintype.card α - (σ.length + i))) *
        (q.withRecord σ (completeW1 k)).mass (c, true) := by
  induction q generalizing n σ with
  | done b =>
    show ((k b).lazy σ).mass c ≤ _ * (completeW1 k b σ).mass (c, true)
    simp only [completeW1_mass, hσ, ↓reduceIte]
    exact le_mul_of_one_le_left (Law.nonneg _ _) (one_le_prod hN)
  | forward x f ih =>
    obtain ⟨hn, hq⟩ := hq
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show (step (forwardReply σ x) fun y ↦ (f y >>= k).lazy ((x, y) :: σ)).mass c ≤ _ *
      (step (uniform α) fun y ↦ (f y).withRecord ((x, y) :: σ) (completeW1 k)).mass (c, true)
    rw [forwardReply_fresh hf.1, prod_succ σ.length m]
    refine upper_step (outputs σ) (card_outputs_le σ) (by omega)
      (fun y ↦ ((f y).withRecord ((x, y) :: σ) (completeW1 k)).mass (c, true))
      (fun y ↦ ((f y >>= k).lazy ((x, y) :: σ)).mass c) (fun _ ↦ Law.nonneg _ _)
      (zero_le_one.trans (one_le_prod (by omega))) fun y hy ↦ ?_
    have h := ih y (hq y) (hf.2 y)
      (distinct_cons.mpr ⟨hf.1, fun h ↦ hy (List.mem_toFinset.mpr h), hσ⟩)
      (by simp only [List.length_cons]; omega)
    rwa [List.length_cons] at h
  | inverse y f ih =>
    obtain ⟨hn, hq⟩ := hq
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show (step (inverseReply σ y) fun x ↦ (f x >>= k).lazy ((x, y) :: σ)).mass c ≤ _ *
      (step (uniform α) fun x ↦ (f x).withRecord ((x, y) :: σ) (completeW1 k)).mass (c, true)
    rw [inverseReply_fresh hf.1, prod_succ σ.length m]
    refine upper_step (inputs σ) (card_inputs_le σ) (by omega)
      (fun x ↦ ((f x).withRecord ((x, y) :: σ) (completeW1 k)).mass (c, true))
      (fun x ↦ ((f x >>= k).lazy ((x, y) :: σ)).mass c) (fun _ ↦ Law.nonneg _ _)
      (zero_le_one.trans (one_le_prod (by omega))) fun x hx ↦ ?_
    have h := ih x (hq x) (hf.2 x)
      (distinct_cons.mpr ⟨fun h ↦ hx (List.mem_toFinset.mpr h), hf.1, hσ⟩)
      (by simp only [List.length_cons]; omega)
    rwa [List.length_cons] at h

/-- Against a uniform permutation, memoizing the first querier changes no outcome of the two in
sequence. -/
private theorem lazy_memo_bind (q : Querier α β) (k : β → Querier α γ) :
    (q.memo >>= k).lazy [] = (q >>= k).lazy [] := by
  rw [← uniform_run, ← uniform_run]
  simp only [run_bind, run_memo]

omit [Fintype α] [DecidableEq α] [Nonempty α] in
/-- The empty record is a partial injection. -/
theorem distinct_nil : Distinct ([] : List (α × α)) := by
  simp [Distinct]

/-- **`W1` against the permutation, lower side** (N.2.4). Against one uniform permutation, the
querier `q` followed by `k` gives each outcome at least its mass in `W1` with a partial
injection. -/
theorem W1_inj_le_perm (q : Querier α β) (k : β → Querier α γ) (c : γ) :
    (W1 q k).mass (c, true) ≤ ((q >>= k).lazy []).mass c := by
  rw [← lazy_memo_bind]
  exact withRecord_le_lazy k q.memo (fresh_memo q) distinct_nil c

/-- **`W1` against the permutation, upper side** (N.2.4). If `q` makes at most `n ≤ N` queries,
then against one uniform permutation `q` followed by `k` gives each outcome at most
`∏ i < n, (1 - i / N)⁻¹` times its mass in `W1` with a partial injection. -/
theorem perm_le_W1 {q : Querier α β} {n : ℕ} (hq : q.AtMost n) (hN : n ≤ Fintype.card α)
    (k : β → Querier α γ) (c : γ) :
    ((q >>= k).lazy []).mass c ≤
      (∏ i ∈ Finset.range n, (1 - (i : ℝ) / Fintype.card α)⁻¹) * (W1 q k).mass (c, true) := by
  have hN0 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← lazy_memo_bind]
  have h := lazy_le_withRecord k q.memo hq.memo (fresh_memo q) distinct_nil
    (by simpa using hN) c
  simp only [List.length_nil, Nat.cast_zero, zero_add] at h
  refine h.trans_eq (congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ ?_))
  rw [one_sub_div hN0, inv_div]

end Querier

end

end LeanVM.Privacy

