module

public import LeanVM.Privacy.Querier
public import LeanVM.Privacy.Native

/-!
# Lazy sampling of one permutation

The outer experiment draws one uniform permutation and lets parties query it adaptively in
both directions. `Querier.lazy` instead answers each query when it is asked: a question
whose answer the pairs known so far determine gets that answer, and any other question a
uniform answer among those not yet used. `Querier.uniform_run` shows that both give the
same law of the result, and `Querier.uniform_trace` the same law of the record and result.

Conditional on a record, the permutation is uniform among the completions of the pairs
known after it (`Querier.given_trace`). So a second querier continuing from the first
one's record and result sees the lazy sampler continued from the pairs known after the
record (`Querier.lazy_bind`, `Querier.uniform_bind`). The observer of `Native.lean`
is the special case `Decision.toQuerier`.
-/

@[expose] public section

namespace LeanVM.Privacy

universe u

noncomputable section

variable {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]

/-- The lazy answer to a forward query at `x`: the output a known pair gives it, or
uniform among the outputs no known pair uses. -/
def forwardReply (σ : List (α × α)) (x : α) : Law α :=
  match σ.find? (fun p ↦ p.1 = x) with
  | some p => fixed p.2
  | none => uniformOn (outputs σ)ᶜ

/-- The lazy answer to an inverse query: the forward answer of the exchanged pairs. -/
def inverseReply (σ : List (α × α)) (y : α) : Law α := forwardReply (σ.map Prod.swap) y

/-- The completions scaled by a lazy forward answer count the completions with it. -/
theorem card_mul_forwardReply (σ : List (α × α)) (x y : α) :
    ((completions σ).card : ℝ) * (forwardReply σ x).mass y =
      (completions ((x, y) :: σ)).card := by
  unfold forwardReply
  split
  · next p hp =>
    have hpσ : p ∈ σ := List.mem_of_find?_eq_some hp
    have hpx : p.1 = x := by simpa using List.find?_some hp
    have hval : ∀ π ∈ completions σ, π x = p.2 := fun π h ↦ hpx ▸ mem_completions.mp h p hpσ
    rw [completions_cons]
    simp only [fixed]
    split_ifs with hy
    · rw [mul_one, Finset.filter_true_of_mem fun π h ↦ (hval π h).trans hy]
    · rw [mul_zero, Finset.filter_false_of_mem fun π h ↦ (hval π h).symm ▸ hy,
        Finset.card_empty, Nat.cast_zero]
  · next hn =>
    have hx : x ∉ inputs σ := by
      intro h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact absurd (List.find?_eq_none.mp hn p hp) (by simp)
    by_cases hy : y ∈ outputs σ
    · rw [completions_used hx hy, Finset.card_empty, Nat.cast_zero]
      rcases (outputs σ)ᶜ.eq_empty_or_nonempty with he | hne
      · rw [card_completions_split hx, he, Finset.sum_empty, Nat.cast_zero, zero_mul]
      · rw [uniformOn_mass hne]
        simp [hy]
    · rw [card_completions_forward hx hy, ← Finset.card_compl, Nat.cast_mul, mul_right_comm,
        card_mul_uniformOn]
      simp [hy]

/-- The completions scaled by a lazy inverse answer count the completions with it. -/
theorem card_mul_inverseReply (σ : List (α × α)) (x y : α) :
    ((completions σ).card : ℝ) * (inverseReply σ y).mass x =
      (completions ((x, y) :: σ)).card := by
  rw [inverseReply, ← card_completions_swap σ, card_mul_forwardReply,
    ← card_completions_swap ((x, y) :: σ)]
  rfl

namespace Querier

variable {β γ : Type u} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- Answer each query lazily, starting from the known pairs `σ`. -/
def lazy : Querier α β → List (α × α) → Law β
  | done b, _ => fixed b
  | forward x f, σ => step (forwardReply σ x) fun y ↦ (f y).lazy ((x, y) :: σ)
  | inverse y f, σ => step (inverseReply σ y) fun x ↦ (f x).lazy ((x, y) :: σ)

/-- The lazy sampler, scaled by the number of completions of the known pairs, counts the
completions whose run gives each value. -/
theorem card_mul_lazy (q : Querier α β) (σ : List (α × α)) (b : β) :
    ((completions σ).card : ℝ) * (q.lazy σ).mass b =
      ∑ π ∈ completions σ, (fixed (q.run π)).mass b := by
  induction q generalizing σ with
  | done b' => simp [lazy, run, Finset.sum_const, nsmul_eq_mul]
  | forward x f ih =>
    calc ((completions σ).card : ℝ) * (lazy (forward x f) σ).mass b
        = ∑ y, ((completions σ).card * (forwardReply σ x).mass y) *
            ((f y).lazy ((x, y) :: σ)).mass b := by
          simp only [lazy, step, Finset.mul_sum, mul_assoc]
      _ = ∑ y, ∑ π ∈ completions ((x, y) :: σ), (fixed ((f y).run π)).mass b := by
          simp only [card_mul_forwardReply, ih]
      _ = ∑ y, ∑ π ∈ (completions σ).filter (fun π ↦ π x = y),
            (fixed ((f (π x)).run π)).mass b := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [completions_cons]
          exact Finset.sum_congr rfl fun π h ↦ by rw [(Finset.mem_filter.mp h).2]
      _ = _ := Finset.sum_fiberwise (completions σ) (fun π ↦ π x) _
  | inverse y f ih =>
    calc ((completions σ).card : ℝ) * (lazy (inverse y f) σ).mass b
        = ∑ x, ((completions σ).card * (inverseReply σ y).mass x) *
            ((f x).lazy ((x, y) :: σ)).mass b := by
          simp only [lazy, step, Finset.mul_sum, mul_assoc]
      _ = ∑ x, ∑ π ∈ completions ((x, y) :: σ), (fixed ((f x).run π)).mass b := by
          simp only [card_mul_inverseReply, ih]
      _ = ∑ x, ∑ π ∈ (completions σ).filter (fun π ↦ π.symm y = x),
            (fixed ((f (π.symm y)).run π)).mass b := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [completions_cons]
          refine Finset.sum_congr ?_ fun π h ↦ ?_
          · exact Finset.filter_congr fun π _ ↦ ((Equiv.symm_apply_eq π).trans eq_comm).symm
          · rw [(Finset.mem_filter.mp h).2]
      _ = _ := Finset.sum_fiberwise (completions σ) (fun π ↦ π.symm y) _

/-- Conditional on extending the known pairs, the run has the law of the lazy sampler. -/
theorem step_given (q : Querier α β) {σ : List (α × α)} (h : (completions σ).Nonempty) :
    step (given σ) (fun π ↦ fixed (q.run π)) = q.lazy σ := by
  refine Law.ext_mass fun b ↦ ?_
  have hc : ((completions σ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.card_pos.ne'
  simp only [step, given, uniformOn_mass h, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, ← card_mul_lazy, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul]

omit [Nonempty α] in
/-- With no known pairs the conditional law is the uniform law. -/
theorem given_nil : given ([] : List (α × α)) = uniform (Equiv.Perm α) :=
  Law.ext_mass fun π ↦ by
    simp [given, completions_nil, uniformOn_mass Finset.univ_nonempty, uniform]

/-- A run against a uniform permutation has the law of the lazy sampler. -/
theorem uniform_run (q : Querier α β) :
    step (uniform (Equiv.Perm α)) (fun π ↦ fixed (q.run π)) = q.lazy [] := by
  rw [← given_nil]
  exact step_given q (by rw [completions_nil]; exact Finset.univ_nonempty)

/-- Against a uniform permutation the record and the value of a run within the budget have
the law of the lazy sampler. -/
theorem uniform_trace (q : Querier α β) {n : ℕ} (h : q.AtMost n) :
    step (uniform (Equiv.Perm α))
        (fun π ↦ fixed (q.record π h, q.run π)) =
      (q.trace n).lazy [] := by
  rw [← uniform_run]
  congr
  funext π
  exact congrArg fixed (Prod.ext (Subtype.ext (run_trace_fst_of_atMost π h).symm)
    (run_trace_snd π n q).symm)

/-- The lazy sampler counts the completions of the pairs known after a record. -/
theorem card_mul_lazy_trace {n : ℕ} {q : Querier α β} (h : q.AtMost n) (σ : List (α × α))
    (r : Transcript α n × β) :
    ((completions σ).card : ℝ) * ((q.trace n).lazy σ).mass r =
      if q.replay r.1.1 = some r.2 then ((completions (after σ r.1.1)).card : ℝ) else 0 := by
  rw [card_mul_lazy]
  simp only [fixed]
  rw [Finset.sum_boole]
  simp only [run_trace_eq_iff _ h]
  split_ifs with hr
  · congr 2
    ext π
    simp only [hr, true_and, Finset.mem_filter, mem_completions, extends_after]
    exact and_comm
  · simp [hr]

/-- The lazy sampler commutes with mapping the value. -/
theorem lazy_map (g : β → γ) (q : Querier α β) (σ : List (α × α)) :
    (g <$> q).lazy σ = step (q.lazy σ) fun b ↦ fixed (g b) := by
  induction q generalizing σ with
  | done b => exact (fixed_step b fun b ↦ fixed (g b)).symm
  | forward x f ih =>
    show step (forwardReply σ x) (fun y ↦ (g <$> f y).lazy ((x, y) :: σ)) =
      step (step (forwardReply σ x) fun y ↦ (f y).lazy ((x, y) :: σ)) fun b ↦ fixed (g b)
    rw [step_assoc]
    exact congrArg (step _) (funext fun y ↦ ih y _)
  | inverse y f ih =>
    show step (inverseReply σ y) (fun x ↦ (g <$> f x).lazy ((x, y) :: σ)) =
      step (step (inverseReply σ y) fun x ↦ (f x).lazy ((x, y) :: σ)) fun b ↦ fixed (g b)
    rw [step_assoc]
    exact congrArg (step _) (funext fun x ↦ ih x _)

/-- Conditional on a record, the permutation is uniform among the completions of the
pairs known after it. -/
theorem given_trace {n : ℕ} {q : Querier α β} (h : q.AtMost n) {σ : List (α × α)}
    (hσ : (completions σ).Nonempty) :
    step (given σ) (fun π ↦ fixed ((q.trace n).run π, π)) =
      step ((q.trace n).lazy σ) fun r ↦ step (given (after σ r.1.1)) fun π ↦ fixed (r, π) := by
  refine Law.ext_mass fun ⟨r, π₀⟩ ↦ ?_
  have hc : ((completions σ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hσ.card_pos.ne'
  have left : (step (given σ) (fun π ↦ fixed ((q.trace n).run π, π))).mass (r, π₀) =
      (given σ).mass π₀ * if (q.trace n).run π₀ = r then 1 else 0 := by
    simp only [step, fixed, Prod.mk.injEq]
    rw [Finset.sum_eq_single π₀ (fun π _ hπ ↦ by simp [hπ]) (by simp)]
    simp
  have right : (step ((q.trace n).lazy σ) fun r ↦ step (given (after σ r.1.1))
      fun π ↦ fixed (r, π)).mass (r, π₀) =
      ((q.trace n).lazy σ).mass r * (given (after σ r.1.1)).mass π₀ := by
    simp only [step, fixed, Prod.mk.injEq]
    rw [Finset.sum_eq_single r (fun r' _ hr ↦ by simp [hr]) (by simp)]
    rw [Finset.sum_eq_single π₀ (fun π _ hπ ↦ by simp [hπ]) (by simp)]
    simp
  rw [left, right, ← mul_left_cancel_iff_of_pos (a := ((completions σ).card : ℝ))
    (lt_of_le_of_ne (Nat.cast_nonneg _) hc.symm), ← mul_assoc, ← mul_assoc,
    card_mul_lazy_trace h, given, given, card_mul_uniformOn]
  simp only [run_trace_eq_iff _ h]
  by_cases hr : q.replay r.1.1 = some r.2
  · simp only [hr, true_and, ↓reduceIte, card_mul_uniformOn, mem_completions, extends_after]
    split_ifs <;> simp_all
  · simp [hr]

/-- A continuation of a querier given its record is answered by the lazy sampler
continued from the pairs known after the record. -/
theorem lazy_bind {n : ℕ} {q : Querier α β} (h : q.AtMost n)
    (k : Transcript α n × β → Querier α γ) (σ : List (α × α)) :
    (q.trace n >>= k).lazy σ = step ((q.trace n).lazy σ) fun r ↦ (k r).lazy (after σ r.1.1) := by
  induction q generalizing n σ with
  | done b =>
    cases n <;> exact (fixed_step (Transcript.nil, b) fun r ↦ (k r).lazy (after σ r.1.1)).symm
  | forward x f ih =>
    obtain ⟨hn, hf⟩ := h
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hb : (forward x f).trace (n + 1) >>= k = forward x fun y ↦
        (f y).trace n >>= fun r ↦ k (r.1.cons (true, (x, y)), r.2) :=
      congrArg (forward x) (funext fun y ↦ bind_assoc _ _ _)
    rw [hb]
    simp only [trace, lazy, lazy_map, step_assoc, fixed_step]
    exact congrArg (step _) (funext fun y ↦ ih y (hf y) _ _)
  | inverse y f ih =>
    obtain ⟨hn, hf⟩ := h
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hb : (inverse y f).trace (n + 1) >>= k = inverse y fun x ↦
        (f x).trace n >>= fun r ↦ k (r.1.cons (false, (x, y)), r.2) :=
      congrArg (inverse y) (funext fun x ↦ bind_assoc _ _ _)
    rw [hb]
    simp only [trace, lazy, lazy_map, step_assoc, fixed_step]
    exact congrArg (step _) (funext fun x ↦ ih x (hf x) _ _)

/-- Two queriers in sequence against one uniform permutation, the second one given the
record and value of the first: one lazy sampler threaded through both. -/
theorem uniform_bind {n : ℕ} {q : Querier α β} (h : q.AtMost n)
    (k : Transcript α n × β → Querier α γ) :
    step (uniform (Equiv.Perm α)) (fun π ↦ fixed ((k ((q.trace n).run π)).run π)) =
      step ((q.trace n).lazy []) fun r ↦ (k r).lazy (after [] r.1.1) := by
  rw [← lazy_bind h, ← uniform_run]
  simp only [run_bind]

end Querier

/-- The observer's decision tree as a querier. -/
def Decision.toQuerier : {n : ℕ} → Decision n → Querier Semantics.KeccakState Bool
  | _, .done a => .done a
  | _, .forward x next => .forward x fun y ↦ (next y).toQuerier
  | _, .inverse y next => .inverse y fun x ↦ (next x).toQuerier

/-- The querier of a decision tree runs as the tree. -/
theorem Decision.run_toQuerier (π : Native) {n : ℕ} (d : Decision n) :
    d.toQuerier.run π = d.run π := by
  induction d with
  | done a => rfl
  | forward x next ih => exact ih (π x)
  | inverse y next ih => exact ih (π.symm y)

/-- The querier of a decision tree keeps its budget. -/
theorem Decision.atMost_toQuerier {n : ℕ} (d : Decision n) : d.toQuerier.AtMost n := by
  induction d with
  | done a => trivial
  | forward x next ih => exact ⟨Nat.succ_pos _, ih⟩
  | inverse y next ih => exact ⟨Nat.succ_pos _, ih⟩

/-- An observer of the native permutation sees the lazy sampler. -/
theorem observe_lazy {n : ℕ} (a : Observer n) (result : Option Protocol.Compile.Proof) :
    step permutationLaw (fun π ↦ observe a π result) = (a result).toQuerier.lazy [] := by
  rw [← Querier.uniform_run]
  simp only [permutationLaw, observe, Decision.run_toQuerier]

end

end LeanVM.Privacy
