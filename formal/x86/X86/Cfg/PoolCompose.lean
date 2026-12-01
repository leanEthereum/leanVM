module

public import X86.Cfg.ConcLiftKit

/-!
# Inevitability from a well-founded measure and finitely many pending local runs

The pool's refinement measures a state by its protocol state (`PoolLive.μ`, and a count of stuttering accesses left)
and, per thread between two shared accesses, by its pending local run: a derivation of `Eventually` (a walk) from its
local state to the next access. A thread's local step moves its run one step along the derivation and keeps the rest;
a shared access lowers the outer measure (and may start new runs). `eventually_runs`: such a machine inevitably reaches
its goal (well-founded induction on the outer measure, `funEv` over the runs).
-/

namespace X86.Conc

@[expose] public section

/-- **Inevitability from an outer measure and pending runs**: `I x c f` relates the state `x` to the outer measure `c`
and the runs `f` (finitely many, each reaching `Lq`). If from every such state outside `Q`, for every choice of each
run's next step (`M k`, a step of the run at `k` that has not reached `Lq`), the machine steps to states related to
a smaller outer measure, or to the same one with one run moved along its chosen step, then the machine inevitably
reaches `Q`. -/
theorem eventually_runs {β γ α : Type} {step : β → (β → Prop) → Prop} {Q : β → Prop} {r : γ → γ → Prop}
    (hwf : WellFounded r) {lstep : α → (α → Prop) → Prop} {Lq : α → Prop} (I : β → γ → (Nat → Option α) → Prop)
    (hI : ∀ x c f, I x c f → (∃ N, ∀ k, N ≤ k → f k = none) ∧ ∀ k a, f k = some a → Eventually lstep Lq a)
    (hstep : ∀ x c f, I x c f → ¬ Q x → ∀ M : Nat → α → Prop,
      (∀ k a, f k = some a → ¬ Lq a → lstep a (M k)) →
      step x fun y ↦ ∃ c' f', I y c' f' ∧
        (r c' c ∨ c' = c ∧ ∃ k a b, f k = some a ∧ ¬ Lq a ∧ M k b ∧ f' = upd f k (some b))) :
    ∀ x c f, I x c f → Eventually step Q x := by
  intro x c
  induction c using hwf.induction generalizing x with
  | _ c ihc =>
    intro f hx
    obtain ⟨⟨N, hb⟩, hev⟩ := hI x c f hx
    refine funEv (fun f ↦ ∀ x, I x c f → Eventually step Q x) (fun f hevf hst x hx ↦ ?_) N f hb hev x hx
    by_cases hq : Q x
    · exact .done x hq
    have hM : ∀ k, ∃ M : α → Prop, ∀ a, f k = some a → ¬ Lq a →
        lstep a M ∧ ∀ y, M y → ∀ x', I x' c (upd f k (some y)) → Eventually step Q x' := by
      intro k
      cases hk : f k with
      | none => exact ⟨fun _ ↦ True, fun a h ↦ by cases h⟩
      | some a =>
        rcases hst k a hk with hl | ⟨mid, hs, hm⟩
        · exact ⟨fun _ ↦ True, fun a' h hn ↦ by cases h; exact absurd hl hn⟩
        · exact ⟨mid, fun a' h _ ↦ by cases h; exact ⟨hs, fun y hy ↦ (hm y hy).2⟩⟩
    let M : Nat → α → Prop := fun k ↦ Classical.choose (hM k)
    have hMs : ∀ k a, f k = some a → ¬ Lq a → lstep a (M k) ∧
        ∀ y, M k y → ∀ x', I x' c (upd f k (some y)) → Eventually step Q x' :=
      fun k ↦ Classical.choose_spec (hM k)
    refine .step x _ (hstep x c f hx hq M fun k a hk hn ↦ (hMs k a hk hn).1) ?_
    rintro y ⟨c', f', hy, hc | ⟨rfl, k, a, b, hk, hn, hb', rfl⟩⟩
    · exact ihc c' hc y f' hy
    · exact (hMs k a hk hn).2 b hb' y hy

end

end X86.Conc
