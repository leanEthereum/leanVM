module

public import X86.Cfg.PoolRelRuns

/-!
# Until: a derivation whose every step leaves a state of an invariant

`EventuallyU tr I Q x`: as `Eventually tr Q x`, every state where the derivation takes a step in `I`. It forgets to
`Eventually` (`EventuallyU.toEventually`). `eventually_runsU`: `eventually_runsE` in this form, its steps from states
of its invariant outside the goal.
-/

namespace X86.Conc

@[expose] public section

/-- **Until**: the transition system `tr` inevitably reaches `Q`, every state it steps from in `I`. -/
inductive EventuallyU {S : Type} (tr : S → (S → Prop) → Prop) (I Q : S → Prop) : S → Prop
  | done (x : S) : Q x → EventuallyU tr I Q x
  | step (x : S) (mid : S → Prop) : I x → tr x mid → (∀ y, mid y → EventuallyU tr I Q y) → EventuallyU tr I Q x

section
variable {S : Type} {tr : S → (S → Prop) → Prop} {I Q : S → Prop}

theorem EventuallyU.toEventually {x : S} (h : EventuallyU tr I Q x) : Eventually tr Q x := by
  induction h with
  | done x h => exact .done x h
  | step x mid _ hs _ ih => exact .step x mid hs ih

theorem EventuallyU.weaken {I' Q' : S → Prop} (hI : ∀ x, I x → I' x) (hQ : ∀ x, Q x → Q' x) {x : S}
    (h : EventuallyU tr I Q x) : EventuallyU tr I' Q' x := by
  induction h with
  | done x h => exact .done x (hQ x h)
  | step x mid hi hs _ ih => exact .step x mid (hI x hi) hs ih

theorem EventuallyU.trans {P : S → Prop} {x : S} (h : EventuallyU tr I P x) (hk : ∀ y, P y → EventuallyU tr I Q y) :
    EventuallyU tr I Q x := by
  induction h with
  | done x h => exact hk x h
  | step x mid hi hs _ ih => exact .step x mid hi hs ih

end

/-- **`eventually_runsE` in Until form**: every step from a state of the invariant outside the goal. -/
theorem eventually_runsU {β γ α : Type} {step : β → (β → Prop) → Prop} {Q : β → Prop} {r : γ → γ → Prop}
    (hwf : WellFounded r) {lstep : α → (α → Prop) → Prop} {Lq : α → Prop} (I : β → γ → (Nat → Option α) → Prop)
    (hI : ∀ x c f, I x c f → (∃ N, ∀ k, N ≤ k → f k = none) ∧ ∀ k a, f k = some a → Eventually lstep Lq a)
    (hstep : ∀ x c f, I x c f → ¬ Q x → ∀ M : Nat → α → Prop,
      (∀ k a, f k = some a → ¬ Lq a → lstep a (M k) ∧ ∀ b, M k b → Eventually lstep Lq b) →
      step x fun y ↦ ∃ c' f', I y c' f' ∧
        (r c' c ∨ c' = c ∧ ∃ k a b, f k = some a ∧ ¬ Lq a ∧ M k b ∧ f' = upd f k (some b))) :
    ∀ x c f, I x c f → EventuallyU step (fun x ↦ (∃ c f, I x c f) ∧ ¬ Q x) Q x := by
  intro x c
  induction c using hwf.induction generalizing x with
  | _ c ihc =>
    intro f hx
    obtain ⟨⟨N, hb⟩, hev⟩ := hI x c f hx
    refine funEv (fun f ↦ ∀ x, I x c f → EventuallyU step (fun x ↦ (∃ c f, I x c f) ∧ ¬ Q x) Q x)
      (fun f hevf hst x hx ↦ ?_) N f hb hev x hx
    by_cases hq : Q x
    · exact .done x hq
    have hM : ∀ k, ∃ M : α → Prop, ∀ a, f k = some a → ¬ Lq a →
        (lstep a M ∧ ∀ y, M y → Eventually lstep Lq y) ∧
        ∀ y, M y → ∀ x', I x' c (upd f k (some y)) →
          EventuallyU step (fun x ↦ (∃ c f, I x c f) ∧ ¬ Q x) Q x' := by
      intro k
      cases hk : f k with
      | none => exact ⟨fun _ ↦ True, fun a h ↦ by cases h⟩
      | some a =>
        rcases hst k a hk with hl | ⟨mid, hs, hm⟩
        · exact ⟨fun _ ↦ True, fun a' h hn ↦ by cases h; exact absurd hl hn⟩
        · exact ⟨mid, fun a' h _ ↦ by
            cases h; exact ⟨⟨hs, fun y hy ↦ (hm y hy).1⟩, fun y hy ↦ (hm y hy).2⟩⟩
    let M : Nat → α → Prop := fun k ↦ Classical.choose (hM k)
    have hMs : ∀ k a, f k = some a → ¬ Lq a → (lstep a (M k) ∧ ∀ y, M k y → Eventually lstep Lq y) ∧
        ∀ y, M k y → ∀ x', I x' c (upd f k (some y)) →
          EventuallyU step (fun x ↦ (∃ c f, I x c f) ∧ ¬ Q x) Q x' :=
      fun k ↦ Classical.choose_spec (hM k)
    refine .step x _ ⟨⟨c, f, hx⟩, hq⟩ (hstep x c f hx hq M fun k a hk hn ↦ (hMs k a hk hn).1) ?_
    rintro y ⟨c', f', hy, hc | ⟨rfl, k, a, b, hk, hn, hb', rfl⟩⟩
    · exact ihc c' hc y f' hy
    · exact (hMs k a hk hn).2 b hb' y hy

end

end X86.Conc
