/-
  Snark.Compiler.Bcs.Announce

  Round-by-round knowledge soundness across a challenge-free prefix: a program that reads scalars
  and checks proofs of work only, followed by programs round-by-round knowledge sound from the
  empty history, is round-by-round knowledge sound.
-/

module

public import Snark.Statement.Compiler.SnarkIop
public import Iop.RoundByRound.Flip
public import Iop.RoundByRound.SpecRules.Bind
public import Iop.RoundByRound.SpecRules.Frame

/-!
# Across a challenge-free prefix

A program `p` that reads only (`ReadsOnly`) commits nothing (`ReadsOnly.commits_nil`) and draws no challenge, so it has no round: the flip probability at every prefix strictly inside it is `0`.

`rbrKnowledgeSound_bind`: if every `g a` that `p` may return is round-by-round knowledge sound from the empty history, `p.bind g` is, with errors and an extractor that are `g a`'s on the history past `p`'s return (`retSplit`), and the state function `g a`'s there and `0` inside `p`. The run of `g a` after `p`'s history is its run from the empty history, `p` having committed nothing (`reach_nil_of_commits`, `flipProb_drop`); a prefix past `p`'s return is the same round of `g a`, with the same proof of work or, right at the return, the discount `1` of the empty history.

For specifications: `reach_of_bind_after` (a run of `p.bind f` at a node of `p` is a run of `p`) and `Spec.bind_invalid_of_invalid` (an invalid state of `p`'s specification at a node of `p` is an invalid state of the composite).
-/

namespace Snark

open Common.Parameters Iop Iop.VerifierProgram
open scoped ENNReal

@[expose] public section

variable {α β : Type}

/-! ## Programs that read only -/

/-- A sequence of programs that read only reads only. -/
theorem ReadsOnly.bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : ReadsOnly p)
    (hf : ∀ a, ReadsOnly (f a)) : ReadsOnly (p.bind f) := by
  induction hp with
  | ret a => exact hf a
  | fail => exact .fail
  | read _ ih => exact .read ih
  | grind bits _ ih => exact .grind bits ih

/-- The program after a history of a program that reads only reads only. -/
theorem ReadsOnly.after {p q : VerifierProgram α} (hp : ReadsOnly p) :
    ∀ {l : List Ev}, p.after l = some q → ReadsOnly q := by
  intro l
  induction l generalizing p with
  | nil => intro h; simp only [VerifierProgram.after, Option.some.injEq] at h; exact h ▸ hp
  | cons e l ih =>
    intro h
    cases hp with
    | ret a => cases e <;> simp [VerifierProgram.after] at h
    | fail => cases e <;> simp [VerifierProgram.after] at h
    | read hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact ih (hk _) h
    | grind b hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hk h
      · cases h

/-- **A program that reads only commits nothing** along a history. -/
theorem ReadsOnly.commits_nil {p q : VerifierProgram α} (hp : ReadsOnly p) :
    ∀ {l : List Ev}, p.after l = some q → commits l = [] := by
  intro l
  induction l generalizing p with
  | nil => intro _; rfl
  | cons e l ih =>
    intro h
    cases hp with
    | ret a => cases e <;> simp [VerifierProgram.after] at h
    | fail => cases e <;> simp [VerifierProgram.after] at h
    | read hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      simpa [commits] using ih (hk _) h
    | grind b hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · simpa [commits] using ih hk h
      · cases h

/-! ## Runs past a prefix that commits nothing -/

/-- A run after a history that commits nothing is a run from the empty history. -/
theorem reach_nil_of_commits {q : VerifierProgram α} {h₀ : List Ev} (hc : commits h₀ = [])
    {l : List Ev} (hl : q.Reach h₀ l) : q.Reach [] l := by
  induction hl with
  | nil => exact .nil
  | read x _ ha ih => exact .read x ih ha
  | sample c _ ha ih => exact .sample c ih ha
  | grind _ ha ih => exact .grind ih ha
  | commit word _ ha hw ih => exact .commit word ih ha hw
  | query _ ha hans ih =>
    exact .query ih ha (by simpa [answer, commits_append, hc] using hans)

/-- The flip probability after a history that commits nothing is the one from the empty
history. -/
theorem flipProb_drop (St : List Ev → Prop) {h₀ : List Ev} (hc : commits h₀ = []) :
    ∀ (q : VerifierProgram α) (l : List Ev), flipProb St h₀ q l = flipProb St [] q l
  | .sample k, l => by
    simp only [flipProb]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ flipProb_drop St hc (k c) _
  | .query i ps k, l => by
    simp only [flipProb]
    rw [show answer (h₀ ++ l) i ps = answer ([] ++ l) i ps by simp [answer, commits_append, hc]]
    cases answer ([] ++ l) i ps with
    | none => rfl
    | some rows => exact flipProb_drop St hc (k rows) _
  | .ret _, l | .fail, l | .read _, l | .grind _ _, l | .commit _ _ _, l => by
    simp only [flipProb]

/-- A return has no event after it. -/
theorem eq_nil_of_ret_after {a : α} {l : List Ev} {q : VerifierProgram α}
    (h : (VerifierProgram.ret a).after l = some q) : l = [] := by
  cases l with
  | nil => rfl
  | cons e l => cases e <;> simp [VerifierProgram.after] at h

/-- **A run of `p.bind f` at a node of `p`** is a run of `p`. -/
theorem reach_of_bind_after {p : VerifierProgram α} {f : α → VerifierProgram β}
    {h₀ l : List Ev} {q : VerifierProgram α} (hl : (p.bind f).Reach h₀ l)
    (ha : p.after l = some q) : p.Reach h₀ l := by
  rcases reach_bind_pos hl with ⟨-, hr, -⟩ | ⟨a, l₁, l₂, -, rfl, hr, ha₁, -, -⟩
  · exact hr
  · rw [VerifierProgram.after_append, ha₁, Option.bind_some] at ha
    rw [eq_nil_of_ret_after ha, List.append_nil]
    exact hr

/-- **An invalid state of `p`'s specification at a node of `p`** is an invalid state of the
composite. -/
theorem _root_.Iop.Spec.bind_invalid_of_invalid {p : VerifierProgram α} {f : α → VerifierProgram β}
    {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {Q : β → List Ev → Prop}
    {εmax Lp Lf T : ℝ≥0∞} (S : Spec p Pre Post εmax Lp Lf)
    (F : ∀ a, Spec (f a) (Post a) Q εmax Lf T) {h₀ l : List Ev} {q : VerifierProgram α}
    (hl : p.Reach h₀ l) (ha : p.after l = some q) (hD : S.Invalid h₀ l) : (S.bind F).Invalid h₀ l := by
  rw [Spec.bind_invalid]
  rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · exact (Spec.bindInvalid_none hs).2 hD
  · obtain ⟨rfl, ha₁⟩ := retSplit_eq_some_iff.1 hs
    rw [VerifierProgram.after_append, ha₁, Option.bind_some] at ha
    obtain rfl := eq_nil_of_ret_after ha
    rw [List.append_nil] at hl hD ⊢
    exact Spec.bindInvalid_at_ret hl ha₁ hD

/-! ## Knowledge soundness across a challenge-free prefix -/

section Bind

variable {A Wit : Type} {p : VerifierProgram A} {g : A → VerifierProgram α} {Rel : Wit → Prop}
  {ε : A → List Ev → ℝ≥0∞} {E : A → List Ev → Option Wit}

open Classical in
/-- The state function of `g a`, where `g a` is round-by-round knowledge sound. -/
noncomputable def stOf (a : A) (l : List Ev) : Prop :=
  if hr : RbrKnowledgeSound (g a) [] Rel (ε a) (E a) then (Classical.choose hr).St l else False

/-- The state function of `p.bind g`: `g a`'s past `p`'s return, `0` inside `p`. -/
noncomputable def bindSt (p : VerifierProgram A) (g : A → VerifierProgram α) (Rel : Wit → Prop)
    (ε : A → List Ev → ℝ≥0∞) (E : A → List Ev → Option Wit) (h : List Ev) : Prop :=
  match p.retSplit h with
  | some (a, _, l) => stOf (g := g) (Rel := Rel) (ε := ε) (E := E) a l
  | none => False

theorem stOf_empty (a : A) : ¬ stOf (g := g) (Rel := Rel) (ε := ε) (E := E) a [] := by
  unfold stOf
  split_ifs with hr
  · exact fun h ↦ (Classical.choose hr).empty.1 h
  · exact id

/-- **Knowledge soundness across a prefix that reads only**: with errors and an extractor that are
`g a`'s on the history past `p`'s return. -/
theorem rbrKnowledgeSound_bind (hp : ReadsOnly p) {ε' : List Ev → ℝ≥0∞}
    {E' : List Ev → Option Wit}
    (hsplit : ∀ h a l₁ l₂, p.retSplit h = some (a, l₁, l₂) → ε' h = ε a l₂ ∧ E' h = E a l₂)
    (hg : ∀ l a, p.after l = some (.ret a) → RbrKnowledgeSound (g a) [] Rel (ε a) (E a)) :
    RbrKnowledgeSound (p.bind g) [] Rel ε' E' := by
  -- Past `p`'s return at `l₁`, the state is `g a`'s on the rest.
  have hSt : ∀ {a l₁} (m : List Ev), p.after l₁ = some (.ret a) →
      bindSt p g Rel ε E (l₁ ++ m) = stOf (g := g) (Rel := Rel) (ε := ε) (E := E) a m := by
    intro a l₁ m ha
    simp only [bindSt, retSplit_of_after p l₁ m ha]
  have hc : ∀ {a l₁}, p.after l₁ = some (.ret a) → commits l₁ = [] := fun ha ↦
    hp.commits_nil ha
  -- The run of `g a` past `p`'s return.
  have hreach : ∀ {a l₁ l₂}, p.retSplit (l₁ ++ l₂) = some (a, l₁, l₂) →
      (p.bind g).Reach [] (l₁ ++ l₂) → (g a).Reach [] l₂ := by
    intro a l₁ l₂ hs hl
    obtain ⟨-, h2⟩ := reach_of_reach_bind_of_retSplit hl hs
    obtain ⟨-, ha⟩ := retSplit_eq_some_iff.1 hs
    exact reach_nil_of_commits (by simpa using hc ha) h2
  refine ⟨{ St := bindSt p g Rel ε E, empty := ?_, move := ?_, full := ?_ }, ?_⟩
  · -- The empty history.
    refine ⟨fun h ↦ ?_, False.elim⟩
    unfold bindSt at h
    split at h
    · rename_i a l₁ l₂ hs
      obtain ⟨he, -⟩ := retSplit_eq_some_iff.1 hs
      obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.1 he.symm
      exact stOf_empty a h
    · exact h
  · -- The prover moves.
    intro l e hl he hn
    rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
    · rcases hs' : p.retSplit (l ++ [e]) with _ | ⟨a, l₁, l₂⟩
      · simp [bindSt, hs']
      · obtain ⟨he', ha⟩ := retSplit_eq_some_iff.1 hs'
        rcases List.eq_nil_or_concat l₂ with rfl | ⟨l₂', e', rfl⟩
        · simp only [bindSt, hs']
          exact stOf_empty a
        · rw [List.concat_eq_append, ← List.append_assoc] at he'
          obtain ⟨rfl, -⟩ := List.append_inj' he' rfl
          rw [retSplit_of_after p l₁ l₂' ha] at hs
          cases hs
    · obtain ⟨rfl, ha⟩ := retSplit_eq_some_iff.1 hs
      have hn' : ¬ stOf (g := g) (Rel := Rel) (ε := ε) (E := E) a l₂ := by
        rwa [← hSt l₂ ha]
      rw [List.append_assoc, hSt _ ha]
      unfold stOf at hn' ⊢
      split_ifs at hn' ⊢ with hr
      · refine (Classical.choose hr).move ?_ he hn'
        exact hreach (retSplit_of_after p l₁ _ ha) (by rwa [← List.append_assoc])
      · exact id
  · -- An accepted run has state `1`.
    intro l b hl ha
    obtain ⟨a, l₁, l₂, rfl, ha₁, ha₂⟩ := after_bind_ret ha
    rw [hSt _ ha₁]
    unfold stOf
    rw [dite_eq_left (hg l₁ a ha₁)]
    exact (Classical.choose (hg l₁ a ha₁)).full
      (hreach (retSplit_of_after p l₁ l₂ ha₁) hl) ha₂
  · -- The rounds.
    intro l q hl hb ha hn hlt
    rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
    · -- Inside `p`: no challenge, no flip.
      exfalso
      have hr := reach_of_reach_bind hl hs
      obtain ⟨q', hq'⟩ := hr.after_isSome
      have hq : q = q'.bind g := by
        rw [after_bind_of_retSplit_eq_none g p l hs, hq'] at ha
        exact (Option.some.inj ha).symm
      have hro := hp.after hq'
      have hz : VerifierProgram.flipProb (bindSt p g Rel ε E) [] q l = 0 := by
        subst hq
        cases hro with
        | ret a' => exact absurd hq' (after_ne_ret_of_retSplit_eq_none hs a')
        | fail | read _ | grind _ _ =>
          simp only [VerifierProgram.bind, flipProb]
          exact ite_eq_right hn
      rw [hz, mul_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le)
    · obtain ⟨rfl, ha₁⟩ := retSplit_eq_some_iff.1 hs
      rw [(hsplit _ _ _ _ hs).1] at hlt
      rw [(hsplit _ _ _ _ hs).2]
      have hr := hg l₁ a ha₁
      have hn' : ¬ (Classical.choose hr).St l₂ := by
        change ¬ bindSt p g Rel ε E (l₁ ++ l₂) at hn
        rw [hSt l₂ ha₁] at hn
        unfold stOf at hn
        rwa [dite_eq_left hr] at hn
      have hq : (g a).after l₂ = some q := by
        rwa [after_bind_of_retSplit_eq_some g hs] at ha
      have hflip : VerifierProgram.flipProb (bindSt p g Rel ε E) [] q (l₁ ++ l₂) =
          VerifierProgram.flipProb (Classical.choose hr).St [] q l₂ := by
        rw [flipProb_shift, flipProb_drop _ (by simpa using hc ha₁)]
        congr 1
        funext m
        rw [hSt m ha₁]
        unfold stOf
        rw [dite_eq_left hr]
      have hb' : l₂ = [] ∨ EndsMove l₂ := by
        rcases eq_or_ne l₂ [] with h | h
        · exact .inl h
        · rcases hb with hb | hb
          · exact absurd (List.append_eq_nil_iff.1 hb).2 h
          · exact .inr ((endsMove_append h).1 hb)
      have hdisc : grindDiscount (l₁ ++ l₂) ≤ grindDiscount l₂ := by
        rcases eq_or_ne l₂ [] with rfl | h
        · rw [grindDiscount_nil]
          exact grindDiscount_le_one _
        · unfold grindDiscount
          rw [grindBits_append h]
      refine Classical.choose_spec hr (hreach (retSplit_of_after p l₁ l₂ ha₁) hl) hb' hq hn' ?_
      calc ε a l₂ < grindDiscount (l₁ ++ l₂) *
            VerifierProgram.flipProb (bindSt p g Rel ε E) [] q (l₁ ++ l₂) := hlt
        _ ≤ grindDiscount l₂ * VerifierProgram.flipProb (Classical.choose hr).St [] q l₂ := by
          rw [hflip]
          exact mul_le_mul_of_nonneg_right hdisc zero_le

end Bind

end

end Snark
