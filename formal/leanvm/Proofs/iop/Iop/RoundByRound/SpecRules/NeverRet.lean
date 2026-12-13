/-
  Iop.RoundByRound.SpecRules.NeverRet

  Replacing continuations by ones that never return keeps returns and specifications.
-/

module

public import Iop.RoundByRound.SpecRules.Bind
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Continuations that never return

Let every `g a` be `f a` or never return. Then `p.bind g` returns only where `p.bind f` does
(`after_ret_of_bind`), and a specification of `p.bind f` is one of `p.bind g` (`Spec.bindNeverRet`):
past a return of `p` where `g` differs, the invalid state holds and the potential is `0`. A check moved to the
end is such a `g` (`bind_postpone`).
-/

namespace Iop

open Common.Parameters Iop.VerifierProgram

@[expose] public section

variable {α β γ : Type}

namespace VerifierProgram

/-! ## Programs that never return -/

/-- `q` returns along no history. -/
def NeverRet (q : VerifierProgram α) : Prop := ∀ l a, q.after l ≠ some (ret a)

theorem neverRet_fail : (fail : VerifierProgram α).NeverRet := by
  intro l a h
  cases l <;> simp [after] at h

/-- Where `p.bind f` returns, `p` has returned some `a`, and `f a` returns after it. -/
theorem after_bind_ret_cases {p : VerifierProgram α} {f : α → VerifierProgram β} {l : List Ev}
    {b : β} (h : (p.bind f).after l = some (ret b)) :
    ∃ a l₁ l₂, p.retSplit l = some (a, l₁, l₂) ∧ (f a).after l₂ = some (ret b) := by
  rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · rw [after_bind_of_retSplit_eq_none f p l hs] at h
    obtain ⟨q, hq, hqb⟩ := Option.map_eq_some_iff.1 h
    cases q with
    | ret a => exact absurd hq (after_ne_ret_of_retSplit_eq_none hs a)
    | _ => simp [bind] at hqb
  · exact ⟨a, l₁, l₂, rfl, (after_bind_of_retSplit_eq_some f hs).symm.trans h⟩

theorem NeverRet.bind {q : VerifierProgram α} (hq : q.NeverRet) (f : α → VerifierProgram β) :
    (q.bind f).NeverRet := fun _ _ h ↦ by
  obtain ⟨a, l₁, _, hs, -⟩ := after_bind_ret_cases h
  exact hq l₁ a (retSplit_eq_some_iff.1 hs).2

theorem neverRet_bind (q : VerifierProgram α) {f : α → VerifierProgram β}
    (hf : ∀ a, (f a).NeverRet) : (q.bind f).NeverRet := fun _ _ h ↦ by
  obtain ⟨a, _, l₂, -, h2⟩ := after_bind_ret_cases h
  exact hf a l₂ _ h2

/-- A check passes at once or never returns. -/
theorem require_eq_or (c : Prop) [Decidable c] : require c = ret () ∨ (require c).NeverRet := by
  unfold require
  split
  · exact .inl rfl
  · exact .inr neverRet_fail

/-- **Postponing a check** gives the same program or one that never returns. -/
theorem bind_postpone {e : VerifierProgram Unit} (he : e = ret () ∨ e.NeverRet)
    (q : VerifierProgram γ) (r : γ → VerifierProgram β) :
    (q.bind fun y ↦ e.bind fun _ ↦ r y) = e.bind (fun _ ↦ q.bind r) ∨
      (q.bind fun y ↦ e.bind fun _ ↦ r y).NeverRet := by
  rcases he with rfl | he
  · exact .inl rfl
  · exact .inr (neverRet_bind q fun _ ↦ he.bind _)

/-! ## Nodes of the same kind -/

/-- `q` and `q'` are nodes of the same kind and parameters. -/
def SameNode : VerifierProgram β → VerifierProgram β → Prop
  | ret a, ret b => a = b
  | fail, fail => True
  | read _, read _ => True
  | sample _, sample _ => True
  | grind b _, grind b' _ => b = b'
  | commit h w r _, commit h' w' r' _ => h = h' ∧ w = w' ∧ r = r'
  | query i ps _, query i' ps' _ => i = i' ∧ ps = ps'
  | _, _ => False

theorem sameNode_refl : ∀ q : VerifierProgram β, SameNode q q
  | ret _ => rfl
  | fail => trivial
  | read _ => trivial
  | sample _ => trivial
  | grind _ _ => rfl
  | commit _ _ _ _ => ⟨rfl, rfl, rfl⟩
  | query _ _ _ => ⟨rfl, rfl⟩

theorem SameNode.isMove {q q' : VerifierProgram β} (h : SameNode q' q) : q'.IsMove ↔ q.IsMove := by
  cases q' <;> cases q <;> first | exact (h : False).elim | exact Iff.rfl

/-! ## Replacing continuations -/

section Replace

variable {p : VerifierProgram α} {f g : α → VerifierProgram β}

/-- Past a return of `p` at a value where `g` differs from `f`. -/
def BadAt (p : VerifierProgram α) (f g : α → VerifierProgram β) (l : List Ev) : Prop :=
  ∃ a l₁ l₂, p.retSplit l = some (a, l₁, l₂) ∧ g a ≠ f a

theorem badAt_append {l : List Ev} (l' : List Ev) (h : BadAt p f g l) : BadAt p f g (l ++ l') := by
  obtain ⟨a, l₁, l₂, hs, hne⟩ := h
  exact ⟨a, l₁, l₂ ++ l', retSplit_append l' hs, hne⟩

/-- Before `p` returns, nothing is bad. -/
theorem not_badAt_nil (hp : ∀ a, p ≠ ret a) : ¬ BadAt p f g [] := by
  rintro ⟨a, l₁, l₂, hs, -⟩
  obtain ⟨he, h⟩ := retSplit_eq_some_iff.1 hs
  obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 he.symm
  simp only [after, Option.some.injEq] at h
  exact hp a h

/-- `p.bind g` does not return past a return of `p` at a value where `g` differs. -/
theorem not_badAt_of_ret (hfg : ∀ a, g a = f a ∨ (g a).NeverRet) {l : List Ev} {b : β}
    (h : (p.bind g).after l = some (ret b)) : ¬ BadAt p f g l := by
  rintro ⟨a, l₁, l₂, hs, hne⟩
  rw [after_bind_of_retSplit_eq_some g hs] at h
  exact (hfg a).resolve_left hne l₂ b h

/-- **Elsewhere the two programs are at nodes of the same kind.** -/
theorem sameNode_of_not_badAt {l : List Ev} {q : VerifierProgram β} (hb : ¬ BadAt p f g l)
    (h : (p.bind g).after l = some q) :
    ∃ q', (p.bind f).after l = some q' ∧ SameNode q' q := by
  rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · rw [after_bind_of_retSplit_eq_none g p l hs] at h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨r.bind f, by rw [after_bind_of_retSplit_eq_none f p l hs, hr]; rfl, ?_⟩
    cases r with
    | ret a => exact absurd hr (after_ne_ret_of_retSplit_eq_none hs a)
    | fail => trivial
    | read _ => trivial
    | sample _ => trivial
    | grind _ _ => rfl
    | commit _ _ _ _ => exact ⟨rfl, rfl, rfl⟩
    | query _ _ _ => exact ⟨rfl, rfl⟩
  · have he : g a = f a := Classical.byContradiction fun hne ↦ hb ⟨a, l₁, l₂, hs, hne⟩
    refine ⟨q, ?_, sameNode_refl q⟩
    rw [after_bind_of_retSplit_eq_some f hs, ← he, ← after_bind_of_retSplit_eq_some g hs, h]

/-- **Where `p.bind g` returns, `p.bind f` returns the same value.** -/
theorem after_ret_of_bind (hfg : ∀ a, g a = f a ∨ (g a).NeverRet) {l : List Ev} {b : β}
    (h : (p.bind g).after l = some (ret b)) : (p.bind f).after l = some (ret b) := by
  obtain ⟨q', hq', hs⟩ := sameNode_of_not_badAt (not_badAt_of_ret hfg h) h
  cases q' with
  | ret a =>
    obtain rfl : a = b := hs
    exact hq'
  | _ => exact (hs : False).elim

/-- A local run of `p.bind g` that is not bad is one of `p.bind f`. -/
theorem reach_of_not_badAt {h₀ l : List Ev} (hl : (p.bind g).Reach h₀ l) (hb : ¬ BadAt p f g l) :
    (p.bind f).Reach h₀ l := by
  induction hl with
  | nil => exact .nil
  | @read l k x _ ha ih =>
    have hb' : ¬ BadAt p f g l := fun h ↦ hb (badAt_append _ h)
    obtain ⟨q', hq', hs⟩ := sameNode_of_not_badAt hb' ha
    cases q' with
    | read _ => exact .read x (ih hb') hq'
    | _ => exact (hs : False).elim
  | @sample l k c _ ha ih =>
    have hb' : ¬ BadAt p f g l := fun h ↦ hb (badAt_append _ h)
    obtain ⟨q', hq', hs⟩ := sameNode_of_not_badAt hb' ha
    cases q' with
    | sample _ => exact .sample c (ih hb') hq'
    | _ => exact (hs : False).elim
  | @grind l b k _ ha ih =>
    have hb' : ¬ BadAt p f g l := fun h ↦ hb (badAt_append _ h)
    obtain ⟨q', hq', hs⟩ := sameNode_of_not_badAt hb' ha
    cases q' with
    | grind b' _ =>
      obtain rfl : b' = b := hs
      exact .grind (ih hb') hq'
    | _ => exact (hs : False).elim
  | @commit l ht w r k word _ ha hw ih =>
    have hb' : ¬ BadAt p f g l := fun h ↦ hb (badAt_append _ h)
    obtain ⟨q', hq', hs⟩ := sameNode_of_not_badAt hb' ha
    cases q' with
    | commit ht' w' r' _ =>
      obtain ⟨rfl, rfl, rfl⟩ : ht' = ht ∧ w' = w ∧ r' = r := hs
      exact .commit word (ih hb') hq' hw
    | _ => exact (hs : False).elim
  | @query l i ps k rows _ ha hans ih =>
    have hb' : ¬ BadAt p f g l := fun h ↦ hb (badAt_append _ h)
    obtain ⟨q', hq', hs⟩ := sameNode_of_not_badAt hb' ha
    cases q' with
    | query i' ps' _ =>
      obtain ⟨rfl, rfl⟩ : i' = i ∧ ps' = ps := hs
      exact .query (ih hb') hq' hans
    | _ => exact (hs : False).elim

end Replace

end VerifierProgram

open VerifierProgram

namespace Spec

variable {p : VerifierProgram α} {f g : α → VerifierProgram β} {Pre : List Ev → Prop}
  {Post : β → List Ev → Prop} {εmax L T : ENNReal}

open Classical in
/-- **Replacing continuations by ones that never return keeps a specification.** -/
noncomputable def bindNeverRet (hfg : ∀ a, g a = f a ∨ (g a).NeverRet)
    (S : Spec (p.bind f) Pre Post εmax L T) : Spec (p.bind g) Pre Post εmax L T where
  Invalid h₀ l := S.Invalid h₀ l ∨ BadAt p f g l
  V h₀ l := if BadAt p f g l then 0 else S.V h₀ l
  le_one h₀ l := by
    split_ifs
    exacts [zero_le_one, S.le_one h₀ l]
  start_invalid h₀ hp := .inl (S.start_invalid h₀ hp)
  start_V h₀ hp := by
    split_ifs
    exacts [zero_le, S.start_V h₀ hp]
  read {h₀ l k} x hl ha hD := by
    by_cases hb : BadAt p f g (l ++ [Ev.read x])
    · exact .inr hb
    · have hb' : ¬ BadAt p f g l := fun h ↦ hb (badAt_append _ h)
      obtain ⟨q', hq', hs⟩ := sameNode_of_not_badAt hb' ha
      cases q' with
      | read _ => exact .inl (S.read x (reach_of_not_badAt hl hb') hq' (hD.resolve_right hb'))
      | _ => exact (hs : False).elim
  grind {h₀ l b k} hl ha hD := by
    by_cases hb : BadAt p f g (l ++ [Ev.grind b])
    · exact .inr hb
    · have hb' : ¬ BadAt p f g l := fun h ↦ hb (badAt_append _ h)
      obtain ⟨q', hq', hs⟩ := sameNode_of_not_badAt hb' ha
      cases q' with
      | grind b' _ =>
        obtain rfl : b' = b := hs
        exact .inl (S.grind (reach_of_not_badAt hl hb') hq' (hD.resolve_right hb'))
      | _ => exact (hs : False).elim
  commit {h₀ l ht w r k} word hl ha hw hD := by
    by_cases hb : BadAt p f g (l ++ [Ev.commit ht w word])
    · exact .inr hb
    · have hb' : ¬ BadAt p f g l := fun h ↦ hb (badAt_append _ h)
      obtain ⟨q', hq', hs⟩ := sameNode_of_not_badAt hb' ha
      cases q' with
      | commit ht' w' r' _ =>
        obtain ⟨rfl, rfl, rfl⟩ : ht' = ht ∧ w' = w ∧ r' = r := hs
        exact .inl (S.commit word (reach_of_not_badAt hl hb') hq' hw (hD.resolve_right hb'))
      | _ => exact (hs : False).elim
  sample {h₀ l k} hl ha := by
    by_cases hb : BadAt p f g l
    · have hb' : ∀ c, BadAt p f g (l ++ [Ev.sample c]) := fun c ↦ badAt_append _ hb
      simp only [hb, hb', ↓reduceIte, Finset.sum_const_zero, mul_zero, le_refl]
    · rw [ite_eq_right hb]
      obtain ⟨q', hq', hs⟩ := sameNode_of_not_badAt hb ha
      cases q' with
      | sample _ =>
        refine le_trans ?_ (S.sample (reach_of_not_badAt hl hb) hq')
        gcongr with c
        split_ifs
        exacts [zero_le, le_rfl]
      | _ => exact (hs : False).elim
  query {h₀ l i ps k rows} hl ha hans := by
    by_cases hb : BadAt p f g l
    · rw [ite_eq_left (badAt_append _ hb), ite_eq_left hb]
    · rw [ite_eq_right hb]
      obtain ⟨q', hq', hs⟩ := sameNode_of_not_badAt hb ha
      cases q' with
      | query i' ps' _ =>
        obtain ⟨rfl, rfl⟩ : i' = i ∧ ps' = ps := hs
        refine le_trans ?_ (S.query (reach_of_not_badAt hl hb) hq' hans)
        split_ifs
        exacts [zero_le, le_rfl]
      | _ => exact (hs : False).elim
  moveEnd {h₀ l q} hl ha hm hD := by
    have hb : ¬ BadAt p f g l := fun h ↦ hD (.inr h)
    rw [ite_eq_right hb]
    obtain ⟨q', hq', hs⟩ := sameNode_of_not_badAt hb ha
    exact S.moveEnd (reach_of_not_badAt hl hb) hq' (hs.isMove.2 hm) fun h ↦ hD (.inl h)
  retEnd {h₀ l a} hl ha hD := by
    have hb : ¬ BadAt p f g l := fun h ↦ hD (.inr h)
    rw [ite_eq_right hb]
    exact S.retEnd (reach_of_not_badAt hl hb) (after_ret_of_bind hfg ha) fun h ↦ hD (.inl h)
  retInvalid {h₀ l a} hl ha hD := by
    have hb := not_badAt_of_ret hfg ha
    rw [ite_eq_right hb]
    exact S.retInvalid (reach_of_not_badAt hl hb) (after_ret_of_bind hfg ha) (hD.resolve_right hb)
  post {h₀ l a} hl ha hD :=
    have hb := not_badAt_of_ret hfg ha
    S.post (reach_of_not_badAt hl hb) (after_ret_of_bind hfg ha) (hD.resolve_right hb)
  bound {h₀ l} hl hne hm hD := by
    by_cases hb : BadAt p f g l
    · rw [ite_eq_left hb, mul_zero]
      exact zero_le
    · rw [ite_eq_right hb]
      exact S.bound (reach_of_not_badAt hl hb) hne hm (hD.resolve_right hb)

theorem bindNeverRet_D (hfg : ∀ a, g a = f a ∨ (g a).NeverRet)
    (S : Spec (p.bind f) Pre Post εmax L T) :
    (S.bindNeverRet hfg).Invalid = fun h₀ l ↦ S.Invalid h₀ l ∨ BadAt p f g l := rfl

end Spec

end
end Iop
