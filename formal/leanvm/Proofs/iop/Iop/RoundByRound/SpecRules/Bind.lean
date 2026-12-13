/-
  Iop.RoundByRound.SpecRules.Bind

  The structural rules of the specification calculus: consequence, sequencing (`Spec.bind`),
  and case splits on values.
-/

module

public import Iop.RoundByRound.SpecRules.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Structural rules for specifications

* `Spec.mono`: strengthen the precondition, weaken the postcondition, raise `εmax` and the
  entry error, lower the continuation error.
* `Spec.bind`: from `S : Spec p Pre Post εmax Lp Lf` and `F : ∀ a, Spec (f a) (Post a) Q εmax
  Lf T`, a specification `Spec (p.bind f) Pre Q εmax Lp T`. Its invalid state (`Spec.bindInvalid`) and
  potential (`Spec.bindV`) are `p`'s strictly inside `p`; at a return of `p` at `l₁` the invalid
  state is `p`'s and `f a`'s start's, the potential `f a`'s start's in `p`'s invalid state and `1`
  outside it; after the return, `f a`'s. The potential at a return in an invalid state is at most
  `Lf` (`f`'s entry error) and so at most `p`'s (`retInvalid` of `S`), which is what makes `p`'s
  supermartingale and bound carry over.
* `Spec.bind'`: the same for `p >>= f`; `Spec.ite`, `Spec.congr`: case splits; `Spec.dead`: any
  program from an unsatisfiable precondition; `Spec.hold`: any program from a precondition no
  challenge or move changes, which gives the postcondition.
* `Spec.ofMapRet`: a specification of `p.bind (ret ∘ f)` read on `p`; `Spec.atStart`: from one
  start history `h₀`, the postcondition also gets the run after `h₀` that returned.
-/

namespace Iop

open Common.Parameters Iop.VerifierProgram

@[expose] public section

variable {α β : Type}

/-- The average of a function into `[0, 1]` over the challenges is at most `1`. -/
theorem avg_le_one (g : E → ENNReal) (hg : ∀ c, g c ≤ 1) :
    (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, g c ≤ 1 := by
  calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, g c
      ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ _c : E, (1 : ENNReal) := by gcongr with c; exact hg c
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact ENNReal.inv_mul_cancel (by simp) (by simp)

namespace VerifierProgram

/-- A local run of `p.bind f` is strictly inside `p`, at `p`'s node followed by `f`, or at or
after a return of `p`, in a run of `f a`. -/
theorem reach_bind_pos {p : VerifierProgram α} {f : α → VerifierProgram β} {h₀ l : List Ev}
    (hl : (p.bind f).Reach h₀ l) :
    (p.retSplit l = none ∧ p.Reach h₀ l ∧ ∃ q, p.after l = some q ∧ (∀ a, q ≠ ret a) ∧
        (p.bind f).after l = some (q.bind f)) ∨
      ∃ a l₁ l₂, p.retSplit l = some (a, l₁, l₂) ∧ l = l₁ ++ l₂ ∧ p.Reach h₀ l₁ ∧
        p.after l₁ = some (ret a) ∧ (f a).Reach (h₀ ++ l₁) l₂ ∧
        (p.bind f).after l = (f a).after l₂ := by
  rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · have hr := reach_of_reach_bind hl hs
    obtain ⟨q, hq⟩ := hr.after_isSome
    refine .inl ⟨rfl, hr, q, hq, fun a h ↦ after_ne_ret_of_retSplit_eq_none hs a (h ▸ hq), ?_⟩
    rw [after_bind_of_retSplit_eq_none f p l hs, hq]
    rfl
  · obtain ⟨h1, h2⟩ := reach_of_reach_bind_of_retSplit hl hs
    obtain ⟨he, ha⟩ := retSplit_eq_some_iff.1 hs
    exact .inr ⟨a, l₁, l₂, rfl, he, h1, ha, h2, after_bind_of_retSplit_eq_some f hs⟩

/-- `p` at a return is found by `retSplit` there. -/
theorem retSplit_self {p : VerifierProgram α} {l : List Ev} {a : α} (h : p.after l = some (ret a)) :
    p.retSplit l = some (a, l, []) := by
  simpa using retSplit_of_after p l [] h

/-- A local run of `p` is a local run of `p.bind f`: inside `p`, `p.bind f` is at `p`'s node
followed by `f`. -/
theorem reach_bind_of_reach {p : VerifierProgram α} (f : α → VerifierProgram β) {h₀ l : List Ev}
    (hl : p.Reach h₀ l) : (p.bind f).Reach h₀ l := by
  induction hl with
  | nil => exact .nil
  | read x _ ha ih => exact .read x ih (after_bind_of_after f _ _ ha)
  | sample c _ ha ih => exact .sample c ih (after_bind_of_after f _ _ ha)
  | grind _ ha ih => exact .grind ih (after_bind_of_after f _ _ ha)
  | commit word _ ha hw ih => exact .commit word ih (after_bind_of_after f _ _ ha) hw
  | query _ ha hans ih => exact .query ih (after_bind_of_after f _ _ ha) hans

end VerifierProgram

namespace Spec

variable {p : VerifierProgram α} {Pre Pre' : List Ev → Prop} {Post Post' : α → List Ev → Prop}
  {εmax εmax' L L' T T' : ENNReal}

/-! ## Consequence -/

/-- **Consequence**: a stronger precondition, a weaker postcondition, a larger `εmax` and entry
error, a smaller continuation error. -/
def mono (S : Spec p Pre Post εmax L T) (hPre : ∀ h, Pre' h → Pre h)
    (hPost : ∀ a h, Post a h → Post' a h) (hε : εmax ≤ εmax') (hL : L ≤ L') (hT : T' ≤ T) :
    Spec p Pre' Post' εmax' L' T' where
  Invalid := S.Invalid
  V := S.V
  le_one := S.le_one
  start_invalid h hp := S.start_invalid h (hPre h hp)
  start_V h hp := (S.start_V h (hPre h hp)).trans hL
  read := S.read
  grind := S.grind
  commit := S.commit
  sample := S.sample
  query := S.query
  moveEnd := S.moveEnd
  retEnd := S.retEnd
  retInvalid hl ha hD := le_trans (min_le_min_left 1 hT) (S.retInvalid hl ha hD)
  post hl ha hD := hPost _ _ (S.post hl ha hD)
  bound hl hne hm hD := (S.bound hl hne hm hD).trans hε

/-- **A dead branch**: any program from an unsatisfiable precondition, with any entry error (the
state is never invalid and the potential is `1`). -/
def dead : Spec p (fun _ ↦ False) Post εmax L T where
  Invalid _ _ := False
  V _ _ := 1
  le_one _ _ := le_rfl
  start_invalid _ h := h
  start_V _ h := h.elim
  read := by intros; contradiction
  grind := by intros; contradiction
  commit := by intros; contradiction
  sample := by intros; exact avg_le_one _ fun _ ↦ le_rfl
  query := by intros; exact le_rfl
  moveEnd := by intros; exact le_rfl
  retEnd := by intros; exact le_rfl
  retInvalid := by intros; contradiction
  post := by intros; contradiction
  bound := by intros; contradiction

open Classical in
/-- **A held precondition**: a proposition `Inv` that no history changes and that gives the
postcondition at every return. The invalid state is `Inv`, the potential the follower's lead
throughout: no
challenge escapes. -/
noncomputable def hold {Inv : Prop} (hpost : Inv → ∀ a h, Post a h) (hT : T ≤ εmax) :
    Spec p (fun _ ↦ Inv) Post εmax T T where
  Invalid _ _ := Inv
  V _ _ := if Inv then min 1 T else 1
  le_one _ _ := by split_ifs <;> simp
  start_invalid _ h := h
  start_V _ h := by simp only [h, ↓reduceIte]; exact min_le_right _ _
  read _ _ _ hD := hD
  grind _ _ hD := hD
  commit _ _ _ _ hD := hD
  sample _ _ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  query _ _ _ := le_rfl
  moveEnd _ _ _ hD := by simp [hD]
  retEnd _ _ hD := by simp [hD]
  retInvalid _ _ hD := by simp [hD]
  post _ _ hD := hpost hD _ _
  bound _ _ _ hD := by
    simp only [hD, ↓reduceIte]
    calc (2 : ENNReal)⁻¹ ^ _ * min 1 T ≤ 1 * min 1 T := by
          gcongr; exact pow_le_one₀ bot_le (ENNReal.inv_le_one.2 one_le_two)
      _ ≤ εmax := by rw [one_mul]; exact (min_le_right _ _).trans hT

open Classical in
/-- **An existential precondition**: a family of specifications, one per witness `i` of the
precondition, is a specification from `∃ i, Pre i`, the witness chosen from the start history
(the invalid state and the potential depend on the start history only through it). -/
noncomputable def exPre {ι : Type} {Pre : ι → List Ev → Prop}
    (S : ∀ i, Spec p (Pre i) Post εmax L T) : Spec p (fun h ↦ ∃ i, Pre i h) Post εmax L T where
  Invalid h₀ l := if h : ∃ i, Pre i h₀ then (S h.choose).Invalid h₀ l else False
  V h₀ l := if h : ∃ i, Pre i h₀ then (S h.choose).V h₀ l else 1
  le_one h₀ l := by split_ifs <;> first | exact (S _).le_one _ _ | exact le_rfl
  start_invalid h₀ h := by rw [dite_eq_left h]; exact (S _).start_invalid h₀ h.choose_spec
  start_V h₀ h := by rw [dite_eq_left h]; exact (S _).start_V h₀ h.choose_spec
  read x hl ha hD := by
    split_ifs at hD ⊢ with h
    exact (S _).read x hl ha hD
  grind hl ha hD := by
    split_ifs at hD ⊢ with h
    exact (S _).grind hl ha hD
  commit word hl ha hw hD := by
    split_ifs at hD ⊢ with h
    exact (S _).commit word hl ha hw hD
  sample hl ha := by
    split_ifs with h
    · exact (S _).sample hl ha
    · exact avg_le_one _ fun _ ↦ le_rfl
  query hl ha hq := by
    split_ifs with h
    · exact (S _).query hl ha hq
    · exact le_rfl
  moveEnd hl ha hm hD := by
    split_ifs at hD ⊢ with h
    · exact (S _).moveEnd hl ha hm hD
    · exact le_rfl
  retEnd hl ha hD := by
    split_ifs at hD ⊢ with h
    · exact (S _).retEnd hl ha hD
    · exact le_rfl
  retInvalid hl ha hD := by
    split_ifs at hD ⊢ with h
    exact (S _).retInvalid hl ha hD
  post hl ha hD := by
    split_ifs at hD with h
    exact (S _).post hl ha hD
  bound hl hne hm hD := by
    split_ifs at hD ⊢ with h
    exact (S _).bound hl hne hm hD

/-- Transport along an equality of programs (for a `match` or a definitional unfolding). -/
def congr {p' : VerifierProgram α} (h : p = p') (S : Spec p Pre Post εmax L T) :
    Spec p' Pre Post εmax L T := h ▸ S

/-- **Case split** on a decidable proposition. -/
def ite {c : Prop} [Decidable c] {p₁ p₂ : VerifierProgram α} (S₁ : c → Spec p₁ Pre Post εmax L T)
    (S₂ : ¬ c → Spec p₂ Pre Post εmax L T) : Spec (if c then p₁ else p₂) Pre Post εmax L T :=
  if h : c then (S₁ h).congr (by simp [h]) else (S₂ h).congr (by simp [h])

/-! ## Sequencing -/

section Bind

variable {f : α → VerifierProgram β} {Q : β → List Ev → Prop} {Lp Lf : ENNReal}
  (S : Spec p Pre Post εmax Lp Lf) (F : ∀ a, Spec (f a) (Post a) Q εmax Lf T)

/-- The invalid state of `p.bind f`: `p`'s strictly inside `p`; at a return of `p`, `p`'s and the
start invalid state of `f a`; after it, `f a`'s. -/
def bindInvalid (h₀ l : List Ev) : Prop :=
  match p.retSplit l with
  | none => S.Invalid h₀ l
  | some (a, l₁, l₂) => (l₂ = [] → S.Invalid h₀ l₁) ∧ (F a).Invalid (h₀ ++ l₁) l₂

open Classical in
/-- The potential of `p.bind f`: `p`'s strictly inside `p`; at a return of `p`, the start
potential of `f a` in `p`'s invalid state and `1` outside it; after it, `f a`'s. -/
noncomputable def bindV (h₀ l : List Ev) : ENNReal :=
  match p.retSplit l with
  | none => S.V h₀ l
  | some (a, l₁, l₂) => if l₂ = [] ∧ ¬ S.Invalid h₀ l₁ then 1 else (F a).V (h₀ ++ l₁) l₂

variable {S F}

theorem bindInvalid_none {h₀ l : List Ev} (hs : p.retSplit l = none) :
    bindInvalid S F h₀ l ↔ S.Invalid h₀ l := by
  unfold bindInvalid; rw [hs]

theorem bindInvalid_some {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) :
    bindInvalid S F h₀ l ↔ (l₂ = [] → S.Invalid h₀ l₁) ∧ (F a).Invalid (h₀ ++ l₁) l₂ := by
  unfold bindInvalid; rw [hs]

theorem bindV_none {h₀ l : List Ev} (hs : p.retSplit l = none) :
    bindV S F h₀ l = S.V h₀ l := by
  unfold bindV; rw [hs]

open Classical in
theorem bindV_some {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) :
    bindV S F h₀ l = if l₂ = [] ∧ ¬ S.Invalid h₀ l₁ then 1 else (F a).V (h₀ ++ l₁) l₂ := by
  unfold bindV; rw [hs]

theorem bindInvalid_after {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hne : l₂ ≠ []) :
    bindInvalid S F h₀ l ↔ (F a).Invalid (h₀ ++ l₁) l₂ := by
  rw [bindInvalid_some hs]; simp [hne]

theorem bindV_after {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hne : l₂ ≠ []) :
    bindV S F h₀ l = (F a).V (h₀ ++ l₁) l₂ := by
  rw [bindV_some hs]; simp [hne]

/-- At a return of `p` in an invalid state, `f a` starts in an invalid state with a potential at
most `p`'s. -/
theorem ret_invalid {h₀ l₁ : List Ev} {a : α} (hp : p.Reach h₀ l₁)
    (ha : p.after l₁ = some (ret a)) (hD : S.Invalid h₀ l₁) :
    (F a).Invalid (h₀ ++ l₁) [] ∧ (F a).V (h₀ ++ l₁) [] ≤ S.V h₀ l₁ := by
  have hpost := S.post hp ha hD
  exact ⟨(F a).start_invalid _ hpost,
    le_trans (le_min ((F a).le_one _ _) ((F a).start_V _ hpost)) (S.retInvalid hp ha hD)⟩

/-- At a return of `p`, the potential of the composite is at most `p`'s. -/
theorem bindV_le_at_ret {h₀ l₁ : List Ev} {a : α} (hp : p.Reach h₀ l₁)
    (ha : p.after l₁ = some (ret a)) : bindV S F h₀ l₁ ≤ S.V h₀ l₁ := by
  rw [bindV_some (retSplit_self ha)]
  by_cases hD : S.Invalid h₀ l₁
  · simpa [hD] using (ret_invalid hp ha hD).2
  · simpa [hD] using S.retEnd hp ha hD

/-- At a return of `p` in an invalid state, the composite is in an invalid state. -/
theorem bindInvalid_at_ret {h₀ l₁ : List Ev} {a : α} (hp : p.Reach h₀ l₁)
    (ha : p.after l₁ = some (ret a)) (hD : S.Invalid h₀ l₁) : bindInvalid S F h₀ l₁ :=
  (bindInvalid_some (retSplit_self ha)).2 ⟨fun _ ↦ hD, (ret_invalid hp ha hD).1⟩

/-- One event past a history strictly inside `p`: the composite's potential is at most `p`'s. -/
theorem bindV_le_child {h₀ l : List Ev} {e : Ev} (hs : p.retSplit l = none)
    (hp : p.Reach h₀ (l ++ [e])) : bindV S F h₀ (l ++ [e]) ≤ S.V h₀ (l ++ [e]) := by
  rcases hs' : p.retSplit (l ++ [e]) with _ | ⟨a, l₁, l₂⟩
  · rw [bindV_none hs']
  · obtain ⟨rfl, rfl⟩ := retSplit_concat hs hs'
    exact bindV_le_at_ret hp (by simpa using (retSplit_eq_some_iff.1 hs').2)

/-- One event past a history strictly inside `p`: `p`'s invalid state gives the composite's. -/
theorem bindInvalid_child {h₀ l : List Ev} {e : Ev} (hs : p.retSplit l = none)
    (hp : p.Reach h₀ (l ++ [e])) (hD : S.Invalid h₀ (l ++ [e])) : bindInvalid S F h₀ (l ++ [e]) := by
  rcases hs' : p.retSplit (l ++ [e]) with _ | ⟨a, l₁, l₂⟩
  · exact (bindInvalid_none hs').2 hD
  · obtain ⟨rfl, rfl⟩ := retSplit_concat hs hs'
    exact bindInvalid_at_ret hp (by simpa using (retSplit_eq_some_iff.1 hs').2) hD

/-- A prover move preserves the composite's invalid state, given that it preserves `p`'s and
`f a`'s. -/
theorem bindInvalid_keep {h₀ l : List Ev} (e : Ev) (hl : (p.bind f).Reach h₀ l) (hD : bindInvalid S F h₀ l)
    (hp : ∀ q, p.Reach h₀ l → p.after l = some q → (∀ a, q ≠ ret a) →
      (p.bind f).after l = some (q.bind f) → S.Invalid h₀ l →
        p.Reach h₀ (l ++ [e]) ∧ S.Invalid h₀ (l ++ [e]))
    (hf : ∀ a l₁ l₂, (f a).Reach (h₀ ++ l₁) l₂ → (f a).after l₂ = (p.bind f).after l →
      (F a).Invalid (h₀ ++ l₁) l₂ → (F a).Invalid (h₀ ++ l₁) (l₂ ++ [e])) :
    bindInvalid S F h₀ (l ++ [e]) := by
  rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
  · obtain ⟨hr', hD'⟩ := hp q hr hq hnr hb ((bindInvalid_none hs).1 hD)
    exact bindInvalid_child hs hr' hD'
  · rw [bindInvalid_after (retSplit_append [e] hs) (by simp)]
    exact hf a l₁ l₂ h2 hb.symm ((bindInvalid_some hs).1 hD).2

/-- In a valid state of the composite past a return of `p`: the potential is `1`, or `f a`'s in a
valid state of `f a`. -/
theorem bindV_of_not_bindInvalid {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hD : ¬ bindInvalid S F h₀ l) :
    1 ≤ bindV S F h₀ l ∨ (bindV S F h₀ l = (F a).V (h₀ ++ l₁) l₂ ∧ ¬ (F a).Invalid (h₀ ++ l₁) l₂) := by
  rw [bindInvalid_some hs] at hD
  rw [bindV_some hs]
  by_cases hc : l₂ = [] ∧ ¬ S.Invalid h₀ l₁
  · exact .inl (by simp [hc])
  · refine .inr ⟨by simp [hc], fun hF ↦ hD ⟨fun h ↦ ?_, hF⟩⟩
    by_contra hn
    exact hc ⟨h, hn⟩

/-- In the composite's invalid state past a return of `p`, the potential is `f a`'s. -/
theorem bindV_of_bindInvalid {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hD : bindInvalid S F h₀ l) :
    bindV S F h₀ l = (F a).V (h₀ ++ l₁) l₂ ∧ (F a).Invalid (h₀ ++ l₁) l₂ := by
  rw [bindInvalid_some hs] at hD
  rw [bindV_some hs]
  refine ⟨?_, hD.2⟩
  have : ¬ (l₂ = [] ∧ ¬ S.Invalid h₀ l₁) := fun ⟨h1, h2⟩ ↦ h2 (hD.1 h1)
  simp only [this, ite_false]

variable (S F)

/-- **Sequencing.** `p` specified with continuation error `Lf`, `f a` from `Post a` with entry
error `Lf`, give `p.bind f` from `Pre` with `p`'s entry error. -/
noncomputable def bind : Spec (p.bind f) Pre Q εmax Lp T where
  Invalid := bindInvalid S F
  V := bindV S F
  le_one h₀ l := by
    unfold bindV
    split
    · exact S.le_one _ _
    · split_ifs
      · exact le_rfl
      · exact (F _).le_one _ _
  start_invalid h₀ hPre := by
    rcases hs : p.retSplit [] with _ | ⟨a, l₁, l₂⟩
    · exact (bindInvalid_none hs).2 (S.start_invalid h₀ hPre)
    · obtain ⟨he, ha⟩ := retSplit_eq_some_iff.1 hs
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he.symm
      exact bindInvalid_at_ret .nil ha (S.start_invalid h₀ hPre)
  start_V h₀ hPre := by
    rcases hs : p.retSplit [] with _ | ⟨a, l₁, l₂⟩
    · rw [bindV_none hs]; exact S.start_V h₀ hPre
    · obtain ⟨he, ha⟩ := retSplit_eq_some_iff.1 hs
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he.symm
      exact (bindV_le_at_ret .nil ha).trans (S.start_V h₀ hPre)
  read := by
    intro h₀ l k x hl ha hD
    refine bindInvalid_keep _ hl hD (fun q hr hq hnr hb hD ↦ ?_)
      (fun a _ _ hr he hD ↦ (F a).read x hr (he.trans ha) hD)
    rw [ha] at hb
    cases q with
    | ret a => exact absurd rfl (hnr a)
    | read k' => exact ⟨.read x hr hq, S.read x hr hq hD⟩
    | _ => simp [VerifierProgram.bind] at hb
  grind := by
    intro h₀ l b k hl ha hD
    refine bindInvalid_keep _ hl hD (fun q hr hq hnr hb hD ↦ ?_)
      (fun a _ _ hr he hD ↦ (F a).grind hr (he.trans ha) hD)
    rw [ha] at hb
    cases q with
    | ret a => exact absurd rfl (hnr a)
    | grind b' k' =>
      simp only [VerifierProgram.bind, Option.some.injEq, VerifierProgram.grind.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact ⟨.grind hr hq, S.grind hr hq hD⟩
    | _ => simp [VerifierProgram.bind] at hb
  commit := by
    intro h₀ l ht w _ k word hl ha hw hD
    refine bindInvalid_keep _ hl hD (fun q hr hq hnr hb hD ↦ ?_)
      (fun a _ _ hr he hD ↦ (F a).commit word hr (he.trans ha) hw hD)
    rw [ha] at hb
    cases q with
    | ret a => exact absurd rfl (hnr a)
    | commit ht' w' r' k' =>
      simp only [VerifierProgram.bind, Option.some.injEq, VerifierProgram.commit.injEq] at hb
      obtain ⟨rfl, rfl, -⟩ := hb
      exact ⟨.commit word hr hq hw, S.commit word hr hq hw hD⟩
    | _ => simp [VerifierProgram.bind] at hb
  sample := by
    intro h₀ l k hl ha
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | sample k' =>
        rw [bindV_none hs]
        calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, bindV S F h₀ (l ++ [Ev.sample c])
            ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, S.V h₀ (l ++ [Ev.sample c]) := by
              gcongr with c
              exact bindV_le_child hs (.sample c hr hq)
          _ ≤ S.V h₀ l := S.sample hr hq
      | _ => simp [VerifierProgram.bind] at hb
    · have hfa : (f a).after l₂ = some (.sample k) := hb.symm.trans ha
      have hc : ∀ c, bindV S F h₀ (l ++ [Ev.sample c]) = (F a).V (h₀ ++ l₁) (l₂ ++ [Ev.sample c]) :=
        fun c ↦ bindV_after (retSplit_append [Ev.sample c] hs) (by simp)
      simp only [hc]
      rw [bindV_some hs]
      split_ifs
      · exact avg_le_one _ fun c ↦ (F a).le_one _ _
      · exact (F a).sample h2 hfa
  query := by
    intro h₀ l i ps k rows hl ha hans
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, he, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | query i' ps' k' =>
        simp only [VerifierProgram.bind, Option.some.injEq, VerifierProgram.query.injEq] at hb
        obtain ⟨rfl, rfl, -⟩ := hb
        rw [bindV_none hs]
        exact (bindV_le_child hs (.query hr hq hans)).trans (S.query hr hq hans)
      | _ => simp [VerifierProgram.bind] at hb
    · have hfa : (f a).after l₂ = some (.query i ps k) := hb.symm.trans ha
      rw [bindV_after (retSplit_append [Ev.query rows] hs) (by simp), bindV_some hs]
      split_ifs
      · exact (F a).le_one _ _
      · exact (F a).query h2 hfa (by rw [List.append_assoc, ← he]; exact hans)
  moveEnd := by
    intro h₀ l q' hl ha hm hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha, Option.some.injEq] at hb
      subst hb
      rw [bindV_none hs]
      exact S.moveEnd hr hq ((bind_isMove hnr).1 hm) (fun h ↦ hD ((bindInvalid_none hs).2 h))
    · rcases bindV_of_not_bindInvalid hs hD with h | ⟨h, hn⟩
      · exact h
      · rw [h]; exact (F a).moveEnd h2 (hb.symm.trans ha) hm hn
  retEnd := by
    intro h₀ l b hl ha hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | _ => simp [VerifierProgram.bind] at hb
    · rcases bindV_of_not_bindInvalid hs hD with h | ⟨h, hn⟩
      · exact h
      · rw [h]; exact (F a).retEnd h2 (hb.symm.trans ha) hn
  retInvalid := by
    intro h₀ l b hl ha hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | _ => simp [VerifierProgram.bind] at hb
    · obtain ⟨h, hF⟩ := bindV_of_bindInvalid hs hD
      rw [h]; exact (F a).retInvalid h2 (hb.symm.trans ha) hF
  post := by
    intro h₀ l b hl ha hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, he, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | _ => simp [VerifierProgram.bind] at hb
    · have := (F a).post h2 (hb.symm.trans ha) (bindV_of_bindInvalid hs hD).2
      rwa [List.append_assoc, ← he] at this
  bound := by
    intro h₀ l hl hne hm hD
    rcases reach_bind_pos hl with ⟨hs, hr, -, -, -, -⟩ | ⟨a, l₁, l₂, hs, he, h1, ha1, h2, hb⟩
    · rw [bindV_none hs]
      exact S.bound hr hne hm ((bindInvalid_none hs).1 hD)
    · obtain ⟨hV, hF⟩ := bindV_of_bindInvalid hs hD
      rw [hV]
      by_cases h₂ : l₂ = []
      · subst h₂
        simp only [List.append_nil] at he
        subst he
        have hD₁ := ((bindInvalid_some hs).1 hD).1 rfl
        exact le_trans (by gcongr; exact (ret_invalid h1 ha1 hD₁).2) (S.bound h1 hne hm hD₁)
      · subst he
        rw [grindBits_append h₂]
        exact (F a).bound h2 h₂ ((endsMove_append h₂).1 hm) hF

/-- The invalid state of a sequence. -/
theorem bind_invalid : (S.bind F).Invalid = bindInvalid S F := rfl

/-- **Sequencing** in `do`-notation. -/
noncomputable def bind' : Spec (p >>= f) Pre Q εmax Lp T := S.bind F

end Bind

/-! ## Reading a returned value, and where the run started -/

/-- **A returned value read through `f`**: a specification of `p.bind (ret ∘ f)` is one of `p`,
its postcondition read at `f a`. -/
def ofMapRet (f : α → β) {Q : β → List Ev → Prop}
    (S : Spec (p.bind fun a ↦ VerifierProgram.ret (f a)) Pre Q εmax L T) :
    Spec p Pre (fun a h ↦ Q (f a) h) εmax L T where
  Invalid := S.Invalid
  V := S.V
  le_one := S.le_one
  start_invalid := S.start_invalid
  start_V := S.start_V
  read x hl ha hD := S.read x (reach_bind_of_reach _ hl) (after_bind_of_after _ _ _ ha) hD
  grind hl ha hD := S.grind (reach_bind_of_reach _ hl) (after_bind_of_after _ _ _ ha) hD
  commit word hl ha hw hD :=
    S.commit word (reach_bind_of_reach _ hl) (after_bind_of_after _ _ _ ha) hw hD
  sample hl ha := S.sample (reach_bind_of_reach _ hl) (after_bind_of_after _ _ _ ha)
  query hl ha hans := S.query (reach_bind_of_reach _ hl) (after_bind_of_after _ _ _ ha) hans
  moveEnd hl ha hm hD := S.moveEnd (reach_bind_of_reach _ hl) (after_bind_of_after _ _ _ ha)
    ((bind_isMove fun a h ↦ by subst h; exact hm).2 hm) hD
  retEnd hl ha hD := S.retEnd (reach_bind_of_reach _ hl) (after_bind_of_after _ _ _ ha) hD
  retInvalid hl ha hD := S.retInvalid (reach_bind_of_reach _ hl) (after_bind_of_after _ _ _ ha) hD
  post hl ha hD := S.post (reach_bind_of_reach _ hl) (after_bind_of_after _ _ _ ha) hD
  bound hl hne hm hD := S.bound (reach_bind_of_reach _ hl) hne hm hD

open Classical in
/-- **Where the run started**: a specification from the one start history `h₀` also gives, where
the program returns in an invalid state, that the history is `h₀` followed by a run of the program
to that value. -/
noncomputable def atStart (h₀ : List Ev) (S : Spec p (fun h ↦ h = h₀ ∧ Pre h) Post εmax L T) :
    Spec p (fun h ↦ h = h₀ ∧ Pre h)
      (fun a h ↦ Post a h ∧ ∃ l, h = h₀ ++ l ∧ p.after l = some (.ret a)) εmax L T where
  Invalid h l := S.Invalid h l ∧ h = h₀
  V h l := if h = h₀ then S.V h l else 1
  le_one h l := by split_ifs; exacts [S.le_one h l, le_rfl]
  start_invalid h hp := ⟨S.start_invalid h hp, hp.1⟩
  start_V h hp := by rw [ite_eq_left hp.1]; exact S.start_V h hp
  read x hl ha hD := ⟨S.read x hl ha hD.1, hD.2⟩
  grind hl ha hD := ⟨S.grind hl ha hD.1, hD.2⟩
  commit word hl ha hw hD := ⟨S.commit word hl ha hw hD.1, hD.2⟩
  sample {h l k} hl ha := by
    by_cases h0 : h = h₀
    · simp only [ite_eq_left h0]; exact S.sample hl ha
    · simp only [ite_eq_right h0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)]
  query {h l i ps k rows} hl ha hans := by
    by_cases h0 : h = h₀
    · simp only [ite_eq_left h0]; exact S.query hl ha hans
    · simp only [ite_eq_right h0, le_refl]
  moveEnd {h l q} hl ha hm hD := by
    by_cases h0 : h = h₀
    · rw [ite_eq_left h0]; exact S.moveEnd hl ha hm fun hd ↦ hD ⟨hd, h0⟩
    · rw [ite_eq_right h0]
  retEnd {h l a} hl ha hD := by
    by_cases h0 : h = h₀
    · rw [ite_eq_left h0]; exact S.retEnd hl ha fun hd ↦ hD ⟨hd, h0⟩
    · rw [ite_eq_right h0]
  retInvalid {h l a} hl ha hD := by rw [ite_eq_left hD.2]; exact S.retInvalid hl ha hD.1
  post {h l a} hl ha hD := ⟨S.post hl ha hD.1, l, by rw [hD.2], ha⟩
  bound {h l} hl hne hm hD := by rw [ite_eq_left hD.2]; exact S.bound hl hne hm hD.1

end Spec

end
end Iop
