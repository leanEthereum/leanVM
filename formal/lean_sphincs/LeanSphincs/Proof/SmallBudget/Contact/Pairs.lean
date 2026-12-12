module

public import LeanSphincs.Proof.SmallBudget.Contact.Weights

@[expose] public section

/-! The order of first records: a recorded FORS leaf query `g` is later than `f` when its first record
comes after the first record of `f` (`Later`). Also the guesses of a run, capped coefficients and settled leaves
(`D = digestBits`, 144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

/-! ### The order of first records -/

section Older

variable {α : Type}

/-- `a` was first recorded before the first record of `b`, in a list of records with the newest first. -/
def Older (L : List α) (a b : α) : Prop := ∃ l₁ l₂, L = l₁ ++ b :: l₂ ∧ b ∉ l₂ ∧ a ∈ l₂

theorem older_cons {x : α} {L : List α} {a b : α} :
    Older (x :: L) a b ↔ Older L a b ∨ (b = x ∧ x ∉ L ∧ a ∈ L) := by
  constructor
  · rintro ⟨l₁, l₂, h, hb, ha⟩
    cases l₁ with
    | nil =>
        rw [List.nil_append, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := h
        subst h2
        exact Or.inr ⟨h1.symm, by rw [h1]; exact hb, ha⟩
    | cons y l₁ =>
        rw [List.cons_append, List.cons.injEq] at h
        exact Or.inl ⟨l₁, l₂, h.2, hb, ha⟩
  · rintro (⟨l₁, l₂, h, hb, ha⟩ | ⟨h1, hx, ha⟩)
    · exact ⟨x :: l₁, l₂, by rw [h, List.cons_append], hb, ha⟩
    · exact ⟨[], L, by rw [h1, List.nil_append], by rw [h1]; exact hx, ha⟩

theorem older_append {L : List α} {b : α} (hb : b ∈ L) (pre : List α) (a : α) :
    Older (pre ++ L) a b ↔ Older L a b := by
  induction pre with
  | nil => rw [List.nil_append]
  | cons x pre ih =>
      rw [List.cons_append, older_cons, ih]
      refine ⟨fun h => h.elim id fun h' => ?_, Or.inl⟩
      obtain ⟨hbx, hx, -⟩ := h'
      rw [← hbx] at hx
      exact absurd (List.mem_append_right pre hb) hx

theorem older_total {L : List α} {a b : α} (hab : a ≠ b) (ha : a ∈ L) (hb : b ∈ L) :
    Older L a b ∨ Older L b a := by
  induction L with
  | nil => cases ha
  | cons x M ih =>
      rw [older_cons, older_cons]
      by_cases haM : a ∈ M
      · by_cases hbM : b ∈ M
        · rcases ih haM hbM with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
        · have hbx : b = x := (List.mem_cons.1 hb).resolve_right hbM
          exact Or.inl (Or.inr ⟨hbx, hbx ▸ hbM, haM⟩)
      · have hax : a = x := (List.mem_cons.1 ha).resolve_right haM
        have hbM : b ∈ M := (List.mem_cons.1 hb).resolve_left fun h => hab (hax.trans h.symm)
        exact Or.inr (Or.inr ⟨hax, hax ▸ haM, hbM⟩)

theorem Older.mem {L : List α} {a b : α} (h : Older L a b) : a ∈ L ∧ b ∈ L := by
  obtain ⟨l₁, l₂, rfl, -, ha⟩ := h
  exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ ha), List.mem_append_right _ (by simp)⟩

end Older

/-- `g` was recorded after `f`: the first record of `f` is older than the first record of `g`. -/
def Later (s : St) (f g : FIn) : Prop := Older s.guesses (f.inC, f.v) (g.inC, g.v)

theorem Later.recd {s : St} {f g : FIn} (h : Later s f g) : Ctx.Recd s f ∧ Ctx.Recd s g := Older.mem h

theorem FIn.key_inj {f g : FIn} (h : (f.inC, f.v) = (g.inC, g.v)) : f = g := by
  obtain ⟨i, k, l, v⟩ := f
  obtain ⟨i', k', l', v'⟩ := g
  simp only [FIn.inC, Prod.mk.injEq, Coordinate.fors.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, -⟩, rfl⟩ := h
  rfl

end leanSphincs.Security.PotentialA

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView ForsSigner HiddenBridge
open PotentialA

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

section Suffix

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

theorem costStep_guesses (input : (SourceCostSpec HashInput HashOutput Coordinate).Domain) (s : St) :
    ∀ r ∈ support (costStep model input s), ∃ pre, r.2.guesses = pre ++ s.guesses := by
  intro r hr
  rcases input with (draw | (bytes | coordinate)) | amount
  · change r ∈ support ((fun v => (v, s)) <$> (liftM (unifSpec.query draw) : ProbComp _)) at hr
    rw [support_map] at hr
    obtain ⟨v, _, rfl⟩ := hr
    exact ⟨[], rfl⟩
  · rw [costStep_ordinary] at hr
    rcases ordinaryStep_shape bytes s r hr with ⟨_, h1 | ⟨_, h1⟩⟩ | ⟨a, v, _, _, ⟨_, h1⟩ | ⟨_, h1⟩⟩ |
        ⟨a, v, val, _, h1⟩
    · exact ⟨[], by rw [h1]; rfl⟩
    · exact ⟨[], by rw [h1]; rfl⟩
    · exact ⟨[_], by rw [h1]; rfl⟩
    · exact ⟨[_], by rw [h1]; rfl⟩
    · exact ⟨[], by rw [h1]; rfl⟩
  · change r ∈ support (sampleCoordinate coordinate s) at hr
    rw [sampleCoordinate_expose _ s r hr]
    exact ⟨[], rfl⟩
  · change r ∈ support (pure ((), s) : ProbComp _) at hr
    rw [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨[], rfl⟩

theorem interp_guesses_suffix {α : Type} (computation : OracleComp CostSpec α) :
    ∀ budget (s : St), ∀ out ∈ support (interp tg initial model computation budget s),
      ∃ pre, out.2.guesses = pre ++ s.guesses := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget s out hout
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact ⟨[], rfl⟩
  | query_bind input next ih =>
      intro budget s out hout
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
        obtain ⟨pre1, h1⟩ := costStep_guesses model input s result hresult
        obtain ⟨pre2, h2⟩ := ih result.1 _ result.2 inner hinner
        exact ⟨pre2 ++ pre1, by rw [List.append_assoc, ← h1]; exact h2⟩
      · rw [support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact ⟨[], rfl⟩

end Suffix

/-! ### Capped coefficients -/

theorem tsum_min_leF {α : Type} (mx : ProbComp α) (X : α → ℝ≥0∞) :
    ∑' a, Pr{let x ← mx}[x = a] * min 1 (X a) ≤ min 1 (∑' a, Pr{let x ← mx}[x = a] * X a) := by
  refine le_min ?_ (tsum_le_tsum fun a => mul_le_mul_right (min_le_right _ _) _)
  calc ∑' a, Pr{let x ← mx}[x = a] * min 1 (X a) ≤ ∑' a, Pr{let x ← mx}[x = a] * 1 :=
        tsum_le_tsum fun a => mul_le_mul_right (min_le_left _ _) _
    _ = ∑' a, Pr{let x ← mx}[x = a] := by simp only [mul_one]
    _ ≤ 1 := (OracleComp.tsum_prEvent_le_one _)

/-- The leaf of a FORS leaf query is opened by a reveal of its secret. -/
def Settled (R : List Coordinate) (f : FIn) : Prop := f.inC ∈ R

theorem wsum_mono_g (K : Ctx) {g g' : FIn → ℝ≥0∞} (h : ∀ f, g f ≤ g' f) (s : St) : K.wsum g s ≤ K.wsum g' s := by
  unfold Ctx.wsum
  refine Finset.sum_le_sum fun f _ => ?_
  split_ifs
  · exact mul_le_mul_left (h f) _
  · exact le_rfl

end leanSphincs.Security.ForsPotential
