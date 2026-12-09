module

public import Common.Probability

/-!
# Structural query costs of core oracle programs

Bounds hold for every sequence of answers, including answers that are inconsistent with one
another. Sequencing adds the maximum cost of the continuation on each possible first result.
-/

public section
namespace Rpm.Free.QueryCostAtMost

variable {ι α β : Type} {A : ι → Type} {w : ι → Nat}

theorem mono {c : Free ι A α} {a b : Nat} (h : c.QueryCostAtMost w a) (le : a ≤ b) :
    c.QueryCostAtMost w b := by
  induction c generalizing a b with
  | pure => trivial
  | query q k ih => exact ⟨h.1.trans le, fun i ↦ ih i (h.2 i) (Nat.sub_le_sub_right le _)⟩

theorem bind {c : Free ι A α} {f : α → Free ι A β} {a b : Nat}
    (h : c.QueryCostAtMost w a) (hf : ∀ x, (f x).QueryCostAtMost w b) :
    (c >>= f).QueryCostAtMost w (a+b) := by
  induction c generalizing a with
  | pure x => exact (hf x).mono (by omega)
  | query q k ih =>
    have hq := h.1
    exact ⟨by omega, fun i ↦ (ih i (h.2 i)).mono (by omega)⟩

theorem map {c : Free ι A α} {a : Nat} (h : c.QueryCostAtMost w a) (f : α → β) :
    (f <$> c).QueryCostAtMost w a :=
  h.bind (b := 0) fun _ ↦ trivial

theorem ask (q : ι) : (Free.ask (A := A) q).QueryCostAtMost w (w q) :=
  ⟨le_rfl, fun _ ↦ trivial⟩

end Rpm.Free.QueryCostAtMost
