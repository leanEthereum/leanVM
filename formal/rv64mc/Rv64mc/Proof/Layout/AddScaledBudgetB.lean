/-
  Rv64mc.Proof.Layout.AddScaledBudgetB

  The heap `Form::add_scaled(f, os, w)` may use, stated over the Model: per term of `os` at most one insertion, a
  monomial's clone (`8 len + 7`, `len` at most `monoBound`, every monomial of `f` and `os` at most that long) and one
  `grow_one` of the terms' buffer (`growCharge`: `(3 cap + 9) 40 + 7` at a capacity of at most `f`'s terms and
  `os`'s). The Model facts the accounting needs: the terms after `t` steps number at most `f`'s and `t`
  (`length_foldl_step`), and each of their monomials is one of `f`'s or `os`'s, so at most `monoBound` long
  (`mono_foldl_step`).

  ## Main definitions

  * `monoBound`, `growCharge`, `insCharge`, `asBudget`

  ## Main results

  * `le_monoBound`, `length_addTerm`, `length_foldl_step`, `mono_foldl_step`
-/

import Rv64mc.Proof.Layout.AddScaledF

namespace Rv64mc.Proof.Layout.AddScaledBudgetB

open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-- The longest monomial of `f`'s and `os`'s terms. -/
def monoBound (f : Form) (os : List (List Nat × E)) : Nat :=
  ((f.terms ++ os).map fun x => x.1.length).foldr max 0

/-- `grow_one`'s heap at a capacity of at most `f`'s terms and `os`'s. -/
def growCharge (f : Form) (os : List (List Nat × E)) : Nat := (3 * (f.terms.length + os.length) + 9) * 40 + 7

/-- One insertion's heap: a monomial's clone and `grow_one`. -/
def insCharge (f : Form) (os : List (List Nat × E)) : Nat := 8 * monoBound f os + 7 + growCharge f os

/-- **`add_scaled`'s heap**: one insertion per term of `os`. -/
def asBudget (f : Form) (os : List (List Nat × E)) : Nat := os.length * insCharge f os

theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact le_trans (ih h) (Nat.le_max_right _ _)

theorem le_monoBound {f : Form} {os : List (List Nat × E)} {x : List Nat × E} (h : x ∈ f.terms ∨ x ∈ os) :
    x.1.length ≤ monoBound f os :=
  le_foldr_max (List.mem_map.2 ⟨x, List.mem_append.2 h, rfl⟩)

theorem length_addTerm (acc : List (List Nat × E)) (mo : List Nat) (c : E) :
    (Model.addTermRust acc mo c).length ≤ acc.length + 1 := by
  unfold Model.addTermRust
  dsimp only
  split
  · split
    · rw [List.length_set]; omega
    · rw [List.length_insertIdx]; split <;> omega
  · rw [List.length_insertIdx]; split <;> omega

theorem mono_addTerm {acc : List (List Nat × E)} {mo : List Nat} {c : E} {D : Nat}
    (ha : ∀ x ∈ acc, x.1.length ≤ D) (hm : mo.length ≤ D) :
    ∀ x ∈ Model.addTermRust acc mo c, x.1.length ≤ D := by
  intro x hx
  unfold Model.addTermRust at hx
  dsimp only at hx
  have hins : ∀ i, x ∈ acc.insertIdx i (mo, c) → x.1.length ≤ D := fun i h => by
    rcases Nat.lt_or_ge acc.length i with hi | hi
    · rw [List.insertIdx_of_length_lt hi] at h; exact ha x h
    rcases (List.mem_insertIdx hi).1 h with h | h
    · rw [h]; exact hm
    · exact ha x h
  split at hx
  · rename_i m c' heq
    split at hx
    · rcases List.mem_or_eq_of_mem_set hx with h | h
      · exact ha x h
      · rw [h]; exact ha (m, c') (List.mem_of_getElem? heq)
    · exact hins _ hx
  · exact hins _ hx

theorem length_foldl_step (w : E) :
    ∀ (l init : List (List Nat × E)), (l.foldl (AddScaledF.step w) init).length ≤ init.length + l.length
  | [], init => by simp
  | y :: l, init => by
    rw [List.foldl_cons, List.length_cons]
    have := length_foldl_step w l (AddScaledF.step w init y)
    have := length_addTerm init y.1 (w * y.2)
    unfold AddScaledF.step at *
    omega

theorem mono_foldl_step (w : E) {D : Nat} :
    ∀ (l init : List (List Nat × E)), (∀ x ∈ init, x.1.length ≤ D) → (∀ y ∈ l, y.1.length ≤ D) →
      ∀ x ∈ l.foldl (AddScaledF.step w) init, x.1.length ≤ D
  | [], _, hi, _ => by simpa using hi
  | y :: l, init, hi, hl => by
    rw [List.foldl_cons]
    exact mono_foldl_step w l _ (mono_addTerm hi (hl y List.mem_cons_self))
      fun z hz => hl z (List.mem_cons_of_mem _ hz)

end Rv64mc.Proof.Layout.AddScaledBudgetB
