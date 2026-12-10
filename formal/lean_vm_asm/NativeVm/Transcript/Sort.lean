module

public import Init.Data.UInt.Lemmas
import Mathlib.Tactic.Tauto

/-!
# An opening's distinct positions

`insD` adds a position to an ascending list unless it is there, as `transcript.rs`'s `ins_d` does
in its buffer; `sortD` folds it over the queries, so that an opening reads its rows at the distinct
positions, ascending (`pairwise_sortD`, `mem_sortD_iff`).
-/

@[expose] public section

namespace NativeVm.Transcript

/-- `insD`: add `x` to the ascending list `l`, unless it is there. -/
def insD : List UInt64 → UInt64 → List UInt64
  | [], x => [x]
  | a :: l, x => if x < a then x :: a :: l else if x = a then a :: l else a :: insD l x

/-- `sortD`: the distinct positions, ascending, by insertion. -/
def sortD (qs : List UInt64) : List UInt64 := qs.foldl insD []

theorem mem_insD (x y : UInt64) : ∀ l : List UInt64, y ∈ insD l x ↔ y = x ∨ y ∈ l
  | [] => by simp [insD]
  | a :: l => by
    unfold insD
    split
    · simp
    · split
      · subst_vars; simp
      · simp only [List.mem_cons, mem_insD x y l]
        tauto

theorem pairwise_insD (x : UInt64) :
    ∀ l : List UInt64, l.Pairwise (· < ·) → (insD l x).Pairwise (· < ·)
  | [], _ => by simp [insD]
  | a :: l, h => by
    unfold insD
    split
    · rename_i hx
      refine List.Pairwise.cons (fun y hy ↦ ?_) h
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact UInt64.lt_trans hx (List.rel_of_pairwise_cons h hy)
    · split
      · exact h
      · rename_i hx hx'
        refine List.Pairwise.cons (fun y hy ↦ ?_) (pairwise_insD x l h.of_cons)
        rcases (mem_insD x y l).1 hy with rfl | hy
        · rw [UInt64.lt_iff_toNat_lt] at hx ⊢
          have : y.toNat ≠ a.toNat := fun e ↦ hx' (UInt64.toNat_inj.mp e)
          omega
        · exact List.rel_of_pairwise_cons h hy

theorem length_insD (x : UInt64) : ∀ l : List UInt64, (insD l x).length ≤ l.length + 1
  | [] => by simp [insD]
  | a :: l => by
    unfold insD
    split
    · simp
    · split
      · simp
      · have := length_insD x l
        simp only [List.length_cons]
        omega

theorem foldl_insD (qs : List UInt64) : ∀ l : List UInt64, l.Pairwise (· < ·) →
    (qs.foldl insD l).Pairwise (· < ·) ∧ ∀ y, y ∈ qs.foldl insD l ↔ y ∈ qs ∨ y ∈ l := by
  induction qs with
  | nil => intro l h; simp [h]
  | cons q qs ih =>
    intro l h
    obtain ⟨h1, h2⟩ := ih (insD l q) (pairwise_insD q l h)
    refine ⟨h1, fun y ↦ ?_⟩
    simp only [List.foldl_cons, h2, mem_insD, List.mem_cons]
    tauto

theorem length_foldl_insD (qs : List UInt64) :
    ∀ l : List UInt64, (qs.foldl insD l).length ≤ l.length + qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    intro l
    have h1 := ih (insD l q)
    have h2 := length_insD q l
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- **The distinct positions are ascending.** -/
theorem pairwise_sortD (qs : List UInt64) : (sortD qs).Pairwise (· < ·) :=
  (foldl_insD qs [] List.Pairwise.nil).1

/-- **The distinct positions are the queries'.** -/
theorem mem_sortD_iff {qs : List UInt64} {y : UInt64} : y ∈ sortD qs ↔ y ∈ qs := by
  rw [sortD, (foldl_insD qs [] List.Pairwise.nil).2 y]
  simp

theorem length_sortD (qs : List UInt64) : (sortD qs).length ≤ qs.length := by
  simpa [sortD] using length_foldl_insD qs []

theorem sortD_take_succ (qs : List UInt64) {i : Nat} (h : i < qs.length) :
    sortD (qs.take (i + 1)) = insD (sortD (qs.take i)) qs[i] := by
  rw [sortD, sortD, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
    List.foldl_append]
  rfl

end NativeVm.Transcript
