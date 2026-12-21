module

public import ProverAsm.Model.Bus.Leaves.Build
public import Common.FieldLaws
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A leaf formula's value

A formula's value at a row is its constant part plus the sum of its terms' values (`termsSum`).
`add_term` adds the new term's value whatever it does (`termsSum_addTerm`: summed into the term
of the same source, a zero sum dropped by `swap_remove`, or appended), so `push_terms` adds the
coordinate's value at its weight (`pushTerms_val`), a block's formula is `β + Σ w_i·c_i(z)`
(`leafBlock_leaf`), and a `delta` is the sum of the two formulas (`delta_val`).
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters

variable (cols : Array (Array K)) (z : Nat) (index : K)

/-- A term's value at row `z`. -/
def termVal (t : Term) : E := t.2 * ofK (srcVal cols z index t.1)

/-- A piece's value at row `z`, before its weight. -/
def pieceVal : Piece → E
  | .const v => ofK v
  | .term s none => ofK (srcVal cols z index s)
  | .term s (some c) => ofK c * ofK (srcVal cols z index s)

/-- A coordinate's value at row `z` (`Coord::value`, in `E`): the sum of its pieces'. -/
def Coord.val (pub : Nat) (c : Coord) : E := ((c.pieces pub).map (pieceVal cols z index)).sum

/-- A formula's value: the constant part plus its terms'. -/
def formulaVal (st : Array Term × E) : E := st.2 + termsSum st.1 cols z index

theorem foldl_add_map {α : Type} (f : α → E) :
    ∀ (l : List α) (a : E), l.foldl (fun acc t ↦ acc + f t) a = a + (l.map f).sum
  | [], a => by simp
  | t :: l, a => by rw [List.foldl_cons, foldl_add_map f l, List.map_cons, List.sum_cons]; ring

theorem termsSum_eq (terms : Array Term) :
    termsSum terms cols z index = (terms.toList.map (termVal cols z index)).sum := by
  unfold termsSum
  rw [← Array.foldl_toList]
  exact (foldl_add_map (termVal cols z index) terms.toList 0).trans (zero_add _)

theorem sum_map_set {α : Type} (f : α → E) :
    ∀ (l : List α) (i : Nat) (x : α) (hi : i < l.length),
      ((l.set i x).map f).sum + f l[i] = (l.map f).sum + f x
  | [], _, _, hi => absurd hi (by simp)
  | a :: l, 0, x, _ => by simp; ring
  | a :: l, i + 1, x, hi => by
    have := sum_map_set f l i x (by simpa using hi)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    linear_combination this

theorem sum_map_dropLast {α : Type} (f : α → E) (l : List α) (h : l ≠ []) :
    (l.dropLast.map f).sum + f (l.getLast h) = (l.map f).sum := by
  conv => rhs; rw [← List.dropLast_append_getLast h]
  simp

/-- `swap_remove(i)` drops entry `i`'s value from a sum. -/
theorem sum_swapRemove {α : Type} [Inhabited α] (f : α → E) (a : Array α) (i : Nat)
    (hi : i < a.size) :
    ((swapRemove a i).toList.map f).sum + f a[i] = (a.toList.map f).sum := by
  unfold swapRemove
  have hne : a.toList ≠ [] := List.ne_nil_of_length_pos (by simp only [Array.length_toList]; omega)
  by_cases hlt : i + 1 < a.size
  · simp only [hlt, ↓reduceIte]
    rw [Array.toList_pop, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
    have hne' : a.toList.set i a.back! ≠ [] := by simpa using hne
    have h1 := sum_map_dropLast f _ hne'
    have hlast : (a.toList.set i a.back!).getLast hne' = a.back! := by
      rw [List.getLast_eq_getElem]
      simp only [List.length_set, List.getElem_set, Array.length_toList]
      have hne1 : ¬ i = a.size - 1 := by omega
      simp only [hne1, ↓reduceIte]
      simp only [Array.back!, Array.getElem_toList]
      exact (getElem!_pos a _ (by omega)).symm
    have h2 := sum_map_set f a.toList i a.back! (by simpa using hi)
    rw [hlast] at h1
    simp only [Array.getElem_toList] at h2
    linear_combination h1 + h2
  · simp only [hlt, ↓reduceIte]
    rw [Array.toList_pop]
    have hlast : a.toList.getLast hne = a[i] := by
      rw [List.getLast_eq_getElem]; simp only [Array.length_toList, Array.getElem_toList]
      congr 1; omega
    have := sum_map_dropLast f a.toList hne
    rw [hlast] at this
    exact this

/-- **`add_term` adds the term's value.** -/
theorem termsSum_addTerm (terms : Array Term) (t : Term) :
    termsSum (addTerm terms t) cols z index = termsSum terms cols z index + termVal cols z index t := by
  rw [termsSum_eq, termsSum_eq]
  unfold addTerm
  split
  · rename_i i hfind
    obtain ⟨hi, hsrc, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfind
    have hsrc : terms[i].1 = t.1 := of_decide_eq_true hsrc
    have hget : terms[i]! = terms[i] := by simp [hi]
    simp only [hget, Array.set!_eq_setIfInBounds]
    have hset := sum_map_set (termVal cols z index) terms.toList i (t.1, terms[i].2 + t.2)
      (by simpa using hi)
    have hval : termVal cols z index (t.1, terms[i].2 + t.2) =
        termVal cols z index terms[i] + termVal cols z index t := by
      unfold termVal; rw [hsrc]; ring
    simp only [Array.getElem_toList] at hset
    have hsz : i < (terms.setIfInBounds i (t.1, terms[i].2 + t.2)).size := by simpa using hi
    split
    · rename_i h0
      have hrm := sum_swapRemove (termVal cols z index) (terms.setIfInBounds i (t.1, terms[i].2 + t.2)) i hsz
      have hz : termVal cols z index (terms.setIfInBounds i (t.1, terms[i].2 + t.2))[i] = 0 := by
        simp only [Array.getElem_setIfInBounds_self]
        unfold termVal; rw [h0, zero_mul]
      rw [hz, add_zero] at hrm
      rw [hrm, Array.toList_setIfInBounds]
      linear_combination hset + hval
    · rw [Array.toList_setIfInBounds]
      linear_combination hset + hval
  · simp [termVal]

theorem pushPiece_val (w : E) (st : Array Term × E) (p : Piece) :
    formulaVal cols z index (pushPiece w st p) =
      formulaVal cols z index st + w * pieceVal cols z index p := by
  cases p with
  | const v => simp only [pushPiece, formulaVal, pieceVal]; ring
  | term s c =>
    cases c <;> simp only [pushPiece, formulaVal, pieceVal, termsSum_addTerm, termVal] <;> ring

/-- **`push_terms` adds the coordinate's value at its weight.** -/
theorem pushTerms_val (pub : Nat) (w : E) (c : Coord) (st : Array Term × E) :
    formulaVal cols z index (pushTerms pub w c st) =
      formulaVal cols z index st + w * c.val cols z index pub := by
  unfold pushTerms Coord.val
  generalize c.pieces pub = l
  induction l generalizing st with
  | nil => simp
  | cons p l ih => rw [List.foldl_cons, ih, pushPiece_val, List.map_cons, List.sum_cons]; ring

/-- **A block's formula**: `β + Σ w_i·c_i(z)`. -/
theorem leafBlock_leaf (pub side offset : Nat) (w : Array E) (beta : E) (blk : Block) :
    (leafBlock pub side offset w beta blk).leaf z cols index =
      beta + (blk.coords.zipIdx.map fun ci ↦ w.getD ci.2 0 * ci.1.val cols z index pub).sum := by
  show formulaVal cols z index _ = _
  have : ∀ (l : List (Coord × Nat)) (st : Array Term × E),
      formulaVal cols z index (l.foldl (fun st ci ↦ pushTerms pub (w.getD ci.2 0) ci.1 st) st) =
        formulaVal cols z index st +
          (l.map fun ci ↦ w.getD ci.2 0 * ci.1.val cols z index pub).sum := by
    intro l
    induction l with
    | nil => simp
    | cons ci l ih => intro st; rw [List.foldl_cons, ih, pushTerms_val]; simp; ring
  rw [this]
  simp [formulaVal, termsSum]

/-- A formula's value at row `z` (`leaf`). -/
theorem LeafBlock.leaf_eq (lb : LeafBlock) :
    lb.leaf z cols index = formulaVal cols z index (lb.terms, lb.constPart) := rfl

/-- **A delta is the sum of the two formulas.** -/
theorem LeafBlock.delta_leaf (a b : LeafBlock) :
    (a.delta b).leaf z cols index = a.leaf z cols index + b.leaf z cols index := by
  simp only [LeafBlock.leaf, LeafBlock.delta]
  rw [← Array.foldl_toList]
  have : ∀ (l : List Term) (ts : Array Term),
      termsSum (l.foldl addTerm ts) cols z index =
        termsSum ts cols z index + (l.map (termVal cols z index)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih => intro ts; rw [List.foldl_cons, ih, termsSum_addTerm]; simp; ring
  rw [this, ← termsSum_eq]
  ring

end ProverAsm.Model.Bus.Leaves

end
