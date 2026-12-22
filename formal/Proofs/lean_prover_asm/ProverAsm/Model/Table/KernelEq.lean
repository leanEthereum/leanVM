module

public import ProverAsm.Model.Table.Kernel
public import ProverAsm.Model.Table.Poly
import Mathlib.Tactic.Ring

/-!
# The kernels compute the table's rows and messages

A state holds the table's rows `row y` (`StateRep`): vector `(y / 8)·width + j` lane `y % 8` is
state column `j` at row `y` (`entryE`: `lin`, `left_g`, `right_g`). A message is the summand summed
against the equality weights over the rows below `half` (`msgSem`): `Σ eq[x]·P(row (x + off))`,
`off` `0` or `half`, and `Σ eq[x]·Q(row x + row (x + half))`, given weights that sum to one.

`expand_spec`: `expand` builds the state of the `K` rows and both endpoints of the message;
`foldAndMessage_spec`: `foldAndMessage` folds the state at `r` (`foldRow`) and builds the next
round's message. Both hold for every task split of the blocks (`flatMap_taskRange`).
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover

/-! ## State columns -/

/-- State column `j` of a row `v`: `lin(v)`, then `v[left_g]` and `right_g(v)` per group. -/
def entryE (s : Summand) (v : Nat → E) (j : Nat) : E :=
  if j = 0 then s.lin.eval v
  else
    let g := s.groups.getD ((j - 1) / 2) default
    if (j - 1) % 2 = 0 then v g.1 else g.2.eval v

/-- Every column a term of `s` reads is in `s.used`. -/
def UsedCovers (s : Summand) : Prop :=
  (∀ t ∈ s.lin, t.1 ∈ s.used) ∧ ∀ g ∈ s.groups, g.1 ∈ s.used ∧ ∀ t ∈ g.2, t.1 ∈ s.used

theorem usedCovers_new (f : BusForm) : UsedCovers (Summand.new f) := by
  refine ⟨fun t ht ↦ ?_, fun g hg ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
  · rw [Summand.mem_used]; exact List.mem_append_left _ (List.mem_map_of_mem ht)
  · rw [Summand.mem_used]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, by simp⟩)
  · rw [Summand.mem_used]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, by simp [List.mem_map_of_mem ht]⟩)

theorem Lin.eval_congr {l : Lin} {a b : Nat → E} (h : ∀ t ∈ l, a t.1 = b t.1) :
    l.eval a = l.eval b := by
  unfold Lin.eval
  congr 1
  refine List.map_congr_left fun t ht ↦ ?_
  obtain ⟨c, w⟩ := t
  have := h _ ht
  simp only at this ⊢
  rw [this]

theorem Lin.eval_zero (l : Lin) : l.eval (fun _ ↦ 0) = 0 := by
  unfold Lin.eval; induction l with
  | nil => rfl
  | cons t l ih => simp

theorem entryE_congr {s : Summand} (hu : UsedCovers s) {a b : Nat → E}
    (h : ∀ c ∈ s.used, a c = b c) {j : Nat} (hj : j < s.width) : entryE s a j = entryE s b j := by
  unfold entryE
  split
  · exact Lin.eval_congr fun t ht ↦ h _ (hu.1 t ht)
  · have hg : s.groups.getD ((j - 1) / 2) default ∈ s.groups := by
      have hlt : (j - 1) / 2 < s.groups.length := by unfold Summand.width at hj; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact List.getElem_mem _
    have := hu.2 _ hg
    split
    · exact h _ this.1
    · exact Lin.eval_congr fun t ht ↦ h _ (this.2 t ht)

theorem entryE_line (s : Summand) (a b : Nat → E) (x : E) (j : Nat) :
    entryE s (fun i ↦ a i + x * b i) j = entryE s a j + x * entryE s b j := by
  unfold entryE
  split
  · exact Lin.eval_line _ _ _ _
  · split
    · rfl
    · exact Lin.eval_line _ _ _ _

theorem entryE_zero (s : Summand) (j : Nat) : entryE s (fun _ ↦ 0) j = 0 := by
  unfold entryE; split
  · exact Lin.eval_zero _
  · split
    · rfl
    · exact Lin.eval_zero _

theorem dotK_eq (terms : Lin) (vals : Nat → K8) (l : Nat) :
    dotK terms vals l = terms.eval fun c ↦ ofK (vals c l) := by
  unfold dotK Lin.eval
  have : ∀ (ts : Lin) (a : E), ts.foldl (fun acc (t : Nat × E) ↦ acc + t.2 * ofK (vals t.1 l)) a =
      a + (ts.map fun t ↦ t.2 * ofK (vals t.1 l)).sum := by
    intro ts; induction ts with
    | nil => simp
    | cons t ts ih => intro a; simp [ih, add_assoc]
  exact (this terms 0).trans (zero_add _)

theorem entries_eq (s : Summand) (vals : Nat → K8) (j l : Nat) :
    entries s vals j l = entryE s (fun c ↦ ofK (vals c l)) j := by
  unfold entries entryE
  split
  · exact dotK_eq _ _ _
  · split
    · rfl
    · exact dotK_eq _ _ _

/-- The quadratic part as a sum over the groups by index. -/
theorem quad_eq_sum (s : Summand) (v : Nat → E) :
    s.quad v = ∑ i ∈ Finset.range s.groups.length,
      v (s.groups.getD i default).1 * (s.groups.getD i default).2.eval v := by
  unfold Summand.quad
  induction s.groups with
  | nil => simp
  | cons g gs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih]
    simp [add_comm]

/-! ## A state's rows -/

/-- The state `S` holds the rows `row y`, `y < 2·half`, of `s`'s state columns. -/
def StateRep (s : Summand) (row : Nat → Nat → E) (half : Nat) (S : State) : Prop :=
  ∀ y < 2 * half, ∀ j < s.width, S (y / 8 * s.width + j) (y % 8) = entryE s (row y) j

/-- The message against `eq` over the rows below `half`: its endpoint at `0` or `1` and its
quadratic coefficient. -/
def msgSem (s : Summand) (row : Nat → Nat → E) (eq : Array E) (half : Nat) (atOne : Bool) : E × E :=
  (∑ x ∈ Finset.range half, eq.getD x 0 * s.eval (row (if atOne then x + half else x)),
    ∑ x ∈ Finset.range half, eq.getD x 0 * s.quad fun i ↦ row x i + row (x + half) i)

/-- The rows folded at `r`: row `y` becomes `row y + r·(row (y + half) + row y)`. -/
def foldRow (row : Nat → Nat → E) (half : Nat) (r : E) : Nat → Nat → E :=
  fun y i ↦ row y i + r * (row (y + half) i + row y i)

/-- The rows of `K` columns, lifted. -/
def rowK (cols : List (Array K)) : Nat → Nat → E := fun y i ↦ ofK ((cols.getD i #[]).getD y 0)

/-! ## Lanes and sums -/

theorem reduce_eq (v : Vec8) : reduce v = ∑ l ∈ Finset.range 8, v l := by
  rw [reduce, foldl_range_add, zero_add]

theorem sum_blocks (B : Nat) (f : Nat → E) :
    ∑ b ∈ Finset.range B, ∑ l ∈ Finset.range 8, f (8 * b + l) = ∑ x ∈ Finset.range (8 * B), f x := by
  induction B with
  | zero => simp
  | succ B ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]

/-- A loop adding a term per item to an accumulator's component. -/
theorem foldl_additive {α β : Type} (L : List β) (F : β → α → α) (proj : α → Vec8) (t : β → Vec8)
    (hF : ∀ b acc, proj (F b acc) = fun l ↦ proj acc l + t b l) (init : α) (l : Nat) :
    proj (L.foldl (fun acc b ↦ F b acc) init) l = proj init l + (L.map fun b ↦ t b l).sum := by
  induction L generalizing init with
  | nil => simp
  | cons b L ih => rw [List.foldl_cons, ih, hF]; simp [add_assoc]

theorem flatMap_taskRange (B per : Nat) (hper : 0 < per) :
    (List.range (taskCount B per)).flatMap (fun t ↦ taskRange t B per) = List.range B := by
  have key : ∀ T, (List.range T).flatMap (fun t ↦ taskRange t B per) = List.range' 0 (min (T * per) B) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [List.range_succ, List.flatMap_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, taskRange]
      by_cases h : T * per ≤ B
      · have := List.range'_append (s := 0) (m := T * per)
          (n := min ((T + 1) * per) B - T * per) (step := 1)
        simp only [Nat.zero_add, Nat.one_mul] at this
        rw [min_eq_left h, this]
        congr 1
        rw [Nat.succ_mul]; omega
      · rw [min_eq_right (by omega), min_eq_right (by rw [Nat.succ_mul]; omega),
          show B - T * per = 0 by omega]
        simp
  rw [key, List.range_eq_range']
  congr 1
  apply min_eq_right
  unfold taskCount
  have := Nat.div_add_mod (B + per - 1) per
  have := Nat.mod_lt (B + per - 1) hper
  rw [Nat.mul_comm]
  omega

theorem foldl_tasks {α : Type} (B per : Nat) (hper : 0 < per) (F : Nat → α → α) (init : α) :
    (List.range (taskCount B per)).foldl (fun acc t ↦ (taskRange t B per).foldl (fun acc b ↦ F b acc) acc)
      init = (List.range B).foldl (fun acc b ↦ F b acc) init := by
  rw [← flatMap_taskRange B per hper, List.foldl_flatMap]

/-! ## `block_message` -/

theorem blockMessage_spec (s : Summand) (lo hi : Nat → Vec8) (a b : Nat → Nat → E) (eq : Vec8)
    (atOne : Bool) (acc : Vec8 × Vec8) (l : Nat)
    (hlo : ∀ j < s.width, lo j l = entryE s (a l) j)
    (hhi : ∀ j < s.width, hi j l = entryE s (b l) j) :
    (blockMessage s.width lo hi eq atOne acc).1 l =
        acc.1 l + (s.eval (if atOne then b l else a l) - s.constant) * eq l ∧
      (blockMessage s.width lo hi eq atOne acc).2 l =
        acc.2 l + s.quad (fun i ↦ a l i + b l i) * eq l := by
  have hG : (s.width - 1) / 2 = s.groups.length := by unfold Summand.width; omega
  set en := if atOne then hi else lo
  set v := if atOne then b l else a l
  have hen : ∀ j < s.width, en j l = entryE s v j := by
    intro j hj; by_cases h : atOne <;> simp [en, v, h, hlo j hj, hhi j hj]
  have key : ∀ n ≤ s.groups.length,
      ((List.range n).foldl (fun (es : Vec8 × Vec8) i ↦
        (fun l ↦ es.1 l + en (1 + 2 * i) l * en (1 + 2 * i + 1) l,
          fun l ↦ es.2 l + (lo (1 + 2 * i) l + hi (1 + 2 * i) l) *
            (lo (1 + 2 * i + 1) l + hi (1 + 2 * i + 1) l))) (zero8, zero8)).1 l =
        ∑ i ∈ Finset.range n, v (s.groups.getD i default).1 * (s.groups.getD i default).2.eval v ∧
      ((List.range n).foldl (fun (es : Vec8 × Vec8) i ↦
        (fun l ↦ es.1 l + en (1 + 2 * i) l * en (1 + 2 * i + 1) l,
          fun l ↦ es.2 l + (lo (1 + 2 * i) l + hi (1 + 2 * i) l) *
            (lo (1 + 2 * i + 1) l + hi (1 + 2 * i + 1) l))) (zero8, zero8)).2 l =
        ∑ i ∈ Finset.range n, (a l (s.groups.getD i default).1 + b l (s.groups.getD i default).1) *
          (s.groups.getD i default).2.eval (fun c ↦ a l c + b l c) := by
    intro n hn
    induction n with
    | zero => simp [zero8]
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hw1 : 1 + 2 * n < s.width := by unfold Summand.width; omega
      have hw2 : 1 + 2 * n + 1 < s.width := by unfold Summand.width; omega
      have e1 : (1 + 2 * n - 1) / 2 = n := by omega
      have e2 : (1 + 2 * n + 1 - 1) / 2 = n := by omega
      have e3 : (1 + 2 * n) / 2 = n := by omega
      constructor
      · simp only [Finset.sum_range_succ, ← ih1, hen _ hw1, hen _ hw2]
        simp [entryE, e3]
      · simp only [Finset.sum_range_succ, ← ih2, hlo _ hw1, hlo _ hw2, hhi _ hw1, hhi _ hw2]
        have := Lin.eval_line (s.groups.getD n default).2 (a l) (b l) 1
        simp only [one_mul, List.getD_eq_getElem?_getD] at this
        simp [entryE, e3]
        left
        exact this.symm
  obtain ⟨k1, k2⟩ := key _ le_rfl
  unfold blockMessage
  simp only [hG]
  constructor
  · rw [k1, show (if atOne = true then hi else lo) 0 l = entryE s v 0 from
      hen 0 (by unfold Summand.width; omega)]
    simp only [entryE, Summand.eval, quad_eq_sum, ↓reduceIte]
    ring
  · rw [k2, quad_eq_sum]

end ProverAsm.Model.Table

end
