module

public import ProverAsm.Model.Table.Form
public import Common.FieldLaws
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

/-!
# `Form::new` keeps the summand

`Summand.new_eval`: the grouped summand is the form at every point, whichever column each round of
the cover picks, given every product's columns below the form's width (where the Rust's degree
table would panic otherwise). `Summand.eval_line`: on a line `a + x·b` the summand is the quadratic
`P(a) + x·(P(a + b) + P(a) + Q(b)) + x²·Q(b)`.
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters

/-! ## Sums of filtered and mapped lists -/

theorem sum_filter_map_of_zero {α : Type} (l : List α) (p : α → Bool) (g : α → E)
    (h : ∀ x, p x = false → g x = 0) : ((l.filter p).map g).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hp : p x
    · simp [hp, ih]
    · simp [hp, ih, h x (by simpa using hp)]

theorem sum_filter_add_filter_not {α : Type} (l : List α) (p : α → Bool) (g : α → E) :
    ((l.filter p).map g).sum + ((l.filter fun x ↦ !p x).map g).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hp : p x
    · simp [hp, ← ih]; ring
    · simp [hp, ← ih]; ring

/-! ## Linear forms -/

theorem Lin.eval_line (l : Lin) (a b : Nat → E) (x : E) :
    l.eval (fun i ↦ a i + x * b i) = l.eval a + x * l.eval b := by
  induction l with
  | nil => simp [Lin.eval]
  | cons t l ih =>
    simp only [Lin.eval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

/-- The bilinear cross term of the quadratic part. -/
def Summand.cross (s : Summand) (a b : Nat → E) : E :=
  (s.groups.map fun (l, r) ↦ a l * r.eval b + b l * r.eval a).sum

theorem Summand.quad_line (s : Summand) (a b : Nat → E) (x : E) :
    s.quad (fun i ↦ a i + x * b i) = s.quad a + x * s.cross a b + x * x * s.quad b := by
  unfold Summand.quad Summand.cross
  induction s.groups with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, Lin.eval_line] at ih ⊢
    rw [ih]; ring

theorem Summand.eval_line (s : Summand) (a b : Nat → E) (x : E) :
    s.eval (fun i ↦ a i + x * b i) =
      s.eval a + x * (s.eval (fun i ↦ a i + b i) + s.eval a + s.quad b) + x * x * s.quad b := by
  have h1 := s.quad_line a b 1
  simp only [one_mul] at h1
  unfold Summand.eval
  rw [Lin.eval_line, s.quad_line, h1, show (fun i ↦ a i + b i) = (fun i ↦ a i + 1 * b i) by simp,
    Lin.eval_line]
  grind

/-! ## The merged edges -/

/-- The products' sum at `v`. -/
def edgeSum (es : List (Nat × Nat × E)) (v : Nat → E) : E :=
  (es.map fun (a, b, q) ↦ v a * v b * q).sum

theorem edgeSum_addEdge (es : List (Nat × Nat × E)) (a b : Nat) (q : E) (v : Nat → E) :
    edgeSum (addEdge es (a, b, q)) v = edgeSum es v + v a * v b * q := by
  induction es with
  | nil => simp [addEdge, edgeSum]
  | cons e es ih =>
    unfold addEdge
    split
    · next h => obtain ⟨h1, h2⟩ := h; simp [edgeSum, ← h1, ← h2]; ring
    · simp only [edgeSum, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

theorem mem_addEdge {es : List (Nat × Nat × E)} {x e : Nat × Nat × E} (h : e ∈ addEdge es x) :
    e ∈ es ∨ (e.1 = x.1 ∧ e.2.1 = x.2.1) := by
  induction es with
  | nil => simp [addEdge] at h; simp [h]
  | cons f es ih =>
    obtain ⟨a, b, q⟩ := x
    unfold addEdge at h
    split at h
    · next hf =>
      rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨hf.1, hf.2⟩
      · exact .inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl List.mem_cons_self
      · rcases ih h with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr h

theorem edgeSum_edgesOf (prods : List (Nat × Nat × E)) (v : Nat → E) :
    edgeSum (edgesOf prods) v = (prods.map fun (a, b, q) ↦ v a * v b * q).sum := by
  unfold edgesOf edgeSum
  rw [sum_filter_map_of_zero _ _ _ (fun x hx ↦ by simp at hx; simp [hx])]
  have key : ∀ (acc : List (Nat × Nat × E)),
      ((prods.foldl (fun es (a, b, q) ↦ addEdge es (min a b, max a b, q)) acc).map
        fun (a, b, q) ↦ v a * v b * q).sum =
      (acc.map fun (a, b, q) ↦ v a * v b * q).sum + (prods.map fun (a, b, q) ↦ v a * v b * q).sum := by
    induction prods with
    | nil => simp
    | cons p ps ih =>
      intro acc
      obtain ⟨a, b, q⟩ := p
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, show ((addEdge acc (min a b, max a b, q)).map fun (a, b, q) ↦ v a * v b * q).sum =
        edgeSum (addEdge acc (min a b, max a b, q)) v from rfl, edgeSum_addEdge]
      have : v (min a b) * v (max a b) = v a * v b := by
        rcases le_total a b with h | h
        · simp [min_eq_left h, max_eq_right h]
        · simp [min_eq_right h, max_eq_left h, mul_comm]
      rw [this]; simp only [edgeSum]; ring
  simpa using key []

theorem edgesOf_lt {prods : List (Nat × Nat × E)} {n : Nat}
    (hb : ∀ p ∈ prods, p.1 < n ∧ p.2.1 < n) : ∀ e ∈ edgesOf prods, e.1 < n ∧ e.2.1 < n := by
  unfold edgesOf
  intro e he
  have he := (List.mem_filter.1 he).1
  have key : ∀ (acc : List (Nat × Nat × E)), (∀ e ∈ acc, e.1 < n ∧ e.2.1 < n) →
      ∀ ps : List (Nat × Nat × E), (∀ p ∈ ps, p.1 < n ∧ p.2.1 < n) →
      ∀ e ∈ ps.foldl (fun es (a, b, q) ↦ addEdge es (min a b, max a b, q)) acc,
        e.1 < n ∧ e.2.1 < n := by
    intro acc hacc ps
    induction ps generalizing acc with
    | nil => simpa using hacc
    | cons p ps ih =>
      intro hps
      obtain ⟨a, b, q⟩ := p
      have hp := hps (a, b, q) List.mem_cons_self
      refine ih _ ?_ (fun p hp ↦ hps p (List.mem_cons_of_mem _ hp))
      intro e he
      rcases mem_addEdge he with h | ⟨h1, h2⟩
      · exact hacc e h
      · simp only at hp h1 h2; rw [h1, h2]; omega
  exact key [] (by simp) prods hb e he

/-! ## The cover -/

theorem degrees_eq (edges : List (Nat × Nat × E)) (c : Nat) :
    degrees edges c = edges.countP (meets c) := by
  unfold degrees
  have key : ∀ (d : Nat → Nat) (es : List (Nat × Nat × E)),
      (es.foldl (fun d (a, b, _) ↦ fun c ↦
        d c + (if c = a then 1 else 0) + (if c = b ∧ a ≠ b then 1 else 0)) d) c =
      d c + es.countP (meets c) := by
    intro d es
    induction es generalizing d with
    | nil => simp
    | cons e es ih =>
      obtain ⟨a, b, q⟩ := e
      rw [List.foldl_cons, ih, List.countP_cons]
      by_cases ha : c = a <;> by_cases hb : c = b <;> simp [meets, ha, hb] <;> grind
  simpa using key (fun _ ↦ 0) edges

theorem le_argmaxLast (d : Nat → Nat) (n : Nat) : ∀ c < n, d c ≤ d (argmaxLast d n) := by
  unfold argmaxLast
  have key : ∀ k best, (∀ c < k, d c ≤ d best) → ∀ c < k + (n - k),
      d c ≤ d ((List.range' k (n - k)).foldl (fun best c ↦ if d best ≤ d c then c else best) best) := by
    intro k best hk
    induction h : n - k generalizing k best with
    | zero => simpa using hk
    | succ j ih =>
      rw [List.range'_succ, List.foldl_cons]
      intro c hc
      have := ih (k + 1) (if d best ≤ d k then k else best) (by
        intro c hc
        split
        · rename_i hle
          rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
          · exact (hk c hc).trans hle
          · exact le_rfl
        · rename_i hle
          rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
          · exact hk c hc
          · omega) (by omega) c (by omega)
      exact this
  intro c hc
  have := key 0 0 (by simp) c (by omega)
  simpa [List.range_eq_range'] using this

theorem length_filter_not_lt {edges : List (Nat × Nat × E)} {left : Nat}
    (h : 0 < edges.countP (meets left)) :
    (edges.filter fun e ↦ !meets left e).length < edges.length := by
  have h3 : edges.countP (fun e ↦ !meets left e) + edges.countP (meets left) = edges.length := by
    rw [List.length_eq_countP_add_countP (meets left) (l := edges), add_comm]
    congr 1
  rw [← List.countP_eq_length_filter]
  omega

/-- A group's product: its left column times its right factor is its edges' sum. -/
theorem left_mul_partner (edges : List (Nat × Nat × E)) (left : Nat) (v : Nat → E) :
    v left * Lin.eval ((edges.filter (meets left)).map fun e ↦ (partner left e, e.2.2)) v =
      edgeSum (edges.filter (meets left)) v := by
  unfold Lin.eval edgeSum
  rw [List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro e he
  have hm := (List.mem_filter.1 he).2
  obtain ⟨a, b, q⟩ := e
  simp only [meets, Bool.or_eq_true, decide_eq_true_eq] at hm
  simp only [Function.comp, partner]
  by_cases h : a = left
  · simp only [h, ↓reduceIte]; ring
  · simp only [h, ↓reduceIte]; rw [← hm.resolve_left h]; ring

theorem groupLoop_eval (nCols : Nat) (v : Nat → E) :
    ∀ (fuel : Nat) (edges : List (Nat × Nat × E)), edges.length ≤ fuel →
      (∀ e ∈ edges, e.1 < nCols ∧ e.2.1 < nCols) →
      ((groupLoop nCols fuel edges).map fun (l, r) ↦ v l * Lin.eval r v).sum = edgeSum edges v := by
  intro fuel
  induction fuel with
  | zero => intro edges h _; simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 h), groupLoop, edgeSum]
  | succ fuel ih =>
    intro edges hlen hb
    unfold groupLoop
    split
    · rename_i h; simp [List.isEmpty_iff.1 h, edgeSum]
    · rename_i hne
      obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil edges (by simpa using hne)
      set left := argmaxLast (degrees edges) nCols
      have hmeet : 0 < edges.countP (meets left) := by
        rw [← degrees_eq]
        have h1 : 0 < degrees edges e0.1 := by
          rw [degrees_eq]; exact List.countP_pos_iff.2 ⟨e0, he0, by simp [meets]⟩
        exact lt_of_lt_of_le h1 (le_argmaxLast _ _ _ (hb e0 he0).1)
      have hshort : (edges.filter fun e ↦ !meets left e).length ≤ fuel := by
        have := length_filter_not_lt hmeet; omega
      simp only [List.map_cons, List.sum_cons]
      rw [ih _ hshort (fun e he ↦ hb e (List.mem_filter.1 he).1), left_mul_partner]
      exact sum_filter_add_filter_not edges (meets left) _

/-! ## The summand -/

theorem Summand.new_eval (f : BusForm)
    (hb : ∀ p ∈ f.prods, p.1 < f.coeffs.length ∧ p.2.1 < f.coeffs.length) (v : Nat → E) :
    (Summand.new f).eval v = f.eval v := by
  simp only [Summand.new, Summand.eval, Summand.quad, BusForm.eval]
  rw [groupLoop_eval _ _ _ _ le_rfl (edgesOf_lt hb), edgeSum_edgesOf, add_assoc]
  congr 2
  unfold Lin.eval
  rw [List.map_map, sum_filter_map_of_zero _ _ _ (fun x hx ↦ by simp at hx; simp [hx])]
  rfl

theorem mem_dedupSorted {c : Nat} : ∀ {l : List Nat}, c ∈ dedupSorted l ↔ c ∈ l
  | [] => by simp [dedupSorted]
  | [a] => by simp [dedupSorted]
  | a :: b :: rest => by
    have ih := mem_dedupSorted (c := c) (l := b :: rest)
    rw [dedupSorted]
    split
    · rename_i h; rw [ih, h]; simp
    · rw [List.mem_cons, ih]; simp

theorem Summand.mem_used (f : BusForm) {c : Nat} :
    c ∈ (Summand.new f).used ↔
      c ∈ (Summand.new f).lin.map (·.1) ++
        (Summand.new f).groups.flatMap fun (l, r) ↦ l :: r.map (·.1) := by
  simp only [Summand.new, mem_dedupSorted, List.mem_mergeSort]

end ProverAsm.Model.Table

end
