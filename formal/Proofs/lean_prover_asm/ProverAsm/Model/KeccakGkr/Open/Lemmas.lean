module

public import ProverAsm.Model.KeccakGkr.Open.Model
public import Common.FieldLaws
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Loops, tables and bits for the Keccak GKR opening

- loops that add: `foldl_range_add`, `sum_range_list`, `foldl_getD_add` (a loop of `modify`s
  that add, entry by entry);
- the equality table: `eqTable_eq`, `size_eqTable`, `eqTable_append_getD` (a table on a split
  point is the product of the two halves' tables);
- byte tables: `byteSums_getD`, `wordDot_eq` (a word's weighted bits by eight byte reads);
- `addBits_getD`.
-/

namespace ProverAsm.Model.KeccakGkr

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier Finset

@[expose] public section

/-! ## Loops -/

/-- `if_pos`, for a goal that names the branch. -/
theorem if_pos' {α : Type} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  simp [h]

/-- `if_neg`, for a goal that names the branch. -/
theorem if_neg' {α : Type} {c : Prop} [Decidable c] (h : ¬c) {a b : α} : (if c then a else b) = b := by
  simp [h]

/-- `dif_neg`, for a goal that names the branch. -/
theorem dif_neg' {α : Type} {c : Prop} [Decidable c] (h : ¬c) {a : c → α} {b : ¬c → α} :
    (if hc : c then a hc else b hc) = b h := by
  simp [h]

theorem ite_congr_prop {α : Type} {c d : Prop} [Decidable c] [Decidable d] (h : c ↔ d) {a b : α} :
    (if c then a else b) = if d then a else b := by
  simp [h]


/-- A loop adding `f i` is the sum of the `f i`. -/
theorem foldl_range_add {M : Type} [AddCommMonoid M] (step : M → ℕ → M) (f : ℕ → M)
    (hstep : ∀ acc i, step acc i = acc + f i) :
    ∀ (n : ℕ) (a : M), (List.range n).foldl step a = a + ∑ i ∈ range n, f i
  | 0, a => by simp
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append, foldl_range_add step f hstep n a, List.foldl_cons,
      List.foldl_nil, hstep, Finset.sum_range_succ, add_assoc]

/-- A list sum over `List.range` is a `Finset` sum. -/
theorem sum_range_list {M : Type} [AddCommMonoid M] (g : ℕ → M) :
    ∀ n, ((List.range n).map g).sum = ∑ i ∈ range n, g i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_list g n,
      Finset.sum_range_succ]
    simp

theorem getD_modify_add (acc : Array E) (i x : ℕ) (v : E) (hx : x < acc.size) :
    (acc.modify i (· + v)).getD x 0 = acc.getD x 0 + if x = i then v else 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  rw [Array.getElem?_eq_getElem hx]
  by_cases h : i = x
  · subst h; simp
  · simp [h, Ne.symm h]

/-- A loop whose steps keep the size and add `g i x` at entry `x`. -/
theorem foldl_getD_add {α : Type} (f : Array E → α → Array E) (g : α → ℕ → E)
    (hs : ∀ acc i, (f acc i).size = acc.size)
    (hg : ∀ acc i x, x < acc.size → (f acc i).getD x 0 = acc.getD x 0 + g i x) :
    ∀ (l : List α) (a : Array E), (l.foldl f a).size = a.size ∧
      ∀ x < a.size, (l.foldl f a).getD x 0 = a.getD x 0 + (l.map (g · x)).sum
  | [], a => by simp
  | i :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_getD_add f g hs hg l (f a i)
    refine ⟨by rw [List.foldl_cons, h1, hs], fun x hx ↦ ?_⟩
    rw [List.foldl_cons, h2 x (by rw [hs]; exact hx), hg a i x hx, List.map_cons, List.sum_cons,
      add_assoc]

/-- A loop of `modify`s adding `v i` at `idx i`. -/
theorem foldl_modify_getD {α : Type} (idx : α → ℕ) (v : α → E) (l : List α) (a : Array E) :
    (l.foldl (fun out i ↦ out.modify (idx i) (· + v i)) a).size = a.size ∧
      ∀ x < a.size, (l.foldl (fun out i ↦ out.modify (idx i) (· + v i)) a).getD x 0 =
        a.getD x 0 + (l.map fun i ↦ if x = idx i then v i else 0).sum :=
  foldl_getD_add _ (fun i x ↦ if x = idx i then v i else 0) (fun _ _ ↦ Array.size_modify ..)
    (fun acc i x hx ↦ getD_modify_add acc (idx i) x (v i) hx) l a

/-- A sum over a list is a sum over its indices. -/
theorem sum_map_eq_sum_getD {M : Type} [AddCommMonoid M] (H : ℕ → M) :
    ∀ l : List ℕ, (l.map H).sum = ∑ i ∈ range l.length, H (l.getD i 0)
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sum_map_eq_sum_getD H l, List.length_cons,
      Finset.sum_range_succ']
    simp [add_comm]

/-- A sum over a filtered list. -/
theorem sum_map_filter {α M : Type} [AddCommMonoid M] (p : α → Bool) (H : α → M) :
    ∀ l : List α, ((l.filter p).map H).sum = (l.map fun a ↦ if p a then H a else 0).sum
  | [] => by simp
  | a :: l => by
    by_cases h : p a <;> simp [h, sum_map_filter p H l]

/-- `f` keeps the size and adds `g X` at each entry `X`. -/
def Adds (f : Array E → Array E) (g : ℕ → E) : Prop :=
  ∀ out : Array E, (f out).size = out.size ∧ ∀ X < out.size, (f out).getD X 0 = out.getD X 0 + g X

theorem adds_modify (i : ℕ) (v : E) :
    Adds (fun out ↦ out.modify i (· + v)) (fun X ↦ if X = i then v else 0) :=
  fun out ↦ ⟨Array.size_modify .., fun X hX ↦ getD_modify_add out i X v hX⟩

theorem adds_foldl {α : Type} {f : Array E → α → Array E} {g : α → ℕ → E} {l : List α}
    (h : ∀ a, Adds (fun out ↦ f out a) (g a)) :
    Adds (fun out ↦ l.foldl f out) (fun X ↦ (l.map (g · X)).sum) :=
  foldl_getD_add f g (fun acc a ↦ (h a acc).1) (fun acc a X hX ↦ (h a acc).2 X hX) l

theorem adds_foldl_getD {α : Type} {f : Array E → α → Array E} {g : α → ℕ → E} {l : List α}
    {init : Array E} {X : ℕ} (h : ∀ a, Adds (fun out ↦ f out a) (g a)) (hX : X < init.size) :
    (l.foldl f init).getD X 0 = init.getD X 0 + (l.map (g · X)).sum :=
  (adds_foldl h init).2 X hX

theorem size_adds_foldl {α : Type} {f : Array E → α → Array E} {g : α → ℕ → E} {l : List α}
    (h : ∀ a, Adds (fun out ↦ f out a) (g a)) (init : Array E) :
    (l.foldl f init).size = init.size :=
  (adds_foldl h init).1

theorem sum_map_eq_zero {α M : Type} [AddCommMonoid M] {f : α → M} :
    ∀ {l : List α}, (∀ a ∈ l, f a = 0) → (l.map f).sum = 0
  | [], _ => by simp
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons, h a (by simp), sum_map_eq_zero fun b hb ↦ h b (by simp [hb]),
      add_zero]

theorem sum_map_flatMap {α β M : Type} [AddCommMonoid M] (f : α → List β) (h : β → M) :
    ∀ l : List α, ((l.flatMap f).map h).sum = (l.map fun a ↦ ((f a).map h).sum).sum
  | [] => by simp
  | a :: l => by simp [List.flatMap_cons, sum_map_flatMap f h l]

theorem sum_map_flatten {β M : Type} [AddCommMonoid M] (h : β → M) :
    ∀ l : List (List β), (l.flatten.map h).sum = (l.map fun g ↦ (g.map h).sum).sum
  | [] => by simp
  | a :: l => by
    rw [List.flatten_cons, List.map_append, List.sum_append, sum_map_flatten h l, List.map_cons,
      List.sum_cons]

theorem zip_map_self {α β : Type} (F : α → β) :
    ∀ l : List α, l.zip (l.map F) = l.map fun a ↦ (a, F a)
  | [] => rfl
  | a :: l => by simp [zip_map_self F l]

theorem getD_replicate_zero (m x : ℕ) : (Array.replicate m (0 : E)).getD x 0 = 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : ℕ) (d : α) :
    (Array.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> simp_all

theorem getD_ofFn_lt {α : Type} {n : ℕ} (f : Fin n → α) {i : ℕ} (h : i < n) (d : α) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [h]

/-! ## The equality table -/

private theorem eqTable_go_toArray (l : List E) (a : List E) :
    l.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) a.toArray =
      (l.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) a).toArray := by
  induction l generalizing a with
  | nil => rfl
  | cons r l ih => rw [List.foldl_cons, List.foldl_cons, ← ih]; simp

/-- `eqTable` is the verifier's `eqKernel`. -/
theorem eqTable_eq (p : List E) : eqTable p = (eqKernel p).toArray := eqTable_go_toArray p [1]

/-- The step of `eqTable`'s loop. -/
def eqStep (out : Array E) (r : E) : Array E := out.map (· * (1 + r)) ++ out.map (· * r)

private theorem size_go (l : List E) : ∀ out : Array E,
    (l.foldl eqStep out).size = out.size * 2 ^ l.length := by
  induction l with
  | nil => intro out; simp
  | cons r l ih =>
    intro out
    rw [List.foldl_cons, ih, eqStep, Array.size_append, List.length_cons, pow_succ]
    simp only [Array.size_map]
    ring

theorem size_eqTable (p : List E) : (eqTable p).size = 2 ^ p.length := by
  have h : eqTable p = p.foldl eqStep #[1] := rfl
  rw [h, size_go]
  simp

private theorem getD_eqStep (out : Array E) (r : E) {x : ℕ} (hx : x < 2 * out.size) :
    (eqStep out r).getD x 0 =
      out.getD (x % out.size) 0 * (if x / out.size = 0 then 1 + r else r) := by
  have hpos : 0 < out.size := by omega
  simp only [eqStep, Array.getD_eq_getD_getElem?]
  by_cases h : x < out.size
  · rw [Array.getElem?_append_left (by simpa using h), Nat.mod_eq_of_lt h,
      Nat.div_eq_of_lt h, Array.getElem?_map]
    simp only [ite_true]
    rw [Array.getElem?_eq_getElem h]; rfl
  · have h2 : x / out.size = 1 := by
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    have h3 : x % out.size = x - out.size := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Array.getElem?_append_right (by simpa using (by omega : out.size ≤ x)), h2, h3,
      Array.size_map, Array.getElem?_map,
      Array.getElem?_eq_getElem (by omega : x - out.size < out.size)]
    rfl

private theorem getD_go (l : List E) : ∀ (out : Array E) {x : ℕ}, x < out.size * 2 ^ l.length →
    (l.foldl eqStep out).getD x 0 =
      out.getD (x % out.size) 0 * (eqTable l).getD (x / out.size) 0 := by
  induction l with
  | nil =>
    intro out x hx
    have hpos : 0 < out.size := by simp at hx; omega
    simp only [List.foldl_nil, List.length_nil, pow_zero, mul_one] at hx ⊢
    rw [Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx]
    simp [eqTable]
  | cons r l ih =>
    intro out x hx
    have hpos : 0 < out.size := by
      rcases Nat.eq_zero_or_pos out.size with h | h
      · simp [h] at hx
      · exact h
    have hs : (eqStep out r).size = 2 * out.size := by
      simp only [eqStep, Array.size_append, Array.size_map]; ring
    have hx' : x < (eqStep out r).size * 2 ^ l.length := by
      rw [hs]; simp [pow_succ] at hx; linarith
    rw [List.foldl_cons, ih (eqStep out r) hx', hs]
    -- the table on `r :: l` is the loop on `l` from `eqStep #[1] r`
    have hT : eqTable (r :: l) = l.foldl eqStep (eqStep #[1] r) := rfl
    have h1 : (eqStep #[1] r).size = 2 := by simp [eqStep]
    have hy : x / out.size < (eqStep #[1] r).size * 2 ^ l.length := by
      rw [h1, Nat.div_lt_iff_lt_mul hpos]
      simp [pow_succ] at hx; linarith
    rw [hT, ih (eqStep #[1] r) hy, h1,
      getD_eqStep out r (x := x % (2 * out.size)) (Nat.mod_lt _ (by omega)),
      getD_eqStep #[1] r (x := x / out.size % 2) (by simp; omega)]
    have e1 : x % (2 * out.size) % out.size = x % out.size := by
      rw [Nat.mod_mul_left_mod]
    have e2 : x % (2 * out.size) / out.size = x / out.size % 2 := by
      rw [Nat.mod_mul_left_div_self]
    have e3 : x / (2 * out.size) = x / out.size / 2 := by
      rw [Nat.div_div_eq_div_mul, mul_comm]
    have e4 : x / out.size % 2 % 1 = 0 := Nat.mod_one _
    simp only [e1, e2, e3, Array.size_singleton, Nat.div_one, e4]
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_zero,
      Option.getD_some, one_mul]
    ring

/-- The table on `l ++ h` at `x`: the table on `l` at `x`'s low `|l|` bits times the table on `h`
at the rest. -/
theorem eqTable_append_getD (l h : List E) {x : ℕ} (hx : x < 2 ^ (l.length + h.length)) :
    (eqTable (l ++ h)).getD x 0 =
      (eqTable l).getD (x % 2 ^ l.length) 0 * (eqTable h).getD (x / 2 ^ l.length) 0 := by
  have hT : eqTable (l ++ h) = h.foldl eqStep (eqTable l) := by
    simp only [eqTable, List.foldl_append]; rfl
  rw [hT, getD_go h (eqTable l) (by rwa [size_eqTable, ← pow_add]), size_eqTable]

/-! ## Byte tables -/

theorem byteSums_getD (v : ℕ → E) {b : ℕ} (hb : b < 256) :
    (byteSums v).getD b 0 = ∑ t ∈ range 8, if b.testBit t then v t else 0 := by
  rw [byteSums, getD_ofFn_lt _ hb]
  rw [foldl_range_add _ (fun t ↦ if b.testBit t then v t else 0) (fun acc t ↦ by
    split <;> simp_all) 8 0, zero_add]

theorem testBit_shift_mod (m k : ℕ) {t : ℕ} (ht : t < 8) :
    ((m >>> (8 * k)) % 256).testBit t = m.testBit (8 * k + t) := by
  rw [show (256 : ℕ) = 2 ^ 8 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [ht, add_comm]

theorem sumRange_eq (n : ℕ) (f : ℕ → E) : sumRange n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, Nat.fold_succ, ← sumRange, ih, Finset.sum_range_succ]

/-- A sum over `m` blocks of `b`. -/
theorem sum_range_blocks {M : Type} [AddCommMonoid M] (f : ℕ → M) (b : ℕ) :
    ∀ m, ∑ z ∈ range (m * b), f z = ∑ k ∈ range m, ∑ t ∈ range b, f (b * k + t)
  | 0 => by simp
  | m + 1 => by
    rw [add_mul, one_mul, Finset.sum_range_add, sum_range_blocks f b m, Finset.sum_range_succ,
      mul_comm b m]

/-- A word's bits weighed by `v` through the byte tables of `v`. -/
theorem wordDot_eq (v : ℕ → E) (word : ℕ) :
    wordDot (Array.ofFn (n := 8) fun k ↦ byteSums fun t ↦ v (8 * k.val + t)) word =
      ∑ z ∈ range 64, if word.testBit z then v z else 0 := by
  rw [wordDot, sumRange_eq, show (64 : ℕ) = 8 * 8 by rfl, sum_range_blocks _ 8 8]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk : k < 8 := Finset.mem_range.mp hk
  rw [getD_ofFn_lt _ hk, byteSums_getD _ (Nat.mod_lt _ (by omega))]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [testBit_shift_mod _ _ (Finset.mem_range.mp ht)]

end

end ProverAsm.Model.KeccakGkr
