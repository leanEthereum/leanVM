module

public import Spec.Prover.Gkr
public import Common.FieldLaws
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Two

/-!
# The GKR layer state's shared pieces, and a radix-four round of the specification per tree

The pieces of `crates/prover/lean_vm_core/src/gkr.rs` that both the vertical kernels and the
products' driver use: `add4` and `sum_tasks` (`sumTasks`, its sequential arm: the parallel arm
combines the tasks' sums by XOR in slot order, which the pool contract justifies), `coarsen`, and
`SplitEq`, `eq(vars, ·)` as the tensor product of a table over the low `loBits` variables and one
over the rest (`SplitEq.weight`). A range `a..b` of rows is the pair `(a, b)`.

A layer's rows are stored as a prefix of the logical table, every row past it the identity
four-tuple (`fullT`); `ones` lists runs of rows known to be the identity (`OnesValid`), sorted
(`Sorted`).

On the specification's side, a round's polynomial of a radix-four step (`gkrRound 2`) is the
three trees' polynomials (`treeRound`) batched by the combiner (`gkrRound_two`), and a tree's
message, as the Rust's kernels compute it, is `(q(0) + q(1), c2, c3, c4)` of its polynomial
(`msg4`).
-/

@[expose] public section

namespace ProverAsm.Model.Gkr

open LeanVM.Parameters LeanVM.Prover

/-! ## Messages -/

/-- A message: four field elements (`[F192; 4]`). -/
abbrev Msg := Fin 4 → E

/-- `add4`: the messages' lane-wise sum. -/
def add4 (a b : Msg) : Msg := fun i ↦ a i + b i

/-- `sum_tasks`: `Σ_t f(t)` over `0..tasks`, the tasks' sums added in order. -/
def sumTasks (tasks : Nat) (f : Nat → Msg) : Msg :=
  (List.range tasks).foldl (fun acc t ↦ add4 acc (f t)) 0

/-- A tree's message from its round polynomial's coefficients `c0, …, c4`: `(q(0) + q(1), c2, c3,
c4)`, the constant `c0` left out (the claim fixes it). -/
def msg4 (P : List E) : Msg :=
  ![P.getD 1 0 + P.getD 2 0 + P.getD 3 0 + P.getD 4 0, P.getD 2 0, P.getD 3 0, P.getD 4 0]

theorem add4_eq (a b : Msg) : add4 a b = a + b := rfl

theorem sumTasks_eq (tasks : Nat) (f : Nat → Msg) :
    sumTasks tasks f = ∑ t ∈ Finset.range tasks, f t := by
  induction tasks with
  | zero => rfl
  | succ n ih =>
    rw [sumTasks, List.range_succ, List.foldl_append, ← sumTasks, ih, Finset.sum_range_succ]
    rfl

/-! ## Runs of identity rows -/

/-- `coarsen`: the rows of a level `shift` binary levels up whose children are all in `ones`. -/
def coarsen (ones : List (Nat × Nat)) (shift : Nat) : List (Nat × Nat) :=
  (ones.map fun r ↦ ((r.1 + 2 ^ shift - 1) / 2 ^ shift, r.2 / 2 ^ shift)).filter fun r ↦ r.1 < r.2

/-- Runs sorted, disjoint and nonempty. -/
def Sorted (ones : List (Nat × Nat)) : Prop :=
  ones.Pairwise (fun r r' ↦ r.2 ≤ r'.1) ∧ ∀ r ∈ ones, r.1 < r.2

/-- Every row of a run of `ones` is the identity in the table `T` of four-tuples. -/
def OnesValid (T : Array E) (ones : List (Nat × Nat)) : Prop :=
  ∀ r ∈ ones, ∀ j, r.1 ≤ j → j < r.2 → ∀ c < 4, T.getD (4 * j + c) 1 = 1

/-- The logical table of `rows` four-tuples whose stored prefix is `values`, the identity past it. -/
def fullT (values : Array E) (rows : Nat) : Array E :=
  Array.ofFn (n := 4 * rows) fun i ↦ values.getD i.1 1

/-- A layer of `rows` logical rows stored as `values` with the identity runs `ones`: whole rows, a
prefix of the logical table, every run's rows the identity. -/
def Rep (values : Array E) (ones : List (Nat × Nat)) (rows : Nat) : Prop :=
  values.size % 4 = 0 ∧ values.size ≤ 4 * rows ∧ OnesValid (fullT values rows) ones

/-- **A run of `coarsen ones s` lies within a run of `ones`**, its rows' children all in it. -/
theorem mem_coarsen {ones : List (Nat × Nat)} {s : Nat} {r' : Nat × Nat} (h : r' ∈ coarsen ones s) :
    r'.1 < r'.2 ∧ ∃ r ∈ ones, r.1 ≤ r'.1 * 2 ^ s ∧ r'.2 * 2 ^ s ≤ r.2 := by
  simp only [coarsen, List.mem_filter, List.mem_map, decide_eq_true_eq] at h
  obtain ⟨⟨r, hr, rfl⟩, hlt⟩ := h
  have hp := Nat.two_pow_pos s
  refine ⟨hlt, r, hr, ?_, Nat.div_mul_le_self _ _⟩
  show r.1 ≤ (r.1 + 2 ^ s - 1) / 2 ^ s * 2 ^ s
  have h1 := Nat.mod_add_div' (r.1 + 2 ^ s - 1) (2 ^ s)
  have h2 := Nat.mod_lt (r.1 + 2 ^ s - 1) hp
  omega

/-- `coarsen` keeps the runs sorted. -/
theorem sorted_coarsen {ones : List (Nat × Nat)} (h : Sorted ones) (s : Nat) :
    Sorted (coarsen ones s) := by
  refine ⟨?_, fun r hr ↦ (mem_coarsen hr).1⟩
  apply List.Pairwise.filter
  rw [List.pairwise_map]
  refine h.1.imp fun {a b} hab ↦ ?_
  have hp := Nat.two_pow_pos s
  calc a.2 / 2 ^ s ≤ b.1 / 2 ^ s := Nat.div_le_div_right hab
    _ ≤ (b.1 + 2 ^ s - 1) / 2 ^ s := Nat.div_le_div_right (by omega)

/-- An entry of an array read within its size does not depend on the default. -/
theorem getD_of_lt {T : Array E} {i : Nat} (h : i < T.size) (d d' : E) : T.getD i d = T.getD i d' := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- Entry `i` of a radix-four fold: child `i mod 4` of rows `2·(i / 4)` and `2·(i / 4) + 1`
interpolated at `r`. -/
theorem getD_foldStride (r : E) (T : Array E) {i : Nat} (h : i < T.size / 2) (d : E) :
    (foldStride 2 r T).getD i d =
      (1 + r) * T.getD (i % 4 + 8 * (i / 4)) 0 + r * T.getD (i % 4 + 8 * (i / 4) + 4) 0 := by
  simp [foldStride, Array.getD_eq_getD_getElem?, h]

/-- A fold of the specification turns the rows whose two children are the identity into the
identity: `coarsen ones 1` is valid for the folded table. -/
theorem onesValid_foldStride {T : Array E} {ones : List (Nat × Nat)} (h : OnesValid T ones)
    (h8 : T.size % 8 = 0) (r : E) : OnesValid (foldStride 2 r T) (coarsen ones 1) := by
  intro r' hr' j hj1 hj2 c hc
  obtain ⟨-, q, hq, hq1, hq2⟩ := mem_coarsen hr'
  by_cases hi : 4 * j + c < T.size / 2
  · have h0 := h q hq (2 * j) (by omega) (by omega) c hc
    have h1 := h q hq (2 * j + 1) (by omega) (by omega) c hc
    rw [getD_of_lt (by omega) 1 0] at h0 h1
    rw [getD_foldStride r T hi, show (4 * j + c) % 4 + 8 * ((4 * j + c) / 4) = 4 * (2 * j) + c by omega,
      show 4 * (2 * j) + c + 4 = 4 * (2 * j + 1) + c by omega, h0, h1, mul_one, mul_one, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]
  · simp [foldStride, Array.getD_eq_getD_getElem?, hi]

/-! ## The split equality table -/

/-- `SplitEq`: `eq(vars, ·)` as the table `lo` over the low `loBits` variables and the table `hi`
over the rest; entry `p` is `lo[p mod 2^loBits]·hi[p / 2^loBits]`. -/
structure SplitEq where
  lo : Array E
  hi : Array E
  loBits : Nat

/-- `SplitEq::new`: at least half the variables, and at least three (all when fewer), low. -/
def SplitEq.new (vars : List E) : SplitEq :=
  let loBits := max ((vars.length + 1) / 2) (min vars.length 3)
  ⟨eqTable (vars.take loBits), eqTable (vars.drop loBits), loBits⟩

/-- `lo8`: entries `8i … 8i + 7` of `lo`, eight lanes. -/
def SplitEq.lo8 (eq : SplitEq) (i : Nat) : Fin 8 → E := fun p ↦ eq.lo.getD (8 * i + p.1) 0

theorem eqTable_snoc (l : List E) (r : E) :
    eqTable (l ++ [r]) = (eqTable l).map (· * (1 + r)) ++ (eqTable l).map (· * r) := by
  simp [eqTable, List.foldl_append]

theorem size_eqTable (l : List E) : (eqTable l).size = 2 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l r ih =>
    rw [eqTable_snoc, Array.size_append, Array.size_map, Array.size_map, ih, List.length_append,
      List.length_singleton, Nat.pow_succ]
    omega

private theorem getD_map_append (x : Array E) (f g : E → E) (k : Nat) :
    (x.map f ++ x.map g).getD k 0 =
      if k < x.size then f (x.getD k 0) else if k < 2 * x.size then g (x.getD (k - x.size) 0) else 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  by_cases h1 : k < x.size
  · simp [h1, Array.getD_eq_getD_getElem?]
  · by_cases h2 : k < 2 * x.size
    · simp [h1, h2, Array.getD_eq_getD_getElem?, show k - x.size < x.size by omega]
    · simp [h1, h2, show ¬ k - x.size < x.size by omega]

/-- **The equality table of `a ++ b` is the tensor product of `a`'s and `b`'s.** -/
theorem eqTable_append (a b : List E) {i j : Nat} (hi : i < 2 ^ a.length) (hj : j < 2 ^ b.length) :
    (eqTable (a ++ b)).getD (i + 2 ^ a.length * j) 0 = (eqTable a).getD i 0 * (eqTable b).getD j 0 := by
  induction b using List.reverseRecOn generalizing j with
  | nil =>
    simp only [List.length_nil, pow_zero, Nat.lt_one_iff] at hj
    subst hj
    simp [eqTable]
  | append_singleton b r ih =>
    rw [← List.append_assoc, eqTable_snoc, eqTable_snoc, getD_map_append, getD_map_append,
      size_eqTable, size_eqTable, List.length_append]
    rw [List.length_append, List.length_singleton, Nat.pow_succ] at hj
    have hA : i + 2 ^ a.length * j < 2 ^ a.length * (j + 1) := by rw [Nat.mul_add]; omega
    have hB : 2 ^ a.length * j ≤ i + 2 ^ a.length * j := by omega
    rw [Nat.pow_add]
    by_cases hjb : j < 2 ^ b.length
    · have hk : i + 2 ^ a.length * j < 2 ^ a.length * 2 ^ b.length :=
        lt_of_lt_of_le hA (Nat.mul_le_mul_left _ hjb)
      simp only [hk, hjb, ↓reduceIte]
      rw [ih hjb]
      ring
    · have hle : 2 ^ b.length ≤ j := by omega
      have hk : ¬ i + 2 ^ a.length * j < 2 ^ a.length * 2 ^ b.length := by
        have := Nat.mul_le_mul_left (2 ^ a.length) hle; omega
      have hk2 : i + 2 ^ a.length * j < 2 * (2 ^ a.length * 2 ^ b.length) := by
        have := Nat.mul_le_mul_left (2 ^ a.length) (show j + 1 ≤ 2 ^ b.length * 2 by omega)
        rw [Nat.mul_add, ← Nat.mul_assoc] at this; omega
      have he : i + 2 ^ a.length * j - 2 ^ a.length * 2 ^ b.length =
          i + 2 ^ a.length * (j - 2 ^ b.length) := by
        rw [Nat.mul_sub]; have := Nat.mul_le_mul_left (2 ^ a.length) hle; omega
      simp only [hk, hk2, hjb, show j < 2 * 2 ^ b.length by omega, ↓reduceIte]
      rw [he, ih (by omega)]
      ring

theorem SplitEq.loBits_le (vars : List E) : (SplitEq.new vars).loBits ≤ vars.length := by
  simp only [SplitEq.new]; omega

/-- With three variables or more, at least three are low: `lo` is whole groups of eight. -/
theorem SplitEq.three_le_loBits {vars : List E} (h : 3 ≤ vars.length) : 3 ≤ (SplitEq.new vars).loBits := by
  simp only [SplitEq.new]; omega

/-- **`SplitEq::new vars`'s weight of entry `p` is `eq(vars, ·)`'s.** -/
theorem SplitEq.weight (vars : List E) {p : Nat} (hp : p < 2 ^ vars.length) :
    (SplitEq.new vars).lo.getD (p % 2 ^ (SplitEq.new vars).loBits) 0 *
      (SplitEq.new vars).hi.getD (p / 2 ^ (SplitEq.new vars).loBits) 0 = (eqTable vars).getD p 0 := by
  have hk := SplitEq.loBits_le vars
  generalize hl : (SplitEq.new vars).loBits = k at hk
  have hlo : (SplitEq.new vars).lo = eqTable (vars.take k) := by rw [← hl]; rfl
  have hhi : (SplitEq.new vars).hi = eqTable (vars.drop k) := by rw [← hl]; rfl
  rw [hlo, hhi]
  have ht : (vars.take k).length = k := List.length_take_of_le hk
  have hd : (vars.drop k).length = vars.length - k := List.length_drop
  have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hq : p / 2 ^ k < 2 ^ (vars.drop k).length := by
    rw [hd, Nat.div_lt_iff_lt_mul hpk, ← Nat.pow_add, Nat.sub_add_cancel hk]; exact hp
  have := eqTable_append (vars.take k) (vars.drop k) (i := p % 2 ^ k) (j := p / 2 ^ k)
    (by rw [ht]; exact Nat.mod_lt _ hpk) hq
  rw [List.take_append_drop, ht, Nat.mod_add_div] at this
  exact this.symm

/-! ## A round of a radix-four step, per tree -/

/-- A tree's round polynomial in a radix-four step: per row below the coordinate bound next, the
equality weight of the remaining coordinates times its four children's line product. -/
def treeRound (t : Array E) (rest : List E) : List E :=
  let eqT := eqTable rest.tail
  sumCoeffs 5 eqT.size fun b ↦ scaleCoeffs (eqT.getD b 0) (lineProd 2 t b)

theorem getD_addCoeffs : ∀ (a b : List E) (j : Nat), (addCoeffs a b).getD j 0 = a.getD j 0 + b.getD j 0
  | [], b, j => by simp [addCoeffs]
  | _ :: _, [], j => by simp [addCoeffs]
  | _ :: _, _ :: _, 0 => by simp [addCoeffs]
  | _ :: a, _ :: b, j + 1 => by
    simp only [addCoeffs, List.getD_cons_succ]
    exact getD_addCoeffs a b j

theorem length_addCoeffs : ∀ (a b : List E), (addCoeffs a b).length = max a.length b.length
  | [], b => by simp [addCoeffs]
  | _ :: _, [] => by simp [addCoeffs]
  | _ :: a, _ :: b => by simp [addCoeffs, length_addCoeffs a b]

theorem getD_scaleCoeffs (s : E) (a : List E) (j : Nat) :
    (scaleCoeffs s a).getD j 0 = s * a.getD j 0 := by
  simp only [scaleCoeffs, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a[j]? <;> simp

theorem sumCoeffs_succ (k n : Nat) (v : Nat → List E) :
    sumCoeffs k (n + 1) v = addCoeffs (sumCoeffs k n v) (v n) := by
  simp only [sumCoeffs, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem getD_sumCoeffs (k n : Nat) (v : Nat → List E) (j : Nat) :
    (sumCoeffs k n v).getD j 0 = ∑ i ∈ Finset.range n, (v i).getD j 0 := by
  induction n with
  | zero =>
    simp only [sumCoeffs, List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty,
      List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  | succ n ih => rw [sumCoeffs_succ, getD_addCoeffs, ih, Finset.sum_range_succ]

theorem length_sumCoeffs (k n : Nat) (v : Nat → List E) (hv : ∀ i < n, (v i).length ≤ k) :
    (sumCoeffs k n v).length = k := by
  induction n with
  | zero => simp [sumCoeffs]
  | succ n ih =>
    rw [sumCoeffs_succ, length_addCoeffs, ih fun i hi ↦ hv i (by omega)]
    exact max_eq_left (hv n (by omega))

theorem length_lineProd (t : Array E) (b : Nat) : (lineProd 2 t b).length = 5 := by
  simp [lineProd, Nat.fold_succ, mulLine, length_addCoeffs, scaleCoeffs]

theorem length_treeRound (t : Array E) (rest : List E) : (treeRound t rest).length = 5 :=
  length_sumCoeffs _ _ _ fun _ _ ↦ by rw [scaleCoeffs, List.length_map, length_lineProd]

/-- Entry `j` of a tree's round polynomial: the weighted sum of its rows' line products'. -/
theorem getD_treeRound (t : Array E) (rest : List E) (j : Nat) :
    (treeRound t rest).getD j 0 =
      ∑ b ∈ Finset.range (2 ^ rest.tail.length),
        (eqTable rest.tail).getD b 0 * (lineProd 2 t b).getD j 0 := by
  rw [treeRound, getD_sumCoeffs, size_eqTable]
  exact Finset.sum_congr rfl fun b _ ↦ getD_scaleCoeffs _ _ _

private theorem ext_getD {a b : List E} (hl : a.length = b.length)
    (h : ∀ j, a.getD j 0 = b.getD j 0) : a = b := by
  apply List.ext_getElem hl
  intro j h1 h2
  have := h j
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at this

/-- **A round of a radix-four step is the three trees' round polynomials batched by the
combiner.** -/
theorem gkrRound_two (c : E) (st : GkrFold) :
    gkrRound 2 c st = addCoeffs (treeRound st.t₀ st.rest)
      (scaleCoeffs c (addCoeffs (treeRound st.t₁ st.rest) (scaleCoeffs c (treeRound st.t₂ st.rest)))) := by
  apply ext_getD
  · rw [gkrRound, length_sumCoeffs _ _ _ fun _ _ ↦ by
      simp only [scaleCoeffs, List.length_map, length_addCoeffs, length_lineProd, max_self]; omega]
    simp only [length_addCoeffs, scaleCoeffs, List.length_map, length_treeRound, max_self]
  · intro j
    simp only [gkrRound, getD_sumCoeffs, getD_addCoeffs, getD_scaleCoeffs, getD_treeRound,
      size_eqTable, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring

end ProverAsm.Model.Gkr

end
