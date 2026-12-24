module

public import ProverAsm.Model.Layout.Coord

/-!
# The verifier's forms and flushes, as its Rust builds them

`verifier::layout::{Form, Flushes}` (`crates/verifier/src/layout.rs`), which the prover calls
through `verifier::layout::tables` (`tables::flushes` makes each form a coordinate). A `Form` is a
`BTreeMap` from monomial to coefficient: here its entries in key order (`FormRs`), the keys compared
as `Vec<usize>` compares them (`monoCmp`), an addition into an entry `entry().or_default() +=`
(`entryAdd`). The specification's `Form` keeps its terms in insertion order, so the Rust's form is
the specification's with its terms sorted by monomial (`FormRs.ofForm`).

`evaluate_ofForm` proves the order changes no form's value, and `value_coordOf_ofForm` that the
coordinate `tables::coord` makes of the Rust's form, its terms in key order, is the specification's
form at the row, as `value_coordOf` proves for its terms in insertion order.
-/

@[expose] public section

namespace ProverAsm.Model.Layout.Verifier

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-! ## Field constants -/

/-- `E::new(c0, c1, c2)`: the word of three 64-bit limbs. -/
def eNew (c0 c1 c2 : UInt64) : E := ⟨⟨c0⟩, ⟨c1⟩, ⟨c2⟩⟩

/-- `E::GEN`, `g = x`. -/
def eGen : E := eNew 2 0 0

/-- `layout::gpow`: `E::GEN.pow(index)`. -/
def gpowRs (index : Nat) : E := eGen ^ index

/-- `SEP_STATE`, `SEP_MEM`, `SEP_BYTECODE`, `SEP_CONSTRAINT`: `E::ONE`, `E::GEN`, `E::new(4, 0, 0)`,
`E::new(8, 0, 0)`. -/
def sepStateRs : E := eNew 1 0 0
def sepMemRs : E := eGen
def sepBytecodeRs : E := eNew 4 0 0
def sepConstraintRs : E := eNew 8 0 0

/-! ## `Form` -/

/-- `<Vec<usize> as Ord>::cmp`: lexicographic, a proper prefix first. -/
def monoCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match compare a b with
    | .eq => monoCmp as bs
    | o => o

/-- `monoCmp` reversed is the swapped order. -/
theorem monoCmp_swap : ∀ a b : List Nat, monoCmp b a = (monoCmp a b).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [monoCmp]
    rcases Nat.lt_trichotomy x y with h | rfl | h
    · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_gt.mpr h]; rfl
    · rw [Nat.compare_eq_eq.mpr rfl]; exact monoCmp_swap xs ys
    · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_lt.mpr h]; rfl

/-- `monoCmp` is `.eq` exactly on equal monomials. -/
theorem monoCmp_eq_iff : ∀ a b : List Nat, monoCmp a b = .eq ↔ a = b
  | [], [] => by simp [monoCmp]
  | [], _ :: _ => by simp [monoCmp]
  | _ :: _, [] => by simp [monoCmp]
  | x :: xs, y :: ys => by
    simp only [monoCmp, List.cons.injEq]
    rcases Nat.lt_trichotomy x y with h | rfl | h
    · rw [Nat.compare_eq_lt.mpr h]; simp; omega
    · rw [Nat.compare_eq_eq.mpr rfl]; simpa using monoCmp_eq_iff xs ys
    · rw [Nat.compare_eq_gt.mpr h]; simp; omega

/-- `monoCmp`'s `.lt` is transitive. -/
theorem monoCmp_lt_trans :
    ∀ a b c : List Nat, monoCmp a b = .lt → monoCmp b c = .lt → monoCmp a c = .lt
  | [], _ :: _, _ :: _, _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [monoCmp] at *
    rcases Nat.lt_trichotomy x y with hxy | rfl | hxy
    · rw [Nat.compare_eq_lt.mpr hxy] at h1
      rcases Nat.lt_trichotomy y z with hyz | rfl | hyz
      · rw [Nat.compare_eq_lt.mpr (hxy.trans hyz)]
      · rw [Nat.compare_eq_lt.mpr hxy]
      · rw [Nat.compare_eq_gt.mpr hyz] at h2; cases h2
    · rw [Nat.compare_eq_eq.mpr rfl] at h1
      rcases Nat.lt_trichotomy x z with hyz | rfl | hyz
      · rw [Nat.compare_eq_lt.mpr hyz]
      · rw [Nat.compare_eq_eq.mpr rfl] at h2 ⊢; exact monoCmp_lt_trans _ _ _ h1 h2
      · rw [Nat.compare_eq_gt.mpr hyz] at h2; cases h2
    · rw [Nat.compare_eq_gt.mpr hxy] at h1; cases h1
  | [], [], _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | _, _ :: _, [], _, h => by cases h

/-- `*terms.entry(m).or_default() += v` on a `BTreeMap`'s entries in key order: the entry's
coefficient plus `v`, or a new entry `E::ZERO + v` at its place. -/
def entryAdd : List (List Nat × E) → List Nat → E → List (List Nat × E)
  | [], m, v => [(m, 0 + v)]
  | (m', c) :: rest, m, v =>
    match monoCmp m m' with
    | .lt => (m, 0 + v) :: (m', c) :: rest
    | .eq => (m', c + v) :: rest
    | .gt => (m', c) :: entryAdd rest m v

/-- Entries in strictly increasing key order: a `BTreeMap`'s. -/
def TermsSorted (ts : List (List Nat × E)) : Prop := ts.Pairwise fun a b ↦ monoCmp a.1 b.1 = .lt

/-- `entryAdd`'s keys: `m` and the entries'. -/
theorem entryAdd_keys : ∀ (ts : List (List Nat × E)) (m : List Nat) (v : E),
    ∀ x ∈ entryAdd ts m v, x.1 = m ∨ ∃ y ∈ ts, x.1 = y.1
  | [], m, v, x, hx => by simp [entryAdd] at hx; exact .inl (by rw [hx])
  | (m', c) :: rest, m, v, x, hx => by
    simp only [entryAdd] at hx
    split at hx
    · simp at hx; rcases hx with rfl | rfl | hx
      · exact .inl rfl
      · exact .inr ⟨_, List.mem_cons_self, rfl⟩
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, rfl⟩
    · simp at hx; rcases hx with rfl | hx
      · exact .inr ⟨_, List.mem_cons_self, rfl⟩
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, rfl⟩
    · simp at hx; rcases hx with rfl | hx
      · exact .inr ⟨_, List.mem_cons_self, rfl⟩
      · rcases entryAdd_keys rest m v x hx with h | ⟨y, hy, h⟩
        · exact .inl h
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-- `entryAdd` keeps the entries sorted. -/
theorem entryAdd_sorted : ∀ (ts : List (List Nat × E)) (m : List Nat) (v : E),
    TermsSorted ts → TermsSorted (entryAdd ts m v)
  | [], m, v, _ => by simp [entryAdd, TermsSorted]
  | (m', c) :: rest, m, v, hs => by
    rw [TermsSorted, List.pairwise_cons] at hs
    simp only [TermsSorted, entryAdd]
    split
    · next h =>
      refine List.Pairwise.cons ?_ (List.Pairwise.cons hs.1 hs.2)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact monoCmp_lt_trans _ _ _ h (hs.1 x hx)
    · next h =>
      obtain rfl := (monoCmp_eq_iff _ _).mp h
      exact List.Pairwise.cons hs.1 hs.2
    · next h =>
      refine List.Pairwise.cons ?_ (entryAdd_sorted rest m v hs.2)
      intro x hx
      rcases entryAdd_keys rest m v x hx with hx | ⟨y, hy, hx⟩
      · rw [hx, monoCmp_swap, h]; rfl
      · rw [hx]; exact hs.1 y hy

/-- `layout::Form`: its `BTreeMap`'s entries, in key order. -/
structure FormRs where
  terms : List (List Nat × E) := []
  deriving Inhabited, DecidableEq

namespace FormRs

/-- A form whose monomials are strictly increasing (`monoCmp`): a `BTreeMap`'s, as `add_scaled`'s
search assumes. -/
def Sorted (f : FormRs) : Prop := TermsSorted f.terms

/-- `Form::term`: one monomial. -/
def term (monomial : List Nat) (coefficient : E) : FormRs := ⟨[(monomial, coefficient)]⟩

/-- `Form::add_scaled`: each of `other`'s entries, in key order, times `weight`, added into its
entry. -/
def addScaled (f other : FormRs) (weight : E) : FormRs :=
  ⟨other.terms.foldl (fun acc t ↦ entryAdd acc t.1 (weight * t.2)) f.terms⟩

/-- `<Form as Add>::add`: `add_scaled` by `E::ONE`. -/
def add (f g : FormRs) : FormRs := f.addScaled g 1

/-- `Form::sum`: folded from `Form::default()`. -/
def sum (forms : List FormRs) : FormRs := forms.foldl add {}

/-- `add_scaled` of a sorted form is sorted. -/
theorem addScaled_sorted {f : FormRs} (hf : f.Sorted) (g : FormRs) (w : E) :
    (f.addScaled g w).Sorted := by
  suffices h : ∀ ts, TermsSorted ts →
      TermsSorted (g.terms.foldl (fun acc t ↦ entryAdd acc t.1 (w * t.2)) ts) from h _ hf
  induction g.terms with
  | nil => exact fun _ h => h
  | cons t rest ih => exact fun ts h => ih _ (entryAdd_sorted _ _ _ h)

theorem add_sorted {f : FormRs} (hf : f.Sorted) (g : FormRs) : (f.add g).Sorted :=
  addScaled_sorted hf g 1

theorem empty_sorted : ({} : FormRs).Sorted := List.Pairwise.nil

/-- `Form::sum` is sorted: it adds into `Form::default()`. -/
theorem sum_sorted (forms : List FormRs) : (sum forms).Sorted := by
  suffices h : ∀ f : FormRs, f.Sorted → (forms.foldl add f).Sorted from h _ empty_sorted
  induction forms with
  | nil => exact fun _ h => h
  | cons g rest ih => exact fun f h => ih _ (add_sorted h g)

theorem term_sorted (monomial : List Nat) (coefficient : E) : (term monomial coefficient).Sorted :=
  List.pairwise_singleton _ _

/-- `Form::evaluate`: each entry's coefficient times its columns, summed from zero. -/
def evaluate (f : FormRs) (column : Nat → E) : E :=
  sumE (f.terms.map fun t ↦ t.1.foldl (fun acc i ↦ acc * column i) t.2)

/-- A term inserted before the first of a list's whose monomial is not below its own. -/
def insertTerm (t : List Nat × E) : List (List Nat × E) → List (List Nat × E)
  | [] => [t]
  | u :: us => if monoCmp t.1 u.1 == .gt then u :: insertTerm t us else t :: u :: us

/-- Terms sorted by monomial, by insertion: a structural sort, which the kernel evaluates. -/
def sortTerms : List (List Nat × E) → List (List Nat × E)
  | [] => []
  | t :: ts => insertTerm t (sortTerms ts)

/-- The specification's form as the Rust holds it: its terms sorted by monomial. A specification
form with a repeated monomial gives a form that is not `Sorted` (`insertTerm` keeps both), which
`add_scaled`'s precondition rejects; with distinct monomials it is sorted (`ofForm_sorted`). -/
def ofForm (f : Form) : FormRs := ⟨sortTerms f.terms⟩

end FormRs

/-- `layout::constant`. -/
def constant (value : E) : FormRs := .term [] value

/-- `layout::col`. -/
def col (index exponent : Nat) : FormRs := .term [index] (gpowRs exponent)

/-- `layout::prod`: the monomial's columns sorted. -/
def prod (a b exponent : Nat) : FormRs := .term [min a b, max a b] (gpowRs exponent)

theorem constant_sorted (value : E) : (constant value).Sorted := FormRs.term_sorted _ _

theorem col_sorted (index exponent : Nat) : (col index exponent).Sorted := FormRs.term_sorted _ _

theorem prod_sorted (a b exponent : Nat) : (prod a b exponent).Sorted := FormRs.term_sorted _ _

/-! ## `Flushes` -/

/-- `layout::Flushes`. -/
structure FlushesRs where
  push : List (List FormRs) := []
  pull : List (List FormRs) := []
  deriving Inhabited, DecidableEq

namespace FlushesRs

def pair (f : FlushesRs) (push pull : List FormRs) : FlushesRs := ⟨f.push ++ [push], f.pull ++ [pull]⟩

def stateDerived (f : FlushesRs) (pc fp : Nat) (npc nfp : FormRs) : FlushesRs :=
  f.pair [constant sepStateRs, npc, nfp] [constant sepStateRs, col pc 0, col fp 0]

def stateStep (f : FlushesRs) (pc fp : Nat) : FlushesRs := f.stateDerived pc fp (col pc 1) (col fp 0)

def constraints (f : FlushesRs) (constraints : List FormRs) : FlushesRs :=
  let zeros := List.replicate constraints.length (constant 0)
  f.pair ([constant sepConstraintRs] ++ constraints) ([constant sepConstraintRs] ++ zeros)

/-- `Flushes::counted`: the prefix's two forms, the counter, the suffix. -/
def counted (f : FlushesRs) (pre : FormRs × FormRs) (counter : FormRs) (count : Nat)
    (suffix : List FormRs) : FlushesRs :=
  let side := fun counter : FormRs ↦ [pre.1, pre.2] ++ [counter] ++ suffix
  f.pair (side counter) (side (col count 0))

def bytecode (f : FlushesRs) (pc count opcode : Nat) (operands : List FormRs) : FlushesRs :=
  let suffix := [constant (gpowRs opcode)] ++ operands
  f.counted (constant sepBytecodeRs, col pc 0) (col count 1) count suffix

/-- `Flushes::memory`, its three values a `[Form; 3]`. -/
def memory (f : FlushesRs) (address : FormRs) (count : Nat) (values : Vector FormRs 3) : FlushesRs :=
  f.counted (constant sepMemRs, address) (col count 1) count values.toList

def memoryIfAny (f : FlushesRs) (flags : List Nat) (address : FormRs) (count : Nat)
    (values : Vector FormRs 3) : FlushesRs :=
  let toggles := flags.flatMap fun flag ↦ [prod flag count 1, prod flag count 0]
  let counter := FormRs.sum (col count 0 :: toggles)
  f.counted (constant sepMemRs, address) counter count values.toList

/-- `Flushes::memory_cols`: limb `i` the column `columns[i]`, a missing one zero
(`std::array::from_fn`). -/
def memoryCols (f : FlushesRs) (address : FormRs) (count : Nat) (columns : List Nat) : FlushesRs :=
  let values := Vector.ofFn fun limb : Fin 3 ↦
    match columns[limb.val]? with
    | some column => col column 0
    | none => constant 0
  f.memory address count values

/-- The specification's flushes as the Rust holds them, each form's terms sorted. -/
def ofFlushes (f : Flushes) : FlushesRs :=
  ⟨f.push.map (·.map FormRs.ofForm), f.pull.map (·.map FormRs.ofForm)⟩

end FlushesRs

/-! ## The order of a form's terms changes nothing -/

private theorem insertTerm_perm (t : List Nat × E) :
    ∀ l, (FormRs.insertTerm t l).Perm (t :: l)
  | [] => .refl _
  | u :: us => by
    unfold FormRs.insertTerm
    split
    · exact ((insertTerm_perm t us).cons u).trans (.swap t u us)
    · exact .refl _

private theorem sortTerms_perm : ∀ l, (FormRs.sortTerms l).Perm l
  | [] => .refl _
  | t :: ts => (insertTerm_perm t _).trans ((sortTerms_perm ts).cons t)

/-- `ofForm` permutes the terms. -/
theorem FormRs.ofForm_perm (f : Form) : (FormRs.ofForm f).terms.Perm f.terms :=
  sortTerms_perm f.terms

private theorem insertTerm_sorted (t : List Nat × E) :
    ∀ l, TermsSorted l → (∀ u ∈ l, u.1 ≠ t.1) → TermsSorted (FormRs.insertTerm t l)
  | [], _, _ => List.pairwise_singleton _ _
  | u :: us, hs, hne => by
    rw [TermsSorted, List.pairwise_cons] at hs
    unfold FormRs.insertTerm
    split
    · next h =>
      have hgt : monoCmp t.1 u.1 = .gt := by simpa using h
      refine List.Pairwise.cons (fun x hx => ?_)
        (insertTerm_sorted t us hs.2 fun v hv => hne v (List.mem_cons_of_mem _ hv))
      rcases List.mem_cons.mp ((insertTerm_perm t us).subset hx) with rfl | hx
      · rw [monoCmp_swap, hgt]; rfl
      · exact hs.1 x hx
    · next h =>
      have hlt : monoCmp t.1 u.1 = .lt := by
        have hne' : monoCmp t.1 u.1 ≠ .eq := fun he =>
          hne u List.mem_cons_self ((monoCmp_eq_iff _ _).mp he).symm
        revert h hne'
        cases monoCmp t.1 u.1 <;> simp
      refine List.Pairwise.cons (fun x hx => ?_) (List.Pairwise.cons hs.1 hs.2)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hlt
      · exact monoCmp_lt_trans _ _ _ hlt (hs.1 x hx)

/-- `ofForm` of a form whose monomials are distinct is sorted. -/
theorem FormRs.ofForm_sorted {f : Form} (hf : (f.terms.map (·.1)).Nodup) : (FormRs.ofForm f).Sorted := by
  unfold FormRs.ofForm FormRs.Sorted
  generalize f.terms = l at hf
  induction l with
  | nil => exact List.Pairwise.nil
  | cons t ts ih =>
    rw [List.map_cons, List.nodup_cons] at hf
    exact insertTerm_sorted t _ (ih hf.2) fun u hu he =>
      hf.1 (List.mem_map.mpr ⟨u, (sortTerms_perm ts).subset hu, he⟩)

/-- `sumE` of a permutation. -/
private theorem sumE_perm {l l' : List E} (h : l.Perm l') : sumE l = sumE l' := by
  simp only [sumE, ← List.sum_eq_foldl]
  exact h.sum_eq

/-- **The Rust's form has the specification's value.** -/
theorem FormRs.evaluate_ofForm (f : Form) (column : Nat → E) :
    (FormRs.ofForm f).evaluate column = f.evaluate column :=
  sumE_perm ((FormRs.ofForm_perm f).map _)

/-- **The coordinate of the Rust's form is the specification's form**: `tables::coord` reads the
terms in key order; the coordinate so made, at a row of `K` words, is the form at that row. -/
theorem value_coordOf_ofForm (f : Form) (hf : Shaped f) (col : Nat → K) :
    ofK ((coordOf ⟨(FormRs.ofForm f).terms⟩).value col) = f.evaluate fun i ↦ ofK (col i) := by
  have hs : Shaped ⟨(FormRs.ofForm f).terms⟩ :=
    fun t ht ↦ hf t ((FormRs.ofForm_perm f).mem_iff.mp ht)
  rw [value_coordOf _ hs]
  exact FormRs.evaluate_ofForm f _

end ProverAsm.Model.Layout.Verifier

end
