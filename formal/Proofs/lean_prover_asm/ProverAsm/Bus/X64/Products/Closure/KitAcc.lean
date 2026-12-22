module

public import ProverAsm.Bus.X64.Products.Closure.KitFacts

/-!
# The closures' kit: unreduced accumulators

A message kernel sums products over the lanes without reducing them (`F192x4::mul_sum`, the `Sum4`
accumulators): word `q` of coefficient `c` of a `mul_sum` is, for the two lanes of its 128-bit
block (`2 (q / 2)`, `2 (q / 2) + 1`), the low (`q` even) or high word of the coefficient's
carry-less network. An accumulator `k` adds the `mul_sum`s `formula k` (pairs of operands, each a
XOR of atoms): `mulSumSpec`, the terms an edge checks its new words against (`factOk`'s `acc`).

- `red_mulSumSpec`: the words, reduced pairwise (`q = 0, 2` low, `q = 1, 3` high, as `Sum4::reduce`
  folds its two blocks), are limb `c` of the sum over the pairs and the lanes of the products;
- `AccInv`: the accumulators' words, so reduced, are the model's sums `S`;
- `accInv_step`: an edge whose every accumulator word is new and checked keeps `AccInv`, the sums
  increased by `formula`'s products.
-/

namespace ProverAsm.Bus.X64.Products.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes LeanVM.Parameters
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)

@[expose] public section

variable {A : Type}

/-- The terms of word `q` of coefficient `c` of accumulator `k`'s increment. -/
def mulSumSpec (R : Arith A) (formula : Nat → List (List A × List A)) (k c q : Nat) : List (TermD (Lf A)) :=
  (formula k).flatMap fun xy => [2 * (q / 2), 2 * (q / 2) + 1].flatMap fun i =>
    netD c (q % 2 == 1) (fun m => lims R xy.1 m i) (fun m => lims R xy.2 m i)

/-- Accumulator `k`'s increment: over its pairs, the four lanes' products. -/
def mulSumVal (R : Arith A) (formula : Nat → List (List A × List A)) (k : Nat) : E :=
  ((formula k).map fun xy => ((List.range 4).map fun i => R.sum xy.1 i * R.sum xy.2 i).sum).sum

/-- The accumulators' words, reduced, are the sums `S`. -/
def AccInv [DecidableEq A] (F : List (Nat × Fact A)) (g : Nat → BitVec 64) (S : Nat → E) : Prop :=
  ∀ k < 4, ∀ c < 3, ∃ j0 j1 j2 j3, ghostOf F (.acc k c 0) = some j0 ∧ ghostOf F (.acc k c 1) = some j1 ∧
    ghostOf F (.acc k c 2) = some j2 ∧ ghostOf F (.acc k c 3) = some j3 ∧
    red (g j0 ^^^ g j2) (g j1 ^^^ g j3) = lwk c (S k)

end

public section

variable {A : Type} {R : Arith A} {g : Nat → BitVec 64}

theorem lwk_sum (m : Nat) : ∀ l : List E, lwk m l.sum = (l.map (lwk m)).foldr (· ^^^ ·) 0#64
  | [] => by simp only [List.sum_nil, List.map_nil, List.foldr_nil]; rcases m with _ | _ | m <;> rfl
  | a :: l => by simp only [List.sum_cons, lwk_add, lwk_sum m l, List.map_cons, List.foldr_cons]

theorem denD_flatMap {B : Type} (f : B → List (TermD (Lf A))) (v : Lf A → BitVec 64) :
    ∀ l : List B, denD v (l.flatMap f) = (l.map fun b => denD v (f b)).foldr (· ^^^ ·) 0#64
  | [] => rfl
  | b :: l => by rw [List.flatMap_cons, denD_append, denD_flatMap f v l]; rfl

theorem lwk_zero (m : Nat) : lwk m 0 = 0#64 := by rcases m with _ | _ | m <;> rfl

theorem red_zero : red 0#64 0#64 = 0#64 := by
  rw [red_def]; simp

theorem xor4 (a b c d : BitVec 64) : a ^^^ b ^^^ (c ^^^ d) = a ^^^ c ^^^ (b ^^^ d) := by
  ac_rfl

/-- The terms of one pair's `mul_sum`, word `q` of coefficient `c`. -/
def partSpec (R : Arith A) (c : Nat) (xy : List A × List A) (q : Nat) : List (TermD (Lf A)) :=
  [2 * (q / 2), 2 * (q / 2) + 1].flatMap fun i =>
    netD c (q % 2 == 1) (fun m => lims R xy.1 m i) (fun m => lims R xy.2 m i)

set_option linter.unusedSimpArgs false in
theorem red_partSpec (xy : List A × List A) {c : Nat} (hc : c < 3) :
    red (denD (Lf.val R g) (partSpec R c xy 0) ^^^ denD (Lf.val R g) (partSpec R c xy 2))
      (denD (Lf.val R g) (partSpec R c xy 1) ^^^ denD (Lf.val R g) (partSpec R c xy 3)) =
      lwk c (((List.range 4).map fun i => R.sum xy.1 i * R.sum xy.2 i).sum) := by
  have hn : ∀ i, red (denD (Lf.val R g) (netD c false (fun m => lims R xy.1 m i) fun m => lims R xy.2 m i))
      (denD (Lf.val R g) (netD c true (fun m => lims R xy.1 m i) fun m => lims R xy.2 m i)) =
      lwk c (R.sum xy.1 i * R.sum xy.2 i) :=
    fun i => netD_red hc (fun m _ => xsD_lims R g xy.1 m i) (fun m _ => xsD_lims R g xy.2 m i)
  simp only [partSpec, List.flatMap_cons, List.flatMap_nil, List.append_nil, denD_append]
  simp only [show (0 : Nat) / 2 = 0 by rfl, show (1 : Nat) / 2 = 0 by rfl, show (2 : Nat) / 2 = 1 by rfl,
    show (3 : Nat) / 2 = 1 by rfl, show (0 : Nat) % 2 = 0 by rfl, show (1 : Nat) % 2 = 1 by rfl,
    show (2 : Nat) % 2 = 0 by rfl, show (3 : Nat) % 2 = 1 by rfl, Nat.mul_zero, Nat.mul_one, Nat.zero_add,
    show ((0 : Nat) == 1) = false by rfl, show ((1 : Nat) == 1) = true by rfl,
    show (2 : Nat) + 1 = 3 by rfl]
  rw [red_xor, red_xor, red_xor, hn, hn, hn, hn]
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lwk_add,
    lwk_zero, BitVec.xor_zero, BitVec.zero_xor]
  ac_rfl

/-- **An accumulator's increment's words, reduced pairwise**, are limb `c` of its products. -/
theorem red_mulSumSpec (formula : Nat → List (List A × List A)) (k : Nat) {c : Nat} (hc : c < 3) :
    red (denD (Lf.val R g) (mulSumSpec R formula k c 0) ^^^ denD (Lf.val R g) (mulSumSpec R formula k c 2))
      (denD (Lf.val R g) (mulSumSpec R formula k c 1) ^^^ denD (Lf.val R g) (mulSumSpec R formula k c 3)) =
      lwk c (mulSumVal R formula k) := by
  have e : ∀ q, mulSumSpec R formula k c q = (formula k).flatMap fun xy => partSpec R c xy q := fun _ => rfl
  rw [e, e, e, e, mulSumVal]
  generalize formula k = l
  induction l with
  | nil =>
    simp only [List.flatMap_nil, denD_nil, BitVec.xor_self, List.map_nil, List.sum_nil, red_zero]
    rcases c with _ | _ | c <;> rfl
  | cons xy l ih =>
    simp only [List.flatMap_cons, denD_append, List.map_cons, List.sum_cons, lwk_add] at ih ⊢
    rw [← ih, ← red_partSpec xy hc, ← red_xor]
    congr 1 <;> ac_rfl

variable [DecidableEq A] [Kraken.Labels] {F : List (Nat × Fact A)} {env : Env}

/-- A new accumulator word: the old one and the increment's terms. -/
theorem acc_word (hR : R.Ok) (hF : FactsHold R F env.vars)
    (hload : ∀ r off q, R.load r off = some q → env.load r off 8 = lwk q.2.1 (R.val q.1 q.2.2))
    {formula : Nat → List (List A × List A)} {k c q : Nat} {T : Sym}
    (h : factOk R F (mulSumSpec R formula) (.acc k c q) T = true) :
    ∃ j, ghostOf F (.acc k c q) = some j ∧
      T.eval env = env.vars j ^^^ denD (Lf.val R env.vars) (mulSumSpec R formula k c q) := by
  simp only [factOk] at h
  split at h
  · rename_i l j hlT hj
    refine ⟨j, hj, ?_⟩
    have := eq_of_isZeroD (v := Lf.val R env.vars) (l := l) (l' := .lin (.word j) :: mulSumSpec R formula k c q) h
    rw [termsD_eval (leafOf_eval hR hF hload) hlT, this]
    rfl
  · cases h

/-- **An edge keeps the accumulators**, each word new and checked, the sums increased. -/
theorem accInv_step (hR : R.Ok) {σ : List (Nat × Sym)} {F' : List (Nat × Fact A)}
    {formula : Nat → List (List A × List A)} (hok : factsOk R σ F F' (mulSumSpec R formula) = true)
    (hF : FactsHold R F env.vars)
    (hload : ∀ r off q, R.load r off = some q → env.load r off 8 = lwk q.2.1 (R.val q.1 q.2.2))
    {S : Nat → E} (hI : AccInv F env.vars S)
    (hnew : ∀ q ∈ F', ∀ k c w, q.2 = .acc k c w → (σ.lookup q.1).isSome)
    (hhas : ∀ k < 4, ∀ c < 3, ∀ w < 4, (ghostOf F' (.acc k c w)).isSome) :
    AccInv F' (gOf σ env) fun k => S k + mulSumVal R formula k := by
  intro k hk c hc
  have word : ∀ w, ∀ j', ghostOf F' (.acc k c w) = some j' → ∃ j, ghostOf F (.acc k c w) = some j ∧
      gOf σ env j' = env.vars j ^^^ denD (Lf.val R env.vars) (mulSumSpec R formula k c w) := by
    intro w j' hj'
    have hm := ghostOf_mem hj'
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (hnew _ hm k c w rfl)
    have h1 := List.all_eq_true.mp hok _ hm
    simp only [hT] at h1
    rw [gOf_some hT]
    exact acc_word hR hF hload h1
  obtain ⟨j0, j1, j2, j3, e0, e1, e2, e3, hv⟩ := hI k hk c hc
  have get : ∀ w < 4, ∃ j', ghostOf F' (.acc k c w) = some j' := fun w hw =>
    Option.isSome_iff_exists.mp (hhas k hk c hc w hw)
  obtain ⟨n0, f0⟩ := get 0 (by decide)
  obtain ⟨n1, f1⟩ := get 1 (by decide)
  obtain ⟨n2, f2⟩ := get 2 (by decide)
  obtain ⟨n3, f3⟩ := get 3 (by decide)
  obtain ⟨i0, d0, v0⟩ := word 0 n0 f0
  obtain ⟨i1, d1, v1⟩ := word 1 n1 f1
  obtain ⟨i2, d2, v2⟩ := word 2 n2 f2
  obtain ⟨i3, d3, v3⟩ := word 3 n3 f3
  rw [e0] at d0; rw [e1] at d1; rw [e2] at d2; rw [e3] at d3
  cases d0; cases d1; cases d2; cases d3
  refine ⟨n0, n1, n2, n3, f0, f1, f2, f3, ?_⟩
  rw [v0, v1, v2, v3, xor4 (env.vars j0), xor4 (env.vars j1), red_xor, hv, red_mulSumSpec formula k hc,
    lwk_add]
end

end ProverAsm.Bus.X64.Products.Closure
