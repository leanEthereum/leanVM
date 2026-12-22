module

public import ProverAsm.Bus.X64.Rms.Arith
public import ProverAsm.Bus.X64.Products.Closure.KitAcc

/-!
# `round_message_scalar`'s window: the block's accumulators

`SplitEq::sum`'s block sums its pairs' summands unreduced (`[F192Unreduced; 4]`): word `q` of
coefficient `c` of accumulator `k` is the low (`q = 0`) or high word of the coefficient's carry-less
network, summed over `formula k`'s products of the pair (`accSpec`, lane `0`: a scalar).

- `red_accSpec`: an increment's two words, reduced, are limb `c` of `incr`;
- `AccInv`: the accumulators' words, reduced, are the sums `S`;
- `accInv_step`: an edge whose every accumulator word is new and checked keeps `AccInv`, the sums
  increased by `incr`.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes LeanVM.Parameters
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)

@[expose] public section

/-- The terms of word `q` of coefficient `c` of accumulator `k`'s increment. -/
def accSpec (R : Arith RD) (k c q : Nat) : List (TermD (Lf RD)) :=
  (formula k).flatMap fun xy => netD c (q == 1) (fun m => lims R xy.1 m 0) (fun m => lims R xy.2 m 0)

/-- The accumulators' words, reduced, are the sums `S`. -/
def AccInv (F : List (Nat × Fact RD)) (g : Nat → BitVec 64) (S : Nat → E) : Prop :=
  ∀ k < 4, ∀ c < 3, ∃ j0 j1, ghostOf F (.acc k c 0) = some j0 ∧ ghostOf F (.acc k c 1) = some j1 ∧
    red (g j0) (g j1) = lwk c (S k)

end

public section

variable {R : Arith RD} {g : Nat → BitVec 64}

/-- **An increment's two words, reduced**, are limb `c` of its products. -/
theorem red_accSpec (k : Nat) {c : Nat} (hc : c < 3) :
    red (denD (Lf.val R g) (accSpec R k c 0)) (denD (Lf.val R g) (accSpec R k c 1)) = lwk c (incr R k) := by
  unfold accSpec incr
  simp only [show ((0 : Nat) == 1) = false from rfl, show ((1 : Nat) == 1) = true from rfl]
  generalize formula k = l
  induction l with
  | nil =>
    simp only [List.flatMap_nil, denD_nil, List.map_nil, List.sum_nil, red_zero]
    exact (lwk_zero c).symm
  | cons xy l ih =>
    simp only [List.flatMap_cons, denD_append, List.map_cons, List.sum_cons, lwk_add] at ih ⊢
    rw [red_xor, ih, netD_red hc (fun m _ => xsD_lims R g xy.1 m 0) (fun m _ => xsD_lims R g xy.2 m 0)]

variable [Kraken.Labels] {F F' : List (Nat × Fact RD)} {env : Env}

/-- **An edge keeps the accumulators**, each word new and checked, the sums increased. -/
theorem accInv_step (hR : R.Ok) {σ : List (Nat × Sym)} (hok : factsOk R σ F F' (accSpec R) = true)
    (hF : FactsHold R F env.vars)
    (hload : ∀ r off q, R.load r off = some q → env.load r off 8 = lwk q.2.1 (R.val q.1 q.2.2))
    {S : Nat → E} (hI : AccInv F env.vars S)
    (hnew : ∀ q ∈ F', ∀ k c w, q.2 = .acc k c w → (σ.lookup q.1).isSome)
    (hhas : ∀ k < 4, ∀ c < 3, ∀ w < 2, (ghostOf F' (.acc k c w)).isSome) :
    AccInv F' (gOf σ env) fun k => S k + incr R k := by
  intro k hk c hc
  have word : ∀ w, ∀ j', ghostOf F' (.acc k c w) = some j' → ∃ j, ghostOf F (.acc k c w) = some j ∧
      gOf σ env j' = env.vars j ^^^ denD (Lf.val R env.vars) (accSpec R k c w) := by
    intro w j' hj'
    have hm := ghostOf_mem hj'
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (hnew _ hm k c w rfl)
    have h1 := List.all_eq_true.mp hok _ hm
    simp only [hT] at h1
    rw [gOf_some hT]
    exact acc_word hR hF hload h1
  obtain ⟨j0, j1, e0, e1, hv⟩ := hI k hk c hc
  obtain ⟨n0, f0⟩ := Option.isSome_iff_exists.mp (hhas k hk c hc 0 (by decide))
  obtain ⟨n1, f1⟩ := Option.isSome_iff_exists.mp (hhas k hk c hc 1 (by decide))
  obtain ⟨i0, d0, v0⟩ := word 0 n0 f0
  obtain ⟨i1, d1, v1⟩ := word 1 n1 f1
  rw [e0] at d0; rw [e1] at d1
  cases d0; cases d1
  refine ⟨n0, n1, f0, f1, ?_⟩
  rw [v0, v1, red_xor, hv, red_accSpec k hc, lwk_add]

end

end ProverAsm.Bus.X64.Rms
