module

public import Spec.Prover.Whir
public import Common.FieldLaws
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# What the WHIR prover's model rests on

The monad laws of the specification's `Script`, which the model's loops are sequenced with, and
sums: a left fold that adds terms (`foldl_add`), the specification's `sumRange`, and a sum split
into windows, the last one short, of pairs (`sum_windows`) or of elements (`sum_windows1`), which
is how every chunked reduction of the prover covers its terms.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Recursive

open LeanVM.Parameters LeanVM.Prover

/-! ## The script monad -/

namespace Script

variable {α β γ : Type}

theorem bind_eq (s : LeanVM.Prover.Script α) (f : α → LeanVM.Prover.Script β) : s >>= f = s.bind f :=
  rfl

theorem pure_eq (a : α) : (pure a : LeanVM.Prover.Script α) = .ret a := rfl

theorem ret_bind (a : α) (f : α → LeanVM.Prover.Script β) : (LeanVM.Prover.Script.ret a).bind f = f a :=
  rfl

theorem bind_ret : ∀ s : LeanVM.Prover.Script α, s.bind .ret = s
  | .ret _ => rfl
  | .send _ k => by simp only [LeanVM.Prover.Script.bind, bind_ret k]
  | .sample k => by simp only [LeanVM.Prover.Script.bind, bind_ret]
  | .grind k => by simp only [LeanVM.Prover.Script.bind, bind_ret k]
  | .commit _ k => by simp only [LeanVM.Prover.Script.bind, bind_ret k]
  | .query k => by simp only [LeanVM.Prover.Script.bind, bind_ret]

theorem bind_assoc (f : α → LeanVM.Prover.Script β) (g : β → LeanVM.Prover.Script γ) :
    ∀ s : LeanVM.Prover.Script α, (s.bind f).bind g = s.bind fun a ↦ (f a).bind g
  | .ret _ => rfl
  | .send _ k => by simp only [LeanVM.Prover.Script.bind, bind_assoc f g k]
  | .sample k => by simp only [LeanVM.Prover.Script.bind, bind_assoc f g]
  | .grind k => by simp only [LeanVM.Prover.Script.bind, bind_assoc f g k]
  | .commit _ k => by simp only [LeanVM.Prover.Script.bind, bind_assoc f g k]
  | .query k => by simp only [LeanVM.Prover.Script.bind, bind_assoc f g]

theorem bind_congr {s : LeanVM.Prover.Script α} {f g : α → LeanVM.Prover.Script β} (h : ∀ a, f a = g a) :
    s.bind f = s.bind g := by
  rw [funext h]

/-- Two continuations of `sampleN n` that agree on the lists of `n` challenges give one script. -/
theorem sampleN_bind_congr {f g : List E → LeanVM.Prover.Script β} :
    ∀ n, (∀ z, z.length = n → f z = g z) →
      (LeanVM.Prover.Script.sampleN n).bind f = (LeanVM.Prover.Script.sampleN n).bind g
  | 0, h => h [] rfl
  | n + 1, h => by
    show LeanVM.Prover.Script.sample _ = LeanVM.Prover.Script.sample _
    congr 1
    funext x
    simp only [ret_bind, bind_eq, bind_assoc, pure_eq]
    exact sampleN_bind_congr n fun z hz ↦ h (x :: z) (by simp [hz])

end Script

/-! ## Sums -/

variable {M : Type} [AddCommMonoid M]

/-- A left fold that adds `g p` for `p < n`, from `a`, is `a` plus their sum. -/
theorem foldl_add (g : ℕ → M) (a : M) (n : ℕ) :
    (List.range n).foldl (fun s p ↦ s + g p) a = a + ∑ p ∈ Finset.range n, g p := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; simp [add_assoc]

/-- The specification's `sumRange` is the sum. -/
theorem sumRange_eq (n : ℕ) (f : ℕ → E) : sumRange n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; simp only [sumRange, Nat.fold_succ]

/-- **A sum over windows**: the pairs `p < n / 2` of `n` elements, cut into windows of `W` elements
(`W` even), window `c` from element `c·W` holding `min W (n - c·W)` of them and so their pairs
`c·(W/2) + p`, `p < min W (n - c·W) / 2`. The last window may be short, even odd: its trailing
element is no pair. -/
theorem sum_windows (g : ℕ → M) (W : ℕ) (hW : 0 < W) (h2 : W % 2 = 0) :
    ∀ n o : ℕ, ∑ c ∈ Finset.range ((n + W - 1) / W),
        ∑ p ∈ Finset.range (min W (n - c * W) / 2), g (o + c * (W / 2) + p) =
      ∑ p ∈ Finset.range (n / 2), g (o + p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o
    by_cases hn : n ≤ W
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [Nat.div_eq_of_lt (show W - 1 < W by omega)]
      · have hc : (n + W - 1) / W = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        simp [hc, Nat.min_eq_right hn]
    · have hc : (n + W - 1) / W = (n - W + W - 1) / W + 1 := by
        rw [show n + W - 1 = (n - W + W - 1) + W by omega, Nat.add_div_right _ hW]
      have hsplit : n / 2 = W / 2 + (n - W) / 2 := by omega
      rw [hc, Finset.sum_range_succ', hsplit, Finset.sum_range_add]
      simp only [Nat.zero_mul, Nat.sub_zero, Nat.min_eq_left (Nat.le_of_not_le hn), add_zero]
      rw [add_comm]
      congr 1
      have := ih (n - W) (by omega) (o + W / 2)
      simp only [← add_assoc]
      rw [← this]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [show n - (c + 1) * W = n - W - c * W by rw [Nat.succ_mul]; omega]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 1
      rw [Nat.succ_mul]; omega

/-- **A sum over windows of single elements**: the elements `i < n`, cut into windows of `W`,
window `c` holding `min W (n - c·W)` of them. -/
theorem sum_windows1 (g : ℕ → M) (W : ℕ) (hW : 0 < W) :
    ∀ n o : ℕ, ∑ c ∈ Finset.range ((n + W - 1) / W),
        ∑ i ∈ Finset.range (min W (n - c * W)), g (o + c * W + i) =
      ∑ i ∈ Finset.range n, g (o + i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o
    by_cases hn : n ≤ W
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [Nat.div_eq_of_lt (show W - 1 < W by omega)]
      · have hc : (n + W - 1) / W = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        simp [hc, Nat.min_eq_right hn]
    · have hc : (n + W - 1) / W = (n - W + W - 1) / W + 1 := by
        rw [show n + W - 1 = (n - W + W - 1) + W by omega, Nat.add_div_right _ hW]
      rw [hc, Finset.sum_range_succ', show n = W + (n - W) by omega, Finset.sum_range_add]
      simp only [Nat.zero_mul, Nat.sub_zero, add_zero,
        Nat.min_eq_left (show W ≤ W + (n - W) by omega)]
      rw [add_comm, show W + (n - W) - W = n - W by omega]
      congr 1
      have := ih (n - W) (by omega) (o + W)
      simp only [← add_assoc]
      rw [← this]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [show W + (n - W) - (c + 1) * W = n - W - c * W by rw [Nat.succ_mul]; omega]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 1
      rw [Nat.succ_mul]; omega

end ProverAsm.Model.Whir.Recursive

end
