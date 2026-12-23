module

public import ProverAsm.Model.Gkr.Products.Model

/-!
# `SplitEq::sum` as the code runs it

The scalar closures run `SplitEq::sum` as two loops: per block, from `start` to the block's end
(`blockEnd`), the terms summed (`blockSum`, one pair at a time: `blockSum_succ`), then the block's sum
scaled by its high factor and added to the total. `sumFrom`'s fuel is any bound on the pairs left
(`sumFrom_fuel`), so the total plus `sumFrom` from the next block is the sum throughout
(`sumFrom_step`), and nothing is left at the end (`sumFrom_self`).
-/

@[expose] public section

namespace ProverAsm.Model.Gkr

open LeanVM.Parameters LeanVM.Prover

namespace SplitEq

variable (eq : SplitEq) (term : Nat → E → Msg)

/-- The end of the block that holds `start`, or `stop`. -/
def blockEnd (stop start : Nat) : Nat := min stop ((start / 2 ^ eq.loBits + 1) * 2 ^ eq.loBits)

/-- The terms `start .. e`, each weighted by its low factor. -/
def blockSum (start e : Nat) : Msg :=
  (List.range' start (e - start)).foldl (fun acc p ↦ add4 acc (term p (eq.lo.getD (p % 2 ^ eq.loBits) 0))) 0

theorem blockSum_self (start : Nat) : eq.blockSum term start start = 0 := by simp [blockSum]

/-- One more term. -/
theorem blockSum_succ {start p : Nat} (h : start ≤ p) :
    eq.blockSum term start (p + 1) =
      add4 (eq.blockSum term start p) (term p (eq.lo.getD (p % 2 ^ eq.loBits) 0)) := by
  rw [blockSum, blockSum, show p + 1 - start = (p - start) + 1 by omega, List.range'_concat,
    List.foldl_append, Nat.one_mul, show start + (p - start) = p by omega]
  rfl

theorem lt_blockEnd {stop start : Nat} (h : start < stop) : start < eq.blockEnd stop start := by
  have hpk : 0 < 2 ^ eq.loBits := Nat.two_pow_pos _
  have := Nat.lt_div_mul_add (a := start) hpk
  simp only [blockEnd, Nat.succ_mul]
  omega

theorem blockEnd_le (stop start : Nat) : eq.blockEnd stop start ≤ stop := Nat.min_le_left _ _

/-- `sumFrom`'s fuel is any bound on the pairs left. -/
theorem sumFrom_fuel (stop : Nat) : ∀ f1 f2 start, stop - start ≤ f1 → stop - start ≤ f2 →
    eq.sumFrom stop term f1 start = eq.sumFrom stop term f2 start
  | 0, 0, _, _, _ => rfl
  | 0, f2 + 1, start, h1, _ => by
    simp [sumFrom, show ¬ start < stop by omega]
  | f1 + 1, 0, start, _, h2 => by
    simp [sumFrom, show ¬ start < stop by omega]
  | f1 + 1, f2 + 1, start, h1, h2 => by
    rw [sumFrom, sumFrom]
    split
    · rename_i h
      have := eq.lt_blockEnd h
      have hb : min stop ((start / 2 ^ eq.loBits + 1) * 2 ^ eq.loBits) = eq.blockEnd stop start := rfl
      dsimp only
      rw [hb, sumFrom_fuel stop f1 f2 _ (by omega) (by omega)]
    · rfl

/-- **A block of `SplitEq::sum`**: its high factor times its terms, then the blocks after it. -/
theorem sumFrom_step {stop start : Nat} (h : start < stop) :
    eq.sumFrom stop term (stop - start) start =
      add4 (fun i ↦ eq.hi.getD (start / 2 ^ eq.loBits) 0 * eq.blockSum term start (eq.blockEnd stop start) i)
        (eq.sumFrom stop term (stop - eq.blockEnd stop start) (eq.blockEnd stop start)) := by
  have hl := eq.lt_blockEnd h
  have hb : min stop ((start / 2 ^ eq.loBits + 1) * 2 ^ eq.loBits) = eq.blockEnd stop start := rfl
  rw [show stop - start = (stop - start - 1) + 1 by omega, sumFrom]
  simp only [h, ite_true, hb]
  rw [eq.sumFrom_fuel term stop (stop - start - 1) (stop - eq.blockEnd stop start) _ (by omega) (by omega)]
  rfl

theorem sumFrom_self (stop : Nat) : eq.sumFrom stop term (stop - stop) stop = 0 := by
  simp [sumFrom]

theorem sum_eq_sumFrom (run : Nat × Nat) : eq.sum run term = eq.sumFrom run.2 term (run.2 - run.1) run.1 :=
  rfl

end SplitEq

end ProverAsm.Model.Gkr

end
