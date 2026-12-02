/-
  Rv64mcFaithful.ProofF.Layout.AddScaledBudget

  **`AddScaledC`'s peak at its allowance** (`waves.md` section 6, the row "the `add_scaled` side loop": 2,000,000 bytes
  each, geometric growth of each `Form`'s monomial vector, 81 and 258 monomials).

  `addScaledP f g cap` is `growsP 40 cap (|f| + |g|) + monoCost g`. The growth chain from any capacity to `n` terms
  allocates at most `4 · 40 · n + 4 · 40` bytes: after its first step every capacity is at least 4 and doubles, so
  the chain sums to at most twice its last capacity, which is at most `max (2 n) 4` (`growsP_le`). Each clone costs
  at most `8 D + 16` bytes for a monomial at most `D` long (`monoCost_le`). Over atoms `F`, `O`, `D` the peak is at
  most `160 (F + O) + 160 + O (8 D + 16)` (`addScaledP_le_of`); at the section's shapes it is below 2,000,000
  (`addScaledP_le`). The capacity needs no bound: a larger capacity only shortens the chain.

  ## Main definitions

  * `asAllow`: the allowance, 2,000,000 bytes

  ## Main results

  * `growsP_le`, `monoCost_le`, `addScaledP_le_of`, `addScaledP_le`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Layout

namespace Rv64mc.ProofF.Layout.AddScaledBudget

open Rv64mc.Heap.Llff LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared.Contracts

/-- **The allowance of one `add_scaled` call** in `verify_bus_balance`'s side loop (`waves.md` section 6). -/
def asAllow : Nat := 2000000

private theorem alignSize_mul {sz k : Nat} (h8 : 8 ∣ sz) (hsz : 4 ≤ sz) (hk : 4 ≤ k) :
    alignSize (sz * k) = sz * k := by
  have h16 : 16 ≤ sz * k := le_trans (by omega) (Nat.mul_le_mul hsz hk)
  have hd : 8 ∣ sz * k := Dvd.dvd.mul_right h8 k
  unfold alignSize alignUp minSize; omega

private theorem growsP_le' {sz c n : Nat} (h : n ≤ c) : growsP sz c n = 0 := by
  rw [growsP]; simp only [h, ↓reduceIte]

private theorem growsP_lt {sz c n : Nat} (h : c < n) :
    growsP sz c n = alignSize (sz * max (2 * c) 4) + growsP sz (max (2 * c) 4) n := by
  rw [growsP]; simp only [Nat.not_le.mpr h, ↓reduceIte]

/-- From a capacity `c ≥ 2` below `n`, the chain plus twice its first capacity is at most four times `n`. -/
private theorem growsP_le_two {sz : Nat} (h8 : 8 ∣ sz) (hsz : 4 ≤ sz) (n c : Nat) (hc : 2 ≤ c) (hlt : c < n) :
    growsP sz c n + 2 * (sz * c) ≤ 4 * (sz * n) := by
  have hmax : max (2 * c) 4 = 2 * c := by omega
  rw [growsP_lt hlt, hmax, alignSize_mul h8 hsz (by omega)]
  have hcn : sz * c ≤ sz * n := Nat.mul_le_mul_left sz hlt.le
  have h2 : sz * (2 * c) = 2 * (sz * c) := by rw [Nat.mul_left_comm]
  by_cases hn : n ≤ 2 * c
  · rw [growsP_le' hn, h2, Nat.add_zero, ← Nat.two_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left 4 hcn
  · have := growsP_le_two h8 hsz n (2 * c) (by omega) (by omega)
    rw [h2] at this ⊢; omega
termination_by n - c

/-- **`grow_one`'s chain** from any capacity to `n` elements of `sz` bytes (`8 ∣ sz`, `sz ≥ 4`) allocates at most
`4 sz n + 4 sz`. -/
theorem growsP_le {sz : Nat} (h8 : 8 ∣ sz) (hsz : 4 ≤ sz) (c n : Nat) : growsP sz c n ≤ 4 * (sz * n) + 4 * sz := by
  by_cases hn : n ≤ c
  · rw [growsP_le' hn]; omega
  by_cases hc : 2 ≤ c
  · have := growsP_le_two h8 hsz n c hc (by omega); omega
  · have hmax : max (2 * c) 4 = 4 := by omega
    rw [growsP_lt (by omega), hmax, alignSize_mul h8 hsz (le_refl 4), Nat.mul_comm sz 4]
    by_cases h4 : n ≤ 4
    · rw [growsP_le' h4]; omega
    · have := growsP_le_two h8 hsz n 4 (by omega) (by omega); rw [Nat.mul_comm sz 4] at this; omega

/-- **One clone** of a monomial at most `D` long costs at most `8 D + 16`. -/
theorem bufCost_le {l D : Nat} (h : l ≤ D) : bufCost 8 l ≤ 8 * D + 16 := by
  unfold bufCost alignSize alignUp minSize; split <;> omega

private theorem sum_bufCost_le {D : Nat} :
    ∀ ts : List (List Nat × LeanVM.Parameters.E), (∀ t ∈ ts, t.1.length ≤ D) →
      (ts.map fun t => bufCost 8 t.1.length).sum ≤ ts.length * (8 * D + 16)
  | [], _ => by simp
  | t :: ts, hD => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := bufCost_le (hD t (by simp))
    have h2 := sum_bufCost_le ts (fun u hu => hD u (by simp [hu]))
    rw [Nat.succ_mul]; omega

/-- **The clones** of `g`'s monomials, each at most `D` long, cost at most `|g| (8 D + 16)`. -/
theorem monoCost_le {g : Form} {D : Nat} (hD : ∀ t ∈ g.terms, t.1.length ≤ D) :
    monoCost g ≤ g.terms.length * (8 * D + 16) :=
  sum_bufCost_le g.terms hD

/-- **`add_scaled`'s peak over atoms**: `f` of at most `F` terms, `g` of at most `O`, every monomial of `g` at most
`D` long, at any capacity. -/
theorem addScaledP_le_of {f g : Form} {cap F O D : Nat} (hF : f.terms.length ≤ F) (hO : g.terms.length ≤ O)
    (hD : ∀ t ∈ g.terms, t.1.length ≤ D) : addScaledP f g cap ≤ 160 * (F + O) + 160 + O * (8 * D + 16) := by
  unfold addScaledP
  have h1 : growsP GenF.Layouts.VecUsizeE.byteSize cap (f.terms.length + g.terms.length) ≤
      4 * (40 * (f.terms.length + g.terms.length)) + 4 * 40 :=
    growsP_le (by decide) (by decide) cap _
  have h2 := monoCost_le hD
  have h3 : g.terms.length * (8 * D + 16) ≤ O * (8 * D + 16) := Nat.mul_le_mul_right _ hO
  omega

/-- **`AddScaledC`'s peak at the allowance** (`waves.md` section 6): in the side loop of `verify_bus_balance`,
`self` holds at most 258 terms (a side's block-form terms, `LayoutOkI`), `other` at most 81 (one block's form), and
every monomial of `other` is at most 2 long (the forms are of degree at most 2); `self`'s capacity `cap` is free,
since the chain only shortens as it grows. -/
theorem addScaledP_le {f g : Form} (cap : Nat) (hF : f.terms.length ≤ 258) (hO : g.terms.length ≤ 81)
    (hD : ∀ t ∈ g.terms, t.1.length ≤ 2) : addScaledP f g cap ≤ asAllow := by
  have := addScaledP_le_of (cap := cap) hF hO hD
  unfold asAllow; omega

/--
info: 'Rv64mc.ProofF.Layout.AddScaledBudget.addScaledP_le' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms addScaledP_le

end Rv64mc.ProofF.Layout.AddScaledBudget
