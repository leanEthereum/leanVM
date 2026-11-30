module

public import X86.Sym.Basic

/-!
# `leanvm_fv_prove`'s guest: the instruction count's check

`Program::from_bytes` asks the instruction count `n` be a power of two at most `2 ^ 30` (`compiledOf`: `n ≠ 0`,
`n &&& (n - 1) = 0`, `n ≤ 2 ^ 30`); the binary tests `popcnt(n) = 1` and `n < 2 ^ 30 + 1` on the `u32` count.
`pop_iff`: the two agree below `2 ^ 32`.
-/

namespace X86.Pilot.FvPPop

@[expose] public section

/-- The set bits of `n`'s low `k` bits, the lowest first. -/
def popL : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => n % 2 + popL k (n / 2)

/-- The set bits of `n`'s low `k` bits, the highest first (`cpopNatRec`'s order). -/
def popT (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => popT n k + (n.testBit k).toNat

theorem popT_succ' (n k : Nat) : popT n (k + 1) = n % 2 + popT (n / 2) k := by
  induction k with
  | zero =>
    simp only [popT, Nat.testBit_zero, Nat.zero_add]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  | succ k ih =>
    rw [popT, ih, popT, Nat.testBit_succ]
    omega

theorem popT_eq (k n : Nat) : popT n k = popL k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [popT_succ', ih]; rfl

theorem cpop_eq {w : Nat} (x : BitVec w) (k : Nat) : x.cpopNatRec k 0 = popT x.toNat k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, ih, popT, Nat.zero_add]
    rfl

theorem popL_zero (k : Nat) : popL k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [popL, ih]

theorem popL_eq0 {k n : Nat} (h : popL k n = 0) (hn : n < 2 ^ k) : n = 0 := by
  induction k generalizing n with
  | zero => simp at hn; exact hn
  | succ k ih =>
    simp only [popL] at h
    have h2 : n / 2 = 0 := ih (by omega) (by rw [Nat.pow_succ] at hn; omega)
    omega

theorem popL_eq1 {k n : Nat} (h : popL k n = 1) (hn : n < 2 ^ k) : ∃ j < k, n = 2 ^ j := by
  induction k generalizing n with
  | zero => simp [popL] at h
  | succ k ih =>
    simp only [popL] at h
    have hk : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at hn; omega
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
    · obtain ⟨j, hj, he⟩ := ih (by omega) hk
      exact ⟨j + 1, by omega, by rw [Nat.pow_succ]; omega⟩
    · have := popL_eq0 (by omega) hk
      exact ⟨0, by omega, by omega⟩

theorem popL_pow {j k : Nat} (h : j < k) : popL k (2 ^ j) = 1 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    simp only [popL]
    cases j with
    | zero => simp [popL_zero]
    | succ j =>
      rw [Nat.pow_succ, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide), ih (by omega)]

/-- A nonzero `n` with `n &&& (n - 1) = 0` is a power of two. -/
theorem pow_of_and {n : Nat} (h0 : n ≠ 0) (h : n &&& (n - 1) = 0) : n = 2 ^ n.log2 := by
  have hl := Nat.log2_self_le h0
  have hu := Nat.lt_log2_self (n := n)
  refine Classical.byContradiction fun hne => ?_
  generalize hL : n.log2 = L at hl hu hne ⊢
  obtain ⟨r, hr⟩ : ∃ r, n = 2 ^ L + r := ⟨n - 2 ^ L, by omega⟩
  have hr' : r < 2 ^ L := by rw [Nat.pow_succ] at hu; omega
  have h1 : n.testBit L = true := by
    rw [hr, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr']; rfl
  have h2 : (n - 1).testBit L = true := by
    rw [show n - 1 = 2 ^ L + (r - 1) by omega, Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow (by omega)]; rfl
  have h3 := Nat.testBit_and n (n - 1) L
  rw [h, h1, h2, Nat.zero_testBit] at h3
  cases h3

/-- **The count's check**: below `2 ^ 32`, `popcnt(n) = 1` and `n < 2 ^ 30 + 1` is `compiledOf`'s test. -/
theorem pop_iff {n : Nat} (hn : n < 2 ^ 32) :
    ((BitVec.ofNat 32 n).cpop.toNat = 1 ∧ n < 2 ^ 30 + 1) ↔ (n ≠ 0 ∧ n &&& (n - 1) = 0 ∧ n ≤ 2 ^ 30) := by
  have ht : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  rw [BitVec.toNat_cpop, cpop_eq, ht, popT_eq]
  constructor
  · rintro ⟨hp, hle⟩
    obtain ⟨j, -, rfl⟩ := popL_eq1 hp hn
    refine ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos j), ?_, by omega⟩
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
  · rintro ⟨h0, ha, hle⟩
    have he := pow_of_and h0 ha
    have hj : n.log2 < 32 := (Nat.log2_lt h0).mpr hn
    refine ⟨?_, by omega⟩
    rw [he, popL_pow hj]

end

end X86.Pilot.FvPPop
