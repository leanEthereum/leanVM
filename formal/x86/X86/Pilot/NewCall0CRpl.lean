module

public import X86.Pilot.NewCall0CTr

/-!
# `New_call`: the replay's size checks

`popcnt(x) = 1` exactly when `x` is a power of two (`pow2_of_pop`, `pop_of_pow2`), `tzcnt(2 ^ j) = j` (`tz2`). The
replay fails on a rate outside 1 to 4 (`rpl_rate`) or when `sizes` fails (`rpl_sizes`): the bytecode length not a
power of two, `log_memory` outside 1 to 30, a row count above `2 ^ 30`, `log_bytecode` outside 4 to 34 (`sizes_pow`,
`sizes_lm`, `sizes_rows`, `sizes_lb`).
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Model.Sponge X86.Pilot.NewCall0CModel

@[expose] public section

/-! ## Population count -/

/-- The population count's recursion: at most `n`, zero only with no bit set below `n`, one only with exactly one
(the low `n` bits a power of two). -/
theorem cpop_low (x : BitVec 64) : ∀ n, x.cpopNatRec n 0 ≤ n ∧ (x.cpopNatRec n 0 = 0 → x.toNat % 2 ^ n = 0) ∧
    (x.cpopNatRec n 0 = 1 → ∃ k < n, x.toNat % 2 ^ n = 2 ^ k)
  | 0 => ⟨Nat.le_refl 0, fun _ => by rw [Nat.pow_zero, Nat.mod_one], fun h => by
      rw [BitVec.cpopNatRec_zero_self] at h
      exact absurd h (by decide)⟩
  | n + 1 => by
    obtain ⟨ih0, ih1, ih2⟩ := cpop_low x n
    have e : x.cpopNatRec (n + 1) 0 = x.cpopNatRec n 0 + (x.toNat.testBit n).toNat := by
      rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, Nat.zero_add]
      rfl
    have hm : x.toNat % 2 ^ (n + 1) = x.toNat % 2 ^ n + 2 ^ n * (x.toNat.testBit n).toNat := by
      rw [Nat.mod_pow_succ, Nat.toNat_testBit]
    have hb := Bool.toNat_le (x.toNat.testBit n)
    rw [e, hm]
    refine ⟨by omega, fun h => ?_, fun h => ?_⟩
    · rw [ih1 (by omega), show (x.toNat.testBit n).toNat = 0 by omega, Nat.mul_zero]
    · by_cases hb1 : (x.toNat.testBit n).toNat = 0
      · obtain ⟨k, hk, hk'⟩ := ih2 (by omega)
        exact ⟨k, by omega, by rw [hk', hb1, Nat.mul_zero, Nat.add_zero]⟩
      · refine ⟨n, by omega, ?_⟩
        rw [ih1 (by omega), show (x.toNat.testBit n).toNat = 1 by omega, Nat.mul_one, Nat.zero_add]

theorem pop_eq (x : BitVec 64) : UnOp.apply .popcnt .W64 x = BitVec.ofNat 64 (x.cpopNatRec 64 0) := by
  simp only [UnOp.apply, low_W64, ext_W64]
  rfl

theorem cmp1 : ∀ c < 65, CmpOp.apply .eq .W32 (BitVec.ofNat 64 c) (BitVec.ofNat 64 1) = true → c = 1 := by
  decide +kernel

/-- `popcnt(2 ^ j) = 1`. -/
theorem pop2 : ∀ j < 64, CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (BitVec.ofNat 64 (2 ^ j)))
    (BitVec.ofNat 64 1) = true := by decide +kernel

/-- `tzcnt(2 ^ j) = j`. -/
theorem tz2 : ∀ j < 64, UnOp.apply .tzcnt .W64 (BitVec.ofNat 64 (2 ^ j)) = BitVec.ofNat 64 j := by decide +kernel

/-- **`popcnt(x) = 1`**: `x` a power of two. -/
theorem pow2_of_pop {x : BitVec 64}
    (h : CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 x) (BitVec.ofNat 64 1) = true) :
    ∃ k < 64, x.toNat = 2 ^ k := by
  obtain ⟨hle, -, h1⟩ := cpop_low x 64
  rw [pop_eq] at h
  obtain ⟨k, hk, e⟩ := h1 (cmp1 _ (by omega) h)
  exact ⟨k, hk, by rw [← e, Nat.mod_eq_of_lt x.isLt]⟩

/-- **A power of two**: `popcnt(x) = 1`. -/
theorem pop_of_pow2 {x : BitVec 64} {k : Nat} (hk : k < 64) (e : x.toNat = 2 ^ k) :
    CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 x) (BitVec.ofNat 64 1) = true := by
  have hx : x = BitVec.ofNat 64 (2 ^ k) := BitVec.eq_of_toNat_eq (by
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (e ▸ x.isLt)])
  rw [hx]
  exact pop2 k hk

/-- A power of two as `sizes` tests it: `2 ^ log2 v`. -/
theorem pow2_iff {x : BitVec 64} :
    (x.toNat ≠ 0 ∧ 2 ^ Nat.log2 x.toNat = x.toNat) ↔ ∃ k < 64, x.toNat = 2 ^ k := by
  constructor
  · intro ⟨h0, h⟩
    refine ⟨Nat.log2 x.toNat, ?_, h.symm⟩
    have := x.isLt
    rw [← h] at this
    exact (Nat.pow_lt_pow_iff_right (by decide)).mp this
  · intro ⟨k, _, e⟩
    rw [e, Nat.log2_two_pow]
    exact ⟨Nat.ne_of_gt (Nat.two_pow_pos k), rfl⟩

/-! ## `sizes` -/

theorem sizes_pow {bl lm : Nat} {rows : List Nat} (h : ¬(bl ≠ 0 ∧ 2 ^ Nat.log2 bl = bl)) :
    sizes bl lm rows = none := by
  simp only [sizes, h, not_false_eq_true, ↓reduceIte]

theorem sizes_rng {bl lm : Nat} {rows : List Nat} (hp : bl ≠ 0 ∧ 2 ^ Nat.log2 bl = bl)
    (h : ¬(1 ≤ lm ∧ lm ≤ 30 ∧ rows.all (· ≤ 2 ^ 30) = true ∧ 4 ≤ Nat.log2 bl ∧ Nat.log2 bl ≤ 34)) :
    sizes bl lm rows = none := by
  simp only [sizes, eq_true hp, not_true_eq_false, ↓reduceIte, h, not_false_eq_true]

theorem sizes_lm {bl lm : Nat} {rows : List Nat} (hp : bl ≠ 0 ∧ 2 ^ Nat.log2 bl = bl) (h : ¬(1 ≤ lm ∧ lm ≤ 30)) :
    sizes bl lm rows = none :=
  sizes_rng hp fun h' => h ⟨h'.1, h'.2.1⟩

theorem sizes_rows {bl lm : Nat} {rows : List Nat} (hp : bl ≠ 0 ∧ 2 ^ Nat.log2 bl = bl)
    (h : ¬rows.all (· ≤ 2 ^ 30) = true) : sizes bl lm rows = none :=
  sizes_rng hp fun h' => h h'.2.2.1

theorem sizes_lb {bl lm : Nat} {rows : List Nat} (hp : bl ≠ 0 ∧ 2 ^ Nat.log2 bl = bl)
    (h : ¬(4 ≤ Nat.log2 bl ∧ Nat.log2 bl ≤ 34)) : sizes bl lm rows = none :=
  sizes_rng hp fun h' => h h'.2.2.2

/-! ## The replay -/

section
variable [XHostV]

/-- **A rate outside 1 to 4**: the replay fails. -/
theorem rpl_rate {P : CP} {s : Sponge} (hL : 8 ≤ P.z.L) (hz : ∀ k < 8, RVKc.c1 P.z k = 0)
    (h : ¬(1 ≤ annLo P.z 7 ∧ annLo P.z 7 ≤ 4)) : rpl P s = none := by
  have e : nsN P.z 8 (s, 0, 0) = some (SkipScalars.absN P.z.d P.z.b s 0 8, 8, 0) :=
    nsN_absN P.z s 0 8 0 (by omega)
  have hz' : ∀ k ∈ List.range 8, RVKc.c1 P.z k = 0 := fun k hk => hz k (List.mem_range.mp hk)
  unfold rpl
  rw [e]
  simp only [Option.bind_eq_bind, Option.bind_some, eq_true hz', not_true_eq_false, ↓reduceIte, h,
    not_false_eq_true]

/-- **`sizes` fails**: the replay fails. -/
theorem rpl_sizes {P : CP} {s : Sponge} (hL : 8 ≤ P.z.L) (hz : ∀ k < 8, RVKc.c1 P.z k = 0)
    (hr : 1 ≤ annLo P.z 7 ∧ annLo P.z 7 ≤ 4)
    (h : sizes P.bl (annLo P.z 0) ((List.range 6).map fun k => annLo P.z (k + 1)) = none) : rpl P s = none := by
  have e : nsN P.z 8 (s, 0, 0) = some (SkipScalars.absN P.z.d P.z.b s 0 8, 8, 0) :=
    nsN_absN P.z s 0 8 0 (by omega)
  have hz' : ∀ k ∈ List.range 8, RVKc.c1 P.z k = 0 := fun k hk => hz k (List.mem_range.mp hk)
  unfold rpl
  rw [e]
  simp only [Option.bind_eq_bind, Option.bind_some, eq_true hz', eq_true hr, not_true_eq_false, ↓reduceIte, h,
    Option.bind_none]

end

end

end X86.Pilot.NewCall0CCuts
