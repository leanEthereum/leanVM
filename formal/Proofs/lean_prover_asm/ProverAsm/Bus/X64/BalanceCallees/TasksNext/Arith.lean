module

public import Elf.X64.Sym.Lemmas
public import ProverAsm.Model.Bus.Leaves.Arith
import all Init.Data.Nat.Power2.Basic
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.Lemmas

/-!
# `FlatMap<…build_leaves…>::next`: a group's rows and steps

The machine code computes a group's task rows `(TASK_LEAVES / n).next_power_of_two().clamp(16, 2^κ)` with a
16-bit `div`, `lzcnt` and shifts, and the group's step count `⌈2^κ / rows⌉` with `tzcnt`, a shift and `bt`. The
operations' values (`BinOp.apply`, `UnOp.apply`, `CmpOp.apply`) on the literals they see, and the model's
`taskRows` (`Model.Bus.Leaves`) they compute:

- `npot_bv`: `(!0 >> lzcnt(q - 1)) + 1` is `q.nextPowerOfTwo` for `2 ≤ q ≤ 2^62`;
- `rows_eq`: the clamp of that is `taskRows`, a power of two from `16` to `2^κ`;
- `shl_one`, `ctz_pow`, `shr_pow`, `bit_pred`: `1 << κ`, `tzcnt(2^ρ)`, `2^κ >> ρ` and bit `κ` of `2^ρ - 1`.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.TasksNext

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Bus.Leaves Nat

/-! ## `next_power_of_two` -/

theorem npot_go {n e : Nat} (h1 : n ≤ 2 ^ e) (h2 : 2 ^ e < 2 * n) :
    ∀ j i (hi : 2 ^ i > 0), i + j = e → nextPowerOfTwo.go n (2 ^ i) hi = 2 ^ e := by
  intro j
  induction j with
  | zero =>
    intro i hi he
    rw [Nat.add_zero] at he
    subst he
    rw [nextPowerOfTwo.go]
    split
    · omega
    · rfl
  | succ j ih =>
    intro i hi he
    have h2i : 2 ^ i * 2 ≤ 2 ^ e := by
      rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [nextPowerOfTwo.go]
    split
    · exact ih (i + 1) (Nat.two_pow_pos _) (by omega)
    · omega

@[expose] public section

/-- **`next_power_of_two`**: the power of two `2^e` with `n ≤ 2^e < 2n`. -/
theorem npot_eq {n e : Nat} (h1 : n ≤ 2 ^ e) (h2 : 2 ^ e < 2 * n) : n.nextPowerOfTwo = 2 ^ e :=
  npot_go h1 h2 e 0 (by decide) (by omega)

/-- `next_power_of_two` of `q ≥ 2`: at least `q`, below `2q`. -/
theorem npot_lt {q : Nat} (h : 2 ≤ q) : q ≤ q.nextPowerOfTwo ∧ q.nextPowerOfTwo < 2 * q := by
  have h1 := Nat.lt_log2_self (n := q - 1)
  have h2 := Nat.log2_self_le (n := q - 1) (by omega)
  rw [npot_eq (e := (q - 1).log2 + 1) (by omega) (by rw [Nat.pow_succ]; omega)]
  omega

/-! ## The operations on literals -/

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ult_apply {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, ofNat_toNat_lt ha, ofNat_toNat_lt hb]

theorem eq_apply {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, ofNat_toNat_lt ha,
    ofNat_toNat_lt hb]

theorem sub_apply {a b : Nat} (ha : a < 2 ^ 64) (hb : b ≤ a) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, ofNat_toNat_lt ha, ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)]
  simp only [Width.bits]
  omega

theorem add_apply (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

/-- Adding `!0` subtracts one. -/
theorem add_ones_apply {a : Nat} (ha : a < 2 ^ 64) (h1 : 1 ≤ a) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 18446744073709551615) =
      BitVec.ofNat 64 (a - 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, ofNat_toNat_lt ha, ofNat_toNat_lt (by decide), ofNat_toNat_lt (by omega)]
  simp only [Width.bits]
  omega

/-- The shifts of `!0` by `1 ..= 63`, plus one. -/
theorem ones_shr_table : ∀ c : Fin 64, 1 ≤ c.val →
    BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 c.val))
      (BitVec.ofNat 64 1) = BitVec.ofNat 64 (2 ^ (64 - c.val)) := by
  heavy_decide

theorem ones_shr {c : Nat} (hc : c < 64) (h1 : 1 ≤ c) :
    BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 c))
      (BitVec.ofNat 64 1) = BitVec.ofNat 64 (2 ^ (64 - c)) :=
  ones_shr_table ⟨c, hc⟩ h1

/-- **`(!0 >> lzcnt(q - 1)) + 1` is `q.nextPowerOfTwo`**. -/
theorem npot_bv {q : Nat} (h2 : 2 ≤ q) (h62 : q ≤ 2 ^ 62) :
    BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615)
      (UnOp.apply .clz .W64 (BitVec.ofNat 64 (q - 1)))) (BitVec.ofNat 64 1) =
      BitVec.ofNat 64 q.nextPowerOfTwo := by
  have hy : (BitVec.ofNat 64 (q - 1)).toNat = q - 1 := ofNat_toNat_lt (by omega)
  have hne : BitVec.ofNat 64 (q - 1) ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [hy] at this; simp at this; omega
  have hlo := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hne
  have hhi := BitVec.toNat_lt_two_pow_sub_clz (x := BitVec.ofNat 64 (q - 1))
  rw [hy] at hlo hhi
  generalize hc : (BitVec.ofNat 64 (q - 1)).clz = c at hlo hhi
  have hc64 : c.toNat < 64 := by
    rcases Nat.lt_or_ge c.toNat 64 with h | h
    · exact h
    · rw [show 64 - c.toNat = 0 by omega] at hhi; simp at hhi; omega
  have hc1 : 1 ≤ c.toNat := by
    rcases Nat.lt_or_ge c.toNat 1 with h | h
    · rw [show 64 - 1 - c.toNat = 63 by omega] at hlo
      have : (2 : Nat) ^ 62 < 2 ^ 63 := by decide
      omega
    · exact h
  have hcv : c = BitVec.ofNat 64 c.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [UnOp.apply, low_W64, ext_W64]
  rw [hc, hcv, ones_shr hc64 hc1]
  congr 1
  symm
  apply npot_eq
  · omega
  · have : 2 ^ (64 - c.toNat) = 2 * 2 ^ (64 - 1 - c.toNat) := by
      rw [← Nat.pow_succ']; congr 1; omega
    omega

/-- `κ & 63` of a `κ` below 64, at 32 bits. -/
theorem and63_table : ∀ κ : Fin 64,
    BinOp.apply .and .W32 (BitVec.ofNat 64 κ.val) (BitVec.ofNat 64 63) = BitVec.ofNat 64 κ.val := by
  heavy_decide

/-- `1 << κ`. -/
theorem shl_one_table : ∀ κ : Fin 64,
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 κ.val) = BitVec.ofNat 64 (2 ^ κ.val) := by
  heavy_decide

/-- `tzcnt(2^ρ)`. -/
theorem ctz_table : ∀ ρ : Fin 64,
    UnOp.apply .ctz .W64 (BitVec.ofNat 64 (2 ^ ρ.val)) = BitVec.ofNat 64 ρ.val := by
  heavy_decide

theorem and63 {κ : Nat} (h : κ < 64) :
    BinOp.apply .and .W32 (BitVec.ofNat 64 κ) (BitVec.ofNat 64 63) = BitVec.ofNat 64 κ :=
  and63_table ⟨κ, h⟩

theorem shl_one {κ : Nat} (h : κ < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 κ) = BitVec.ofNat 64 (2 ^ κ) :=
  shl_one_table ⟨κ, h⟩

theorem ctz_pow {ρ : Nat} (h : ρ < 64) :
    UnOp.apply .ctz .W64 (BitVec.ofNat 64 (2 ^ ρ)) = BitVec.ofNat 64 ρ :=
  ctz_table ⟨ρ, h⟩

/-- `2^κ >> ρ`. -/
theorem shr_pow {κ ρ : Nat} (hκ : κ < 64) (h : ρ ≤ κ) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ κ)) (BitVec.ofNat 64 ρ) = BitVec.ofNat 64 (2 ^ (κ - ρ)) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 ρ) = ρ := by
    unfold shiftCount shiftMask
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  have hp : 2 ^ κ < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hκ
  have hp' : 2 ^ (κ - ρ) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, ofNat_toNat_lt hp, ofNat_toNat_lt hp', Nat.shiftRight_eq_div_pow,
    Nat.pow_div h (by decide)]

/-- Bit `κ` of `2^ρ - 1` is clear for `ρ ≤ κ`. -/
theorem bit_pred {κ ρ : Nat} (hκ : κ < 64) (h : ρ ≤ κ) :
    CmpOp.apply .bit .W64 (BitVec.ofNat 64 (2 ^ ρ - 1)) (BitVec.ofNat 64 κ) = false := by
  have hp : 2 ^ ρ - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show ρ ≤ 64 by omega); omega
  simp only [CmpOp.apply, low_W64, ofNat_toNat_lt (show κ < 2 ^ 64 by omega), Width.bits,
    Nat.mod_eq_of_lt hκ, BitVec.getLsbD, ofNat_toNat_lt hp, Nat.testBit_two_pow_sub_one]
  simp; omega

/-! ## The rows and the steps -/

/-- A group's rows by the code: `p` the power of two, `16` below sixteen, else at most `2^κ`. -/
theorem rows_nat {p h : Nat} (hh : 16 ≤ h) :
    (if ¬p < 16 then (if p < h then p else h) else 16) = min (max p 16) h := by
  split <;> (try split) <;> omega

/-- The model's rows for a group of `n` blocks, `1 ≤ n ≤ 16384`: the clamp of the power of two of `32768 / n`. -/
theorem taskRows_div {n κ : Nat} : taskRows n κ = min (max (32768 / n).nextPowerOfTwo 16) (2 ^ κ) := rfl

/-- The model's rows for a group of more than `16384` blocks: sixteen. -/
theorem taskRows_big {n κ : Nat} (hn : 16384 < n) (hκ : 4 ≤ κ) : taskRows n κ = 16 := by
  have h16 : 16 ≤ 2 ^ κ := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hκ; simpa using this
  unfold taskRows
  rcases Nat.lt_or_ge n 32769 with h | h
  · rw [show taskLeaves / n = 1 by show 32768 / n = 1; exact Nat.div_eq_of_lt_le (by omega) (by omega)]
    rw [show Nat.nextPowerOfTwo 1 = 1 from npot_eq (e := 0) (by decide) (by decide)]; omega
  · rw [show taskLeaves / n = 0 by show 32768 / n = 0; exact Nat.div_eq_of_lt (by omega)]
    rw [show Nat.nextPowerOfTwo 0 = 1 by
      show nextPowerOfTwo.go 0 1 _ = 1; rw [nextPowerOfTwo.go]; rfl]; omega

end

end ProverAsm.Bus.X64.BalanceCallees.TasksNext
