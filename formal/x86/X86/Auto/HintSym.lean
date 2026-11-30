module

public import X86.Auto.BytesOp

/-!
# `Reader::hint`: the symbolic forms its leaves store

`dE x`: the compiler's normalization of a `BitsDest` flag (`dest(a, b)?`: `0`, `1` stay, any other value becomes `2`,
the `None` marker). `dE_eval`, `fl_eval`, the lanes of a packed pair (`x | y << 32`).
-/

namespace X86.Auto.Hint

open X86 X86.Sym X86.Cfg X86.Auto.BytesOp

@[expose] public section

/-- The record's `u32` at byte `o`, symbolic. -/
def ld (o : Nat) : Sym := .load 3 o 4

/-- The flag `x` normalized: `x` if below 2, else `2`. -/
def dE (x : Sym) : Sym :=
  .ite (.cmp .eq .W32 (.bin .and .W32 x x) (.lit 0)) x
    (.bin .add .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W32 x (.lit 1))) (.lit 1) (.lit 0))) (.lit 1))

/-- `x == 1` as a byte, zero-extended. -/
def fl (x : Sym) : Sym := .un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .eq .W32 x (.lit 1)) (.lit 1) (.lit 0)))

/-- A packed pair: the flag `x` normalized, `y`. -/
def pk (x y : Sym) : Sym := .bin .or .W64 (.un .trunc .W32 (dE x)) (.bin .shl .W64 y (.lit 32))

/-- A packed pair of loads: `x | y << 32`. -/
def pl (x y : Sym) : Sym := .bin .or .W64 x (.bin .shl .W64 y (.lit 32))

section
variable [Labels] {env : Env}

theorem dE_eval {x : Sym} {n : Nat} (hx : x.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    (dE x).eval env = BitVec.ofNat 64 (if n < 2 then n else 2) := by
  unfold dE
  simp only [Sym.eval, hx, BinOp.apply, SBool.eval]
  rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | h2
  · decide +kernel
  · decide +kernel
  · have c1 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 n) 1#64 = false := by
      have := cmp32_eq (a := n) (b := 1) hn (by decide)
      rw [show (1#64) = BitVec.ofNat 64 1 from rfl, this]
      simp only [decide_eq_false_iff_not]
      omega
    have c0 : CmpOp.apply .eq .W32 (ext .W32 (low .W32 (BitVec.ofNat 64 n) &&& low .W32 (BitVec.ofNat 64 n))) 0#64 =
        false := by
      have := cmp32_eq (a := n) (b := 0) hn (by decide)
      rw [BitVec.and_self]
      have e : CmpOp.apply .eq .W32 (ext .W32 (low .W32 (BitVec.ofNat 64 n))) 0#64 =
          CmpOp.apply .eq .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 0) := by
        simp [CmpOp.apply, low, ext, Width.bits]
      rw [e, this]
      simp only [decide_eq_false_iff_not]
      omega
    rw [c0, c1]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, show ¬ n < 2 by omega]
    decide +kernel

theorem fl_eval {x : Sym} {n : Nat} (hx : x.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    (fl x).eval env = BitVec.ofNat 64 (if n = 1 then 1 else 0) := by
  unfold fl
  simp only [Sym.eval, hx, BinOp.apply, SBool.eval, UnOp.apply]
  by_cases h : n = 1
  · subst h
    decide +kernel
  · have := cmp32_eq (a := n) (b := 1) hn (by decide)
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, this]
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    decide +kernel

end

theorem testBit_hi {a : Nat} (ha : a < 2 ^ 32) {j : Nat} (hj : 32 ≤ j) : a.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hj))

theorem or_lane0 {a b : Nat} (ha : a < 2 ^ 32) : (a ||| (b <<< 32)) % 2 ^ 32 = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < 32
  · simp [hi, show ¬ 32 ≤ i by omega]
  · simp [hi, testBit_hi ha (show 32 ≤ i by omega)]

theorem or_lane1 {a b : Nat} (ha : a < 2 ^ 32) : (a ||| (b <<< 32)) / 2 ^ 32 % 2 ^ 32 = b % 2 ^ 32 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow]
  by_cases hi : i < 32
  · simp [hi, testBit_hi ha (show 32 ≤ i + 32 by omega)]
  · simp [hi]

section
variable [Labels] {env : Env}

theorem tr_dE {x : Sym} {n : Nat} (hx : x.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    (Sym.un .trunc .W32 (dE x)).eval env = BitVec.ofNat 64 (if n < 2 then n else 2) := by
  simp only [Sym.eval, dE_eval hx hn, UnOp.apply]
  have : (if n < 2 then n else 2) < 2 ^ 32 := by split <;> omega
  generalize (if n < 2 then n else 2) = k at this ⊢
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem pk_val {x y : Sym} {n m : Nat} (hx : x.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 32)
    (hy : y.eval env = BitVec.ofNat 64 m) :
    (pk x y).eval env = BitVec.ofNat 64 (if n < 2 then n else 2) ||| (BitVec.ofNat 64 m <<< 32) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  have t := tr_dE hx hn
  simp only [Sym.eval] at t
  simp only [pk, Sym.eval, t, BinOp.apply, hy, hs, low_W64, ext_W64]

omit [Labels] in
theorem pk_toNat {n m : Nat} (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) :
    (BitVec.ofNat 64 (if n < 2 then n else 2) ||| (BitVec.ofNat 64 m <<< 32)).toNat =
      (if n < 2 then n else 2) ||| (m <<< 32) := by
  have hl : (if n < 2 then n else 2) < 2 ^ 32 := by split <;> omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : (if n < 2 then n else 2) < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m < 2 ^ 64),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : m * 2 ^ 32 < 2 ^ 64), ← Nat.shiftLeft_eq]

theorem pk_lane0 {x y : Sym} {n m : Nat} (hx : x.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 32)
    (hy : y.eval env = BitVec.ofNat 64 m) (hm : m < 2 ^ 32) :
    (Sym.un (.bytes 0 4) .W64 (pk x y)).eval env = BitVec.ofNat 64 (if n < 2 then n else 2) := by
  have hl : (if n < 2 then n else 2) < 2 ^ 32 := by split <;> omega
  simp only [Sym.eval, pk_val hx hn hy, UnOp.apply, Sym.bytesOf, pk_toNat hn hm]
  congr 1
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, or_lane0 hl]

theorem pk_lane1 {x y : Sym} {n m : Nat} (hx : x.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 32)
    (hy : y.eval env = BitVec.ofNat 64 m) (hm : m < 2 ^ 32) :
    (Sym.un (.bytes 4 4) .W64 (pk x y)).eval env = BitVec.ofNat 64 m := by
  have hl : (if n < 2 then n else 2) < 2 ^ 32 := by split <;> omega
  simp only [Sym.eval, pk_val hx hn hy, UnOp.apply, Sym.bytesOf, pk_toNat hn hm]
  congr 1
  rw [show 8 * 4 = 32 from rfl, or_lane1 hl, Nat.mod_eq_of_lt hm]

omit [Labels] in
theorem pl_toNat {a m : Nat} (ha : a < 2 ^ 32) (hm : m < 2 ^ 32) :
    (BitVec.ofNat 64 a ||| (BitVec.ofNat 64 m <<< 32)).toNat = a ||| (m <<< 32) := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m < 2 ^ 64),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : m * 2 ^ 32 < 2 ^ 64), ← Nat.shiftLeft_eq]

theorem pl_val {x y : Sym} {a m : Nat} (hx : x.eval env = BitVec.ofNat 64 a) (hy : y.eval env = BitVec.ofNat 64 m) :
    (pl x y).eval env = BitVec.ofNat 64 a ||| (BitVec.ofNat 64 m <<< 32) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [pl, Sym.eval, hx, BinOp.apply, hy, hs, low_W64, ext_W64]

theorem pl_lane0 {x y : Sym} {a m : Nat} (hx : x.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 32)
    (hy : y.eval env = BitVec.ofNat 64 m) (hm : m < 2 ^ 32) :
    (Sym.un (.bytes 0 4) .W64 (pl x y)).eval env = BitVec.ofNat 64 a := by
  simp only [Sym.eval, pl_val hx hy, UnOp.apply, Sym.bytesOf, pl_toNat ha hm]
  congr 1
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, or_lane0 ha]

theorem pl_lane1 {x y : Sym} {a m : Nat} (hx : x.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 32)
    (hy : y.eval env = BitVec.ofNat 64 m) (hm : m < 2 ^ 32) :
    (Sym.un (.bytes 4 4) .W64 (pl x y)).eval env = BitVec.ofNat 64 m := by
  simp only [Sym.eval, pl_val hx hy, UnOp.apply, Sym.bytesOf, pl_toNat ha hm]
  congr 1
  rw [show 8 * 4 = 32 from rfl, or_lane1 ha, Nat.mod_eq_of_lt hm]

end

end

end X86.Auto.Hint
