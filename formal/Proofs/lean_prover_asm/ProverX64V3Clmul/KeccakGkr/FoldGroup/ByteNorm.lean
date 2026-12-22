module

public import Elf.X64.Sym

/-!
# Bytes of a symbolic value

A byte shuffle's lanes, as the executor builds them (`VPUNPCKL*`, `VPUNPCKH*` of bytes, words,
dwords and qwords), are `or`s of bytes of other lanes shifted into place; after a few stages a
lane's value is a deep term whose bytes are all bytes of the loaded words. `bnorm x t` finds byte
`t` of `x`'s value without evaluating: a constant, or byte `b` of the 8-byte load at offset `o` of
region `r` (`BRef`). `bnorm_sound`: when it succeeds, it is byte `t` of the value.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- Byte `t` of `x`, as a number. -/
def byteN (x : Nat) (t : Nat) : Nat := x / 2 ^ (8 * t) % 256

/-- A byte found: a constant, or byte `b` of the 8-byte load at offset `o` of region `r`. -/
inductive BRef where
  | const (c : Nat)
  | ld (r o b : Nat)
  deriving DecidableEq, Repr

/-- The byte's value. -/
def BRef.val [Kraken.Labels] (env : Env) : BRef → Nat
  | .const c => c
  | .ld r o b => byteN (env.load r o 8).toNat b

/-- An `or` of two bytes, one of them zero. -/
def BRef.or : BRef → BRef → Option BRef
  | .const 0, y => some y
  | x, .const 0 => some x
  | .const a, .const b => some (.const (a ||| b))
  | _, _ => none

/-- **Byte `t` of `x`** (`t < 8`), if its form shows it. -/
def bnorm : Sym → Nat → Option BRef
  | .lit c, t => some (.const (byteN c t))
  | .load r o n, t => if n = 8 then some (.ld r o t) else none
  | .un op w y, t =>
    match op, w with
    | .bytes k n, _ =>
      if n = 1 then (if t = 0 then (if k < 8 then bnorm y k else none) else some (.const 0)) else none
    | .trunc, .W32 => if t < 4 then bnorm y t else some (.const 0)
    | _, _ => none
  | .bin op w a b, t =>
    match op, w, b with
    | .or, .W64, _ =>
      match bnorm a t, bnorm b t with
      | some x, some y => x.or y
      | _, _ => none
    | .shl, .W64, .lit c =>
      if c % 8 = 0 ∧ c < 64 then (if t < c / 8 then some (.const 0) else bnorm a (t - c / 8))
      else none
    | .shr, .W64, .lit c =>
      if c % 8 = 0 ∧ c < 64 then (if t + c / 8 < 8 then bnorm a (t + c / 8) else some (.const 0))
      else none
    | _, _, _ => none
  | _, _ => none

end

public section

/-! ## Bytes of numbers -/

theorem byteN_lt (x t : Nat) : byteN x t < 256 := Nat.mod_lt _ (by decide)

theorem testBit_byteN (x t i : Nat) :
    (byteN x t).testBit i = (decide (i < 8) && x.testBit (8 * t + i)) := by
  unfold byteN
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.add_comm]

theorem byteN_or (x y t : Nat) : byteN (x ||| y) t = byteN x t ||| byteN y t := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_byteN, Nat.testBit_or]
  cases decide (i < 8) <;> simp

theorem byteN_mod64 (x t : Nat) (ht : t < 8) : byteN (x % 2 ^ 64) t = byteN x t := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_byteN, Nat.testBit_mod_two_pow]
  by_cases hi : i < 8
  · simp [hi, show 8 * t + i < 64 by omega]
  · simp [hi]

theorem byteN_small {x : Nat} (hx : x < 256) {t : Nat} (ht : 0 < t) : byteN x t = 0 := by
  unfold byteN
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (by
    calc 256 = 2 ^ 8 := rfl
      _ ≤ 2 ^ (8 * t) := Nat.pow_le_pow_right (by decide) (by omega)))]

theorem byteN_zero_of_lt {x : Nat} (hx : x < 256) : byteN x 0 = x := by
  simp [byteN, Nat.mod_eq_of_lt hx]

theorem byteN_mod32 (x t : Nat) : byteN (x % 2 ^ 32) t = if t < 4 then byteN x t else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_byteN, Nat.testBit_mod_two_pow]
  by_cases ht : t < 4
  · rw [ite_eq_left ht, testBit_byteN]
    by_cases hi : i < 8
    · simp [hi, show 8 * t + i < 32 by omega]
    · simp [hi]
  · rw [ite_eq_right ht, Nat.zero_testBit]
    by_cases hi : i < 8
    · simp [hi, show ¬ 8 * t + i < 32 by omega]
    · simp [hi]

theorem byteN_shl (x m t : Nat) (ht : t < 8) :
    byteN (x * 2 ^ (8 * m) % 2 ^ 64) t = if t < m then 0 else byteN x (t - m) := by
  rw [byteN_mod64 _ _ ht]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_byteN, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases htm : t < m
  · rw [ite_eq_left htm, Nat.zero_testBit]
    by_cases hi : i < 8
    · simp [hi, show ¬ 8 * m ≤ 8 * t + i by omega]
    · simp [hi]
  · rw [ite_eq_right htm, testBit_byteN]
    by_cases hi : i < 8
    · simp [hi, show 8 * m ≤ 8 * t + i by omega, show 8 * t + i - 8 * m = 8 * (t - m) + i by omega]
    · simp [hi]

theorem byteN_shr (x m t : Nat) : byteN (x / 2 ^ (8 * m)) t = byteN x (t + m) := by
  unfold byteN
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 3
  omega

theorem byteN_high {x : Nat} (hx : x < 2 ^ 64) {t : Nat} (ht : 8 ≤ t) : byteN x t = 0 := by
  unfold byteN
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]

/-! ## Soundness -/

theorem shiftCount_lit {c : Nat} (hc : c < 64) : shiftCount .W64 (BitVec.ofNat 64 c) = c := by
  simp only [shiftCount, shiftMask, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

variable [Kraken.Labels] (env : Env)

theorem BRef.or_val {x y z : BRef} (h : x.or y = some z) (a b : Nat) (ha : x.val env = a)
    (hb : y.val env = b) : z.val env = a ||| b := by
  unfold BRef.or at h
  split at h
  · cases h; simp only [BRef.val] at ha; subst ha; simp [hb]
  · cases h; simp only [BRef.val] at hb; subst hb; simp [ha]
  · cases h; simp only [BRef.val] at ha hb ⊢; rw [ha, hb]
  · exact absurd h (by simp)

/-- **`bnorm` is byte `t` of the value.** -/
theorem bnorm_sound : ∀ (x : Sym) (t : Nat) (r : BRef), t < 8 → bnorm x t = some r →
    r.val env = byteN (x.eval env).toNat t
  | .lit c, t, r, ht, h => by
    simp only [bnorm, Option.some.injEq] at h
    subst h
    simp only [BRef.val, Sym.eval, BitVec.toNat_ofNat]
    rw [byteN_mod64 _ _ ht]
  | .load r' o n, t, r, ht, h => by
    simp only [bnorm] at h
    by_cases hn : n = 8
    · subst hn
      rw [ite_eq_left rfl, Option.some.injEq] at h
      subst h
      rfl
    · rw [ite_eq_right hn] at h
      exact absurd h (by simp)
  | .un op w y, t, r, ht, h => by
    simp only [bnorm] at h
    split at h
    · rename_i k n
      by_cases hn : n = 1
      · subst hn
        rw [ite_eq_left rfl] at h
        simp only [Sym.eval, UnOp.apply, Sym.bytesOf, BitVec.toNat_ofNat]
        have hlt : (y.eval env).toNat / 2 ^ (8 * k) % 2 ^ (8 * 1) < 256 :=
          Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
        rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (by decide))]
        by_cases h0 : t = 0
        · subst h0
          rw [ite_eq_left rfl] at h
          by_cases hk : k < 8
          · rw [ite_eq_left hk] at h
            rw [bnorm_sound y k r hk h, byteN_zero_of_lt hlt]
            rfl
          · rw [ite_eq_right hk] at h
            exact absurd h (by simp)
        · rw [ite_eq_right h0, Option.some.injEq] at h
          subst h
          simp only [BRef.val]
          rw [byteN_small hlt (by omega)]
      · rw [ite_eq_right hn] at h
        exact absurd h (by simp)
    · simp only [Sym.eval, UnOp.apply, ext, low, BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)),
        show Width.bits .W32 = 32 from rfl, byteN_mod32]
      by_cases h4 : t < 4
      · rw [ite_eq_left h4] at h ⊢
        exact bnorm_sound y t r ht h
      · rw [ite_eq_right h4, Option.some.injEq] at h
        rw [ite_eq_right h4]
        subst h
        rfl
    · exact absurd h (by simp)
  | .bin op w a b, t, r, ht, h => by
    simp only [bnorm] at h
    split at h
    · split at h
      · rename_i x y hx hy
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_or]
        rw [byteN_or]
        exact BRef.or_val env h _ _ (bnorm_sound a t x ht hx) (bnorm_sound b t y ht hy)
      · exact absurd h (by simp)
    · rename_i c
      by_cases hc : c % 8 = 0 ∧ c < 64
      · rw [ite_eq_left hc] at h
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [BitVec.toNat_shiftLeft, shiftCount_lit hc.2, Nat.shiftLeft_eq,
          show c = 8 * (c / 8) by omega, byteN_shl _ _ _ ht]
        by_cases hlt : t < c / 8
        · rw [ite_eq_left hlt, Option.some.injEq] at h
          rw [ite_eq_left hlt]
          subst h
          rfl
        · rw [ite_eq_right hlt] at h
          rw [ite_eq_right hlt]
          exact bnorm_sound a (t - c / 8) r (by omega) h
      · rw [ite_eq_right hc] at h
        exact absurd h (by simp)
    · rename_i c
      by_cases hc : c % 8 = 0 ∧ c < 64
      · rw [ite_eq_left hc] at h
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [shiftCount_lit hc.2, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          show c = 8 * (c / 8) by omega, byteN_shr]
        by_cases hlt : t + c / 8 < 8
        · rw [ite_eq_left hlt] at h
          exact bnorm_sound a (t + c / 8) r hlt h
        · rw [ite_eq_right hlt, Option.some.injEq] at h
          subst h
          rw [byteN_high (a.eval env).isLt (by omega)]
          rfl
      · rw [ite_eq_right hc] at h
        exact absurd h (by simp)
    · exact absurd h (by simp)
  | .reg _, _, _, _, h => by simp [bnorm] at h
  | .var _, _, _, _, h => by simp [bnorm] at h
  | .ptr _ _, _, _, _, h => by simp [bnorm] at h
  | .label _, _, _, _, h => by simp [bnorm] at h
  | .loadx _ _ _ _, _, _, _, h => by simp [bnorm] at h
  | .retAddr, _, _, _, h => by simp [bnorm] at h
  | .vreg _ _, _, _, _, h => by simp [bnorm] at h
  | .tern _ _ _ _ _, _, _, _, h => by simp [bnorm] at h
  | .ite _ _ _, _, _, _, h => by simp [bnorm] at h

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
