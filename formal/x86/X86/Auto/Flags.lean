module

public import X86.Auto.Kit

/-!
# Branch conditions on flags, normalized

A compiler tests a condition it computed into a flag byte (`setcc` into the low byte of a register, `or` of two such
bytes, `test`/`je` on the result) or a 64-bit compare pair (`ja` as "not below and not equal"). The executor keeps
these as `merge`/`ite`/`or` terms over `W8`; the lemmas here (the `auto_flags` simp set, run by `auto_vc`) turn them
into Booleans over the compared values and then into `toNat` facts for `omega`.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

section
variable [Labels]

theorem ev_ite (env : Env) (c : SBool) (a b : Sym) :
    (Sym.ite c a b).eval env = if c.eval env then a.eval env else b.eval env := rfl
theorem sev_and (env : Env) (a b : SBool) : (SBool.and a b).eval env = (a.eval env && b.eval env) := rfl
theorem sev_or (env : Env) (a b : SBool) : (SBool.or a b).eval env = (a.eval env || b.eval env) := rfl

end

theorem low8_ext8 (v : BitVec 8) : low .W8 (ext .W8 v) = v := by
  simp only [low, ext, Width.bits]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

/-- A flag byte merged into a register's low byte reads back as the flag. -/
theorem low8_merge (x y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 x y) = low .W8 y := Gf2.low8_replaceLow _ _

/-- `ite c 1 0`'s low byte. -/
theorem low8_ite (c : Bool) : low .W8 (if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
    if c then 1#8 else 0#8 := by
  cases c <;> rfl

/-- **`setcc; setcc; or; je`**: the `or` of two flag bytes is zero iff neither flag holds. -/
theorem setcc_or_zero (x y : BitVec 64) (c d : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x
      (if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 y
      (if d then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = (!c && !d) := by
  simp only [CmpOp.apply, BinOp.apply, low8_ext8, Gf2.low8_replaceLow, low8_ite]
  cases c <;> cases d <;> rfl

/-- **`setcc; test; je`**: a flag byte is zero iff the flag does not hold. -/
theorem setcc_zero (x : BitVec 64) (c : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 x (if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BitVec.ofNat 64 0) = !c := by
  simp only [CmpOp.apply, low8_merge, low8_ite]
  cases c <;> rfl

/-- The same with the flags as propositions (as `simp` leaves `if decide p = true`). -/
theorem setcc_or_zeroP (x y : BitVec 64) (p q : Prop) [Decidable p] [Decidable q] :
    CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x
      (if p then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 y
      (if q then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = decide (¬p ∧ ¬q) := by
  have := setcc_or_zero x y (decide p) (decide q)
  simp only [decide_eq_true_eq] at this
  rw [this]
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem setcc_zeroP (x : BitVec 64) (p : Prop) [Decidable p] :
    CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 x (if p then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BitVec.ofNat 64 0) = decide ¬p := by
  have := setcc_zero x (decide p)
  simp only [decide_eq_true_eq] at this
  rw [this]
  by_cases hp : p <;> simp [hp]

/-- **`ja`**: not below and not equal is above (the compares as `auto_ev` leaves them). -/
theorem ugt_of (a b : BitVec 64) :
    (!decide (a.toNat < b.toNat) && !(a == b)) = decide (b.toNat < a.toNat) := by
  by_cases h : a.toNat < b.toNat
  · have : ¬b.toNat < a.toNat := Nat.lt_asymm h
    simp [h, this]
  · by_cases he : a = b
    · subst he
      simp
    · have : b.toNat < a.toNat := by
        have : a.toNat ≠ b.toNat := fun h' => he (BitVec.eq_of_toNat_eq h')
        omega
      simp [h, he, this]

/-- `test x, x`. -/
theorem and_self64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

/-- A Boolean equation `(!c && !d) = b` split into its parts. -/
theorem nand_eq_true (c d : Bool) : ((!c && !d) = true) = (c = false ∧ d = false) := by
  cases c <;> cases d <;> simp
theorem nand_eq_false (c d : Bool) : ((!c && !d) = false) = (c = true ∨ d = true) := by
  cases c <;> cases d <;> simp

/-! 32- and 16-bit compares (`cmpl`, `testl`, `sets` after `testl`), as `toNat` facts modulo the width. -/

theorem cmp_eq32 (x y : BitVec 64) : CmpOp.apply .eq .W32 x y = decide (x.toNat % 2 ^ 32 = y.toNat % 2 ^ 32) := by
  by_cases h : x.toNat % 2 ^ 32 = y.toNat % 2 ^ 32 <;>
    simp [CmpOp.apply, low, Width.bits, BitVec.toNat_eq, BitVec.toNat_setWidth, h]
theorem cmp_ult32 (x y : BitVec 64) : CmpOp.apply .ult .W32 x y = decide (x.toNat % 2 ^ 32 < y.toNat % 2 ^ 32) := by
  simp [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth]
theorem cmp_eq16 (x y : BitVec 64) : CmpOp.apply .eq .W16 x y = decide (x.toNat % 2 ^ 16 = y.toNat % 2 ^ 16) := by
  by_cases h : x.toNat % 2 ^ 16 = y.toNat % 2 ^ 16 <;>
    simp [CmpOp.apply, low, Width.bits, BitVec.toNat_eq, BitVec.toNat_setWidth, h]
theorem cmp_ult16 (x y : BitVec 64) : CmpOp.apply .ult .W16 x y = decide (x.toNat % 2 ^ 16 < y.toNat % 2 ^ 16) := by
  simp [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth]
theorem cmp_eq32_lit (x : BitVec 64) (n : Nat) :
    CmpOp.apply .eq .W32 x (no_index (OfNat.ofNat n : BitVec 64)) = decide (x.toNat % 2 ^ 32 = n % 2 ^ 32) := by
  rw [cmp_eq32]
  rw [show (OfNat.ofNat n : BitVec 64).toNat = n % 2 ^ 64 from rfl, Nat.mod_mod_of_dvd _ (by decide)]
theorem cmp_ult32_lit (x : BitVec 64) (n : Nat) :
    CmpOp.apply .ult .W32 x (no_index (OfNat.ofNat n : BitVec 64)) = decide (x.toNat % 2 ^ 32 < n % 2 ^ 32) := by
  rw [cmp_ult32]
  rw [show (OfNat.ofNat n : BitVec 64).toNat = n % 2 ^ 64 from rfl, Nat.mod_mod_of_dvd _ (by decide)]
theorem cmp_eq16_lit (x : BitVec 64) (n : Nat) :
    CmpOp.apply .eq .W16 x (no_index (OfNat.ofNat n : BitVec 64)) = decide (x.toNat % 2 ^ 16 = n % 2 ^ 16) := by
  rw [cmp_eq16]
  rw [show (OfNat.ofNat n : BitVec 64).toNat = n % 2 ^ 64 from rfl, Nat.mod_mod_of_dvd _ (by decide)]
theorem cmp_ult16_lit (x : BitVec 64) (n : Nat) :
    CmpOp.apply .ult .W16 x (no_index (OfNat.ofNat n : BitVec 64)) = decide (x.toNat % 2 ^ 16 < n % 2 ^ 16) := by
  rw [cmp_ult16]
  rw [show (OfNat.ofNat n : BitVec 64).toNat = n % 2 ^ 64 from rfl, Nat.mod_mod_of_dvd _ (by decide)]
theorem cmp_eq32_ofNat (x : BitVec 64) (n : Nat) :
    CmpOp.apply .eq .W32 x (BitVec.ofNat 64 n) = decide (x.toNat % 2 ^ 32 = n % 2 ^ 32) := by
  rw [cmp_eq32, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide)]
theorem cmp_ult32_ofNat (x : BitVec 64) (n : Nat) :
    CmpOp.apply .ult .W32 x (BitVec.ofNat 64 n) = decide (x.toNat % 2 ^ 32 < n % 2 ^ 32) := by
  rw [cmp_ult32, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide)]
theorem cmp_eq16_ofNat (x : BitVec 64) (n : Nat) :
    CmpOp.apply .eq .W16 x (BitVec.ofNat 64 n) = decide (x.toNat % 2 ^ 16 = n % 2 ^ 16) := by
  rw [cmp_eq16, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide)]
theorem cmp_ult16_ofNat (x : BitVec 64) (n : Nat) :
    CmpOp.apply .ult .W16 x (BitVec.ofNat 64 n) = decide (x.toNat % 2 ^ 16 < n % 2 ^ 16) := by
  rw [cmp_ult16, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide)]
/-- `testl x, x`. -/
theorem low32_and (x : BitVec 64) : low .W32 (BinOp.apply .and .W32 x x) = low .W32 x := by
  simp [BinOp.apply, low, ext, Width.bits]
theorem cmp_eq32_and (x y : BitVec 64) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) y = CmpOp.apply .eq .W32 x y := by
  simp only [CmpOp.apply, low32_and]
theorem cmp_eq16_and (x y : BitVec 64) :
    CmpOp.apply .eq .W16 (BinOp.apply .and .W16 x x) y = CmpOp.apply .eq .W16 x y := by
  simp [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
theorem and_self32 (x : BitVec 64) : BinOp.apply .and .W32 x x = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
theorem and_self16 (x : BitVec 64) : BinOp.apply .and .W16 x x = BitVec.ofNat 64 (x.toNat % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
/-- The sign bit of a 32-bit value (`sets`, `js` after `testl`). -/
theorem msb32 (x : BitVec 64) : (low .W32 x).msb = decide (2 ^ 31 ≤ x.toNat % 2 ^ 32) := by
  simp only [low, Width.bits, BitVec.msb_eq_decide, BitVec.toNat_setWidth]

end

/-- `auto_flags`: flag bytes and compare pairs in the goal and the hypotheses as Booleans over the compared values. -/
macro "auto_flags" : tactic => `(tactic| (
    (try simp only [ev_ite, sev_and, sev_or, ev_var, ev_lit, ev_bin, ev_un, sev_not, sev_cmp] at *)
    (try auto_ev)
    (try simp only [cmp_eq32_and, cmp_eq16_and, low32_and] at *)
    (try simp only [cmp_eq32_lit, cmp_ult32_lit, cmp_eq16_lit, cmp_ult16_lit, cmp_eq32_ofNat, cmp_ult32_ofNat,
      cmp_eq16_ofNat, cmp_ult16_ofNat, msb32, Nat.reduceMod, Nat.reducePow] at *)
    (try simp only [cmp_eq32, cmp_ult32, cmp_eq16, cmp_ult16] at *)
    simp only [setcc_or_zero, setcc_zero, setcc_or_zeroP, setcc_zeroP, ugt_of, and_self64, nand_eq_true,
      nand_eq_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq,
      decide_eq_false_iff_not, ite_true, ite_false] at *))

end X86.Auto
