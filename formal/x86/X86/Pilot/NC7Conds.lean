module

public import X86.Sym

/-!
# `New_call_7`'s branch conditions as facts on numbers

A leaf's conditions (`hc.1`, `hc.2.1`, ...) as comparisons of the values' `toNat`, one lemma per shape the walks
take, so a step refutes a spurious leaf against its precondition by `omega`: `wO`'s second `calloc` (`and_t`
against `nult_t`), `wO`'s and `wM`'s `depth = 0` (`zero_t`), `wO`'s `depth > 24` (`nult_f`), `wQ3`'s two `ud2`s
(`nult_t`: an `along` of at least 1537), `wQe`'s (`and_t`: a round past 24), `wU3`'s (`ult_t`, `or_t`: `at + 64`
past the length), `wL`'s (`ult_t`, `and_t`/`or_t` on `len - 12800 (r - 1)`, with `segOff_eval`).
-/

namespace X86.Pilot.NC7Conds

open X86.Sym

@[expose] public section

theorem toNat_off : (BitVec.ofNat 64 18446744073709538816).toNat = 18446744073709538816 := rfl
theorem toNat_12800 : (BitVec.ofNat 64 12800).toNat = 12800 := rfl
theorem toNat_lit0 : (BitVec.ofNat 64 0).toNat = 0 := rfl

variable [Labels] {E : Env} {x y : Sym}

theorem ult_t (h : (SBool.cmp .ult .W64 x y).eval E = true) : (x.eval E).toNat < (y.eval E).toNat := by
  simpa only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] using h

theorem ult_f (h : (SBool.cmp .ult .W64 x y).eval E = false) : (y.eval E).toNat ≤ (x.eval E).toNat := by
  simpa only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] using h

theorem nult_t (h : (SBool.not (.cmp .ult .W64 x y)).eval E = true) : (y.eval E).toNat ≤ (x.eval E).toNat := by
  change (!(SBool.cmp .ult .W64 x y).eval E) = true at h
  exact ult_f (by simpa only [Bool.not_eq_true'] using h)

theorem nult_f (h : (SBool.not (.cmp .ult .W64 x y)).eval E = false) : (x.eval E).toNat < (y.eval E).toNat := by
  change (!(SBool.cmp .ult .W64 x y).eval E) = false at h
  exact ult_t (by simpa only [Bool.not_eq_false'] using h)

theorem eq_t (h : (SBool.cmp .eq .W64 x y).eval E = true) : x.eval E = y.eval E := by
  simpa only [SBool.eval, CmpOp.apply, low_W64, beq_iff_eq] using h

theorem eq_f (h : (SBool.cmp .eq .W64 x y).eval E = false) : x.eval E ≠ y.eval E := by
  simpa only [SBool.eval, CmpOp.apply, low_W64, beq_eq_false_iff_ne] using h

theorem neq_t (h : (SBool.not (.cmp .eq .W64 x y)).eval E = true) : x.eval E ≠ y.eval E := by
  change (!(SBool.cmp .eq .W64 x y).eval E) = true at h
  exact eq_f (by simpa only [Bool.not_eq_true'] using h)

theorem neq_f (h : (SBool.not (.cmp .eq .W64 x y)).eval E = false) : x.eval E = y.eval E := by
  change (!(SBool.cmp .eq .W64 x y).eval E) = false at h
  exact eq_t (by simpa only [Bool.not_eq_false'] using h)

omit [Labels] in
theorem toNat_ne {a b : BitVec 64} (h : a ≠ b) : a.toNat ≠ b.toNat := fun h' => h (BitVec.eq_of_toNat_eq h')

/-- `ja` taken: `x > y`. -/
theorem and_t (h : (SBool.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))).eval E = true) :
    (y.eval E).toNat < (x.eval E).toNat := by
  change ((SBool.not (.cmp .ult .W64 x y)).eval E && (SBool.not (.cmp .eq .W64 x y)).eval E) = true at h
  rw [Bool.and_eq_true] at h
  have h1 := nult_t h.1
  have h2 := toNat_ne (neq_t h.2)
  omega

/-- `ja` not taken: `x ≤ y`. -/
theorem and_f (h : (SBool.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))).eval E = false) :
    (x.eval E).toNat ≤ (y.eval E).toNat := by
  change ((SBool.not (.cmp .ult .W64 x y)).eval E && (SBool.not (.cmp .eq .W64 x y)).eval E) = false at h
  rw [Bool.and_eq_false_iff] at h
  rcases h with h | h
  · exact Nat.le_of_lt (nult_f h)
  · exact Nat.le_of_eq (congrArg BitVec.toNat (neq_f h))

/-- `jbe` taken: `x ≤ y`. -/
theorem or_t (h : (SBool.or (.cmp .ult .W64 x y) (.cmp .eq .W64 x y)).eval E = true) :
    (x.eval E).toNat ≤ (y.eval E).toNat := by
  change ((SBool.cmp .ult .W64 x y).eval E || (SBool.cmp .eq .W64 x y).eval E) = true at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact Nat.le_of_lt (ult_t h)
  · exact Nat.le_of_eq (congrArg BitVec.toNat (eq_t h))

/-- `jbe` not taken: `x > y`. -/
theorem or_f (h : (SBool.or (.cmp .ult .W64 x y) (.cmp .eq .W64 x y)).eval E = false) :
    (y.eval E).toNat < (x.eval E).toNat := by
  change ((SBool.cmp .ult .W64 x y).eval E || (SBool.cmp .eq .W64 x y).eval E) = false at h
  rw [Bool.or_eq_false_iff] at h
  have h1 := ult_f h.1
  have h2 := toNat_ne (eq_f h.2)
  omega

/-- A zero test of `x & x` taken: `x = 0`. -/
theorem zero_t (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = true) : (x.eval E).toNat = 0 := by
  have h1 := congrArg BitVec.toNat (eq_t h)
  simpa only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, toNat_lit0] using h1

/-- A zero test of `x & x` not taken: `x ≠ 0`. -/
theorem zero_f (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = false) :
    (x.eval E).toNat ≠ 0 := by
  have h1 := toNat_ne (eq_f h)
  simpa only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, toNat_lit0] using h1

/-- A difference without borrow. -/
theorem sub_eval (h : (y.eval E).toNat ≤ (x.eval E).toNat) :
    ((Sym.bin .sub .W64 x y).eval E).toNat = (x.eval E).toNat - (y.eval E).toNat := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  exact BitVec.toNat_sub_of_le h

/-- The keep path's output offset of round `r` (from 1): `12800 (r - 1)`. -/
theorem segOff_eval {r : Nat} (hr : (E.regs .r10).toNat = r) (h1 : 1 ≤ r) (h2 : r ≤ 24) :
    ((Sym.bin .add .W64 (.lit 18446744073709538816) (.bin .mul .W64 (.reg .r10) (.lit 12800))).eval E).toNat =
      12800 * (r - 1) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, toNat_off, toNat_12800,
    hr]
  omega

end

end X86.Pilot.NC7Conds
