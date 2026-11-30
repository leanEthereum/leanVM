module

public import X86.Pilot.NewCall0CHs
public import X86.Pilot.NewCall0CW1296
public import X86.Pilot.NewCall0XKit18

/-!
# `New_call`: the heights' and the stack words' symbolic values

The values of `NewCall0CW1296`'s terms: `lcS` is `log2_ceil` (`lcS_eval`), `mxS` a max (`mxS_eval`), a height
(`htS_eval`), the sum's start (`raxS0_eval`), a loop term (`accS_eval`), `stack_log` (`slS_eval`) and its range check
(`ckS_eval`).
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Pilot.NewCall0CModel X86.Pilot.NewCall0CW1296

@[expose] public section

theorem lc_lt {v : Nat} (h : v < 2 ^ 64) : lc v ≤ 64 := by
  rw [lc_eq h]
  split
  · omega
  · have := (Nat.log2_lt (n := v - 1) (by omega)).mpr (show v - 1 < 2 ^ 64 by omega)
    omega

theorem ofNat_lt {v : Nat} (h : v < 2 ^ 64) : (BitVec.ofNat 64 v).toNat = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem shl_ofNat (a : Nat) {s : Nat} (hs : s < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (a * 2 ^ s) := by
  have e : ∀ g < 64, g % 2 ^ 64 % 2 ^ 8 &&& 63 = g := by decide
  have hc : shiftCount .W64 (BitVec.ofNat 64 s) = s := by
    simp only [shiftCount, low, shiftMask, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show Width.W8.bits = 8 from rfl]
    exact e s hs
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mul_mod]

theorem add_ofNat (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

theorem trunc32 {v : Nat} (h : v < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, show Width.W32.bits = 32 from rfl]
  omega

variable [Labels] {E : Env}

/-- **`lcS` is `log2_ceil`**. -/
theorem lcS_eval (X : Sym) : (lcS X).eval E = BitVec.ofNat 64 (lc (X.eval E).toNat) := by
  show BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (UnOp.apply .lzcnt .W64
    (if !(CmpOp.apply .ult .W64 (X.eval E) (BitVec.ofNat 64 1)) then BinOp.apply .sub .W64 (X.eval E)
      (BitVec.ofNat 64 1) else BitVec.ofNat 64 0)) = _
  generalize X.eval E = x
  have h := lc_clz x
  apply BitVec.eq_of_toNat_eq
  rw [ofNat_lt (by have := lc_lt x.isLt; omega), ← h]
  simp only [BinOp.apply, UnOp.apply, CmpOp.apply, low_W64, ext_W64]
  cases x.ult (BitVec.ofNat 64 1) <;> rfl

/-- **`mxS` is a max**. -/
theorem mxS_eval (A F : Sym) : (mxS A F).eval E = BitVec.ofNat 64 (max (A.eval E).toNat (F.eval E).toNat) := by
  show (if (CmpOp.apply .ult .W64 (A.eval E) (F.eval E) || CmpOp.apply .eq .W64 (A.eval E) (F.eval E)) then F.eval E
    else A.eval E) = _
  generalize A.eval E = a
  generalize F.eval E = f
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [ofNat_lt (by have := a.isLt; have := f.isLt; omega)]
  split
  · rename_i h
    rcases h with h | h
    · omega
    · rw [h]; omega
  · rename_i h
    have : ¬a = f := fun e => h (.inr e)
    have : a.toNat ≠ f.toNat := fun e => this (BitVec.eq_of_toNat_eq e)
    omega

/-- **A height**: `max(log2_ceil(row), floor)`. -/
theorem htS_eval (k : Nat) :
    (htS k).eval E = BitVec.ofNat 64 (max (lc (E.load 1 (8 * k) 8).toNat) (E.load 0 (624 + 8 * k) 8).toNat) := by
  unfold htS
  rw [mxS_eval, lcS_eval]
  show BitVec.ofNat 64 (max (BitVec.ofNat 64 (lc (E.load 1 (8 * k) 8).toNat)).toNat
    (E.load 0 (624 + 8 * k) 8).toNat) = _
  rw [ofNat_lt (by have := lc_lt (E.load 1 (8 * k) 8).isLt; omega)]

/-- **The sum's start**: `3 << log_memory`, `1 << log_bytecode`, `1 << (max(log2_ceil(row 5), floor 5) + 6)`. -/
theorem raxS0_eval {lm lb : Nat} (h15 : E.regs .r15 = BitVec.ofNat 64 lm) (hbp : E.regs .rbp = BitVec.ofNat 64 1)
    (h12 : E.regs .r12 = BitVec.ofNat 64 lb) (hlm : lm < 64) (hlb : lb < 64)
    (hm : max (lc (E.load 1 40 8).toNat) (E.load 0 664 8).toNat ≤ 40) :
    raxS0.eval E = BitVec.ofNat 64 (3 * 2 ^ lm + 2 ^ lb +
      2 ^ (max (lc (E.load 1 40 8).toNat) (E.load 0 664 8).toNat + 6)) := by
  have h6 : (mx6S (lcS (.load 1 40 8)) (.load 0 664 8)).eval E =
      BitVec.ofNat 64 (max (lc (E.load 1 40 8).toNat) (E.load 0 664 8).toNat + 6) := by
    show (if (CmpOp.apply .ult .W64 ((lcS (.load 1 40 8)).eval E) (E.load 0 664 8) ||
      CmpOp.apply .eq .W64 ((lcS (.load 1 40 8)).eval E) (E.load 0 664 8)) then
      BinOp.apply .add .W64 (E.load 0 664 8) (BitVec.ofNat 64 6) else
      BinOp.apply .add .W64 ((lcS (.load 1 40 8)).eval E) (BitVec.ofNat 64 6)) = _
    rw [lcS_eval, show (Sym.load 1 40 8).eval E = E.load 1 40 8 from rfl]
    have hl := lc_lt (E.load 1 40 8).isLt
    generalize E.load 0 664 8 = f at hm ⊢
    generalize lc (E.load 1 40 8).toNat = l at hm hl ⊢
    obtain ⟨fn, hfn, rfl⟩ : ∃ fn, fn < 2 ^ 64 ∧ f = BitVec.ofNat 64 fn :=
      ⟨f.toNat, f.isLt, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
    rw [ofNat_lt hfn] at hm
    rw [add_ofNat, add_ofNat]
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      ofNat_lt (show l < 2 ^ 64 by omega), ofNat_lt hfn]
    split
    · rename_i h
      rcases h with h | h
      · congr 1; omega
      · have := congrArg BitVec.toNat h
        rw [ofNat_lt (show l < 2 ^ 64 by omega), ofNat_lt hfn] at this
        congr 1; omega
    · rename_i h
      have h1 : ¬l < fn := fun e => h (.inl e)
      have h2 : l ≠ fn := fun e => h (.inr (by rw [e]))
      congr 1
      omega
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 3) (E.regs .r15))
    (BinOp.apply .shl .W64 (E.regs .rbp) (E.regs .r12))) (BinOp.apply .shl .W64 (E.regs .rbp)
    (UnOp.apply .trunc .W32 ((mx6S (lcS (.load 1 40 8)) (.load 0 664 8)).eval E))) = _
  rw [h6, h15, hbp, h12, trunc32 (by omega), shl_ofNat _ hlm, shl_ofNat _ hlb, shl_ofNat _ (by omega), add_ofNat,
    add_ofNat, Nat.one_mul, Nat.one_mul, Nat.mul_comm 3]

/-- **A loop term added**: the table's word shifted by the height's byte. -/
theorem accS_eval {o s w h : Nat} (hax : E.regs .rax = BitVec.ofNat 64 s) (hw : E.load 2 o 8 = BitVec.ofNat 64 w)
    (hh : E.load 1 o 1 = BitVec.ofNat 64 h) (h64 : h < 64) :
    (accS o).eval E = BitVec.ofNat 64 (s + w * 2 ^ h) := by
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (E.load 2 o 8) (BinOp.apply .merge .W8 (E.regs .rdx)
    (UnOp.apply .trunc .W8 (E.load 1 o 1)))) (E.regs .rax) = _
  have hc : shiftCount .W64 ((E.regs .rdx).replaceLow (low .W8 (UnOp.apply .trunc .W8 (BitVec.ofNat 64 h)))) =
      shiftCount .W64 (BitVec.ofNat 64 h) := by
    simp only [shiftCount, UnOp.apply, NewCall0XKit18.low_merge8, low_ext]
  have e : BinOp.apply .shl .W64 (BitVec.ofNat 64 w) (BinOp.apply .merge .W8 (E.regs .rdx)
      (UnOp.apply .trunc .W8 (BitVec.ofNat 64 h))) = BinOp.apply .shl .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 h) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hc]
  rw [hw, hh, hax, e, shl_ofNat _ h64, add_ofNat, Nat.add_comm]

/-- **`stack_log`**: `max(16, log2_ceil(words))`. -/
theorem slS_eval (X : Sym) : (slS X).eval E = BitVec.ofNat 64 (max 16 (lc (X.eval E).toNat)) := by
  show (if CmpOp.apply .ult .W64 ((lcS X).eval E) (BitVec.ofNat 64 17) then BitVec.ofNat 64 16 else (lcS X).eval E) = _
  rw [lcS_eval]
  have hl := lc_lt (X.eval E).isLt
  generalize lc (X.eval E).toNat = l at hl ⊢
  have t : ∀ l < 65, (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 l) (BitVec.ofNat 64 17) then BitVec.ofNat 64 16
      else BitVec.ofNat 64 l) = BitVec.ofNat 64 (max 16 l) := by decide +kernel
  exact t l (by omega)

/-- **The range check**: `stack_log` above 30. -/
theorem ckS_eval (X : Sym) : (ckS X).eval E = decide (30 < lc (X.eval E).toNat) := by
  show (!(CmpOp.apply .ult .W32 (UnOp.apply .trunc .W32 (if CmpOp.apply .ult .W64 ((lcS X).eval E)
      (BitVec.ofNat 64 17) then BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BitVec.ofNat 64 18446744073709551600)
      else BinOp.apply .add .W64 ((lcS X).eval E) (BitVec.ofNat 64 18446744073709551600))) (BitVec.ofNat 64 14)) &&
    !(CmpOp.apply .eq .W32 (UnOp.apply .trunc .W32 (if CmpOp.apply .ult .W64 ((lcS X).eval E)
      (BitVec.ofNat 64 17) then BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BitVec.ofNat 64 18446744073709551600)
      else BinOp.apply .add .W64 ((lcS X).eval E) (BitVec.ofNat 64 18446744073709551600))) (BitVec.ofNat 64 14))) = _
  rw [lcS_eval]
  have hl := lc_lt (X.eval E).isLt
  generalize lc (X.eval E).toNat = l at hl ⊢
  have t : ∀ l < 65, (!(CmpOp.apply .ult .W32 (UnOp.apply .trunc .W32 (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 l)
      (BitVec.ofNat 64 17) then BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BitVec.ofNat 64 18446744073709551600)
      else BinOp.apply .add .W64 (BitVec.ofNat 64 l) (BitVec.ofNat 64 18446744073709551600))) (BitVec.ofNat 64 14)) &&
    !(CmpOp.apply .eq .W32 (UnOp.apply .trunc .W32 (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 l)
      (BitVec.ofNat 64 17) then BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BitVec.ofNat 64 18446744073709551600)
      else BinOp.apply .add .W64 (BitVec.ofNat 64 l) (BitVec.ofNat 64 18446744073709551600))) (BitVec.ofNat 64 14))) =
      decide (30 < l) := by decide +kernel
  exact t l (by omega)

end

end X86.Pilot.NewCall0CCuts
