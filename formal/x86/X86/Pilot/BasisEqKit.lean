module

public import X86.Pilot.BasisEqWalks
public import X86.Pilot.EqTableSerialOuter
public import X86.Sym.Facts

/-!
# `stack_open::basis::eq_part`: the arithmetic

`mid = point.len().clamp(start, end)` (`midN`); `point.get(start..mid)` is `Some` exactly when `start ≤ len`
(`zS_eval`, the binary's flags); the block index `at = (offset >> mid) & ((1 << (end - mid)) - 1)` shifted by
`mid - start` (`posS_eval`); the result's length `1 << (end - start)` (`one_shl`).
-/

namespace X86.Pilot.BasisEq

open X86 X86.Sym
open X86.Pilot.EqTableSerial (shlB shrB)

@[expose] public section

/-- `point.len().clamp(start, end)`. -/
def midN (n s e : Nat) : Nat := if n < s then s else if n < e then n else e

theorem mid_le {n s e : Nat} (h : s ≤ e) : s ≤ midN n s e ∧ midN n s e ≤ e := by
  unfold midN
  by_cases h1 : n < s
  · simp only [h1, ↓reduceIte]
    omega
  · by_cases h2 : n < e
    · simp only [h1, h2, ↓reduceIte]
      omega
    · simp only [h1, h2, ↓reduceIte]
      omega

/-- The block index `at`, and its place `at << (mid - start)`. -/
def atN (o mid e : Nat) : Nat := o / 2 ^ mid % 2 ^ (e - mid)
def posN (o s mid e : Nat) : Nat := atN o mid e * 2 ^ (mid - s)

/-- The table fits the result: `pos + 2^(mid - start) ≤ 2^(end - start)`. -/
theorem pos_fit (o : Nat) {s mid e : Nat} (h1 : s ≤ mid) (h2 : mid ≤ e) :
    posN o s mid e + 2 ^ (mid - s) ≤ 2 ^ (e - s) := by
  unfold posN atN
  have ha : o / 2 ^ mid % 2 ^ (e - mid) + 1 ≤ 2 ^ (e - mid) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hp : 2 ^ (e - s) = 2 ^ (e - mid) * 2 ^ (mid - s) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hp]
  have := Nat.mul_le_mul_right (2 ^ (mid - s)) ha
  rw [Nat.add_mul, Nat.one_mul] at this
  exact this

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Width.bits]

/-- The flags of `testb %cl, %cl` after `setb` and `orb`. -/
theorem flagsT (x y : BitVec 64) (u a : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8
      (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 x (if u then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
        (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x (if u then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
          (BinOp.apply .merge .W8 y (if a then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))))
      (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 x (if u then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
        (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x (if u then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
          (BinOp.apply .merge .W8 y (if a then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))))
      (BitVec.ofNat 64 0) = !(u || a) := by
  cases u <;> cases a <;> simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow] <;> decide

section
variable [Labels]

/-- The registers the entry reads, as numbers. -/
structure Args (E : Env) (n s e : Nat) : Prop where
  dx : E.regs .rdx = BitVec.ofNat 64 n
  r8 : E.regs .r8 = BitVec.ofNat 64 s
  r9 : E.regs .r9 = BitVec.ofNat 64 e
  nLt : n < 2 ^ 64
  se : s ≤ e
  eLt : e < 2 ^ 64

theorem midS_eval {E : Env} {n s e : Nat} (h : Args E n s e) : midS.eval E = BitVec.ofNat 64 (midN n s e) := by
  have hs : s < 2 ^ 64 := by have := h.se; have := h.eLt; omega
  simp only [midS, Sym.eval, SBool.eval, h.dx, h.r8, h.r9, ult_ofNat h.nLt hs, ult_ofNat h.nLt h.eLt]
  unfold midN
  by_cases h1 : n < s
  · simp only [h1, decide_true, ↓reduceIte]
  · by_cases h2 : n < e
    · simp only [h1, h2, decide_false, decide_true, ↓reduceIte, Bool.false_eq_true]
    · simp only [h1, h2, decide_false, ↓reduceIte, Bool.false_eq_true]

/-- **`point.get(start..mid)` is `Some`** exactly when `start ≤ len`. -/
theorem zS_eval {E : Env} {n s e : Nat} (h : Args E n s e) : zS.eval E = !decide (n < s) := by
  have hs : s < 2 ^ 64 := by have := h.se; have := h.eLt; omega
  obtain ⟨m1, m2⟩ := mid_le (n := n) h.se
  have hc : CmpOp.apply .ult .W64 (midS.eval E) (E.regs .r8) = false := by
    rw [midS_eval h, h.r8, ult_ofNat (by have := h.eLt; omega) hs]
    simp only [decide_eq_false_iff_not]
    omega
  have ha : CmpOp.apply .ult .W64 (E.regs .rdx) (E.regs .r8) = decide (n < s) := by
    rw [h.dx, h.r8, ult_ofNat h.nLt hs]
  have e1 := flagsT (E.regs .rcx) (E.regs .rax) false (decide (n < s))
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at e1
  simp only [zS, tS, cS, SBool.eval, Sym.eval, hc, ha, Bool.false_eq_true, ↓reduceIte]
  exact e1

omit [Labels] in
theorem sub32 {a b : Nat} (hb : b ≤ a) (ha : a < 64) :
    BinOp.apply .sub .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
  omega

omit [Labels] in
theorem and63 {a : Nat} (ha : a < 64) : BinOp.apply .and .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 63) =
    BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
  rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **`at << (mid - start)`**. -/
theorem posS_eval {E : Env} {o s mid e : Nat} (h15 : E.regs .r15 = BitVec.ofNat 64 o) (ho : o < 2 ^ 64)
    (hbp : E.regs .rbp = BitVec.ofNat 64 mid) (h14 : E.regs .r14 = BitVec.ofNat 64 e)
    (h13 : E.regs .r13 = BitVec.ofNat 64 (mid - s)) (h1 : s ≤ mid) (h2 : mid ≤ e) (h3 : e < 64)
    (h4 : e - s ≤ 58) :
    posS.eval E = BitVec.ofNat 64 (posN o s mid e) := by
  have hsh : BinOp.apply .shr .W64 (BitVec.ofNat 64 o) (BitVec.ofNat 64 mid) = BitVec.ofNat 64 (o / 2 ^ mid) := by
    rw [shrB _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
  have hk : BinOp.apply .and .W32 (BinOp.apply .sub .W32 (BitVec.ofNat 64 e) (BitVec.ofNat 64 mid))
      (BitVec.ofNat 64 63) = BitVec.ofNat 64 (e - mid) := by
    rw [sub32 h2 h3, and63 (by omega)]
  have hd : o / 2 ^ mid < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ho
  have hz : BinOp.apply .bzhi .W64 (BitVec.ofNat 64 (o / 2 ^ mid)) (BitVec.ofNat 64 (e - mid)) =
      BitVec.ofNat 64 (atN o mid e) := by
    have hl : (low .W8 (BitVec.ofNat 64 (e - mid))).toNat = e - mid := by
      simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
      omega
    apply BitVec.eq_of_toNat_eq
    rw [bzhi_toNat _ _ (by omega), hl, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
    unfold atN
    have : o / 2 ^ mid % 2 ^ (e - mid) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hd
    rw [Nat.mod_eq_of_lt this]
  have hfit := pos_fit o h1 h2
  have hp58 : 2 ^ (e - s) ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) h4
  have hat : atN o mid e < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [posS, Sym.eval, h15, hbp, h14, h13, hsh, hk, hz]
  rw [shlB _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hat]
  rfl

omit [Labels] in
/-- **`1 << (end - start)`** at 32 bits. -/
theorem one_shl {s e : Nat} (h1 : s ≤ e) (h3 : e < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 e))
      (BitVec.ofNat 64 s)) = BitVec.ofNat 64 (2 ^ (e - s)) := by
  have ht : UnOp.apply .trunc .W32 (BitVec.ofNat 64 e) = BitVec.ofNat 64 e := by
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  rw [ht, sub32 h1 h3, shlB _ (by omega), show (BitVec.ofNat 64 1).toNat = 1 from rfl, Nat.one_mul]

end

end

end X86.Pilot.BasisEq
