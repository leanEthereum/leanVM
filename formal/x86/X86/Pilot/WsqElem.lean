module

public import X86.Pilot.WsqModel

/-!
# `sample_queries`' chunk, as the binary computes it

`(word >> s) as u64` for `s < 128`: a double shift (`shrd`) of the low word by the high one below 64, a shift of the
high word above, picked by bit 6 of `s`.
-/

namespace X86.Pilot.WsqElem

open X86.Sym X86.Pilot.WsqWalks X86.Pilot.WsqModel

@[expose] public section

theorem append_toNat (x y : BitVec 64) : (y ++ x).toNat = x.toNat + 2 ^ 64 * y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt x.isLt, Nat.shiftLeft_eq]
  omega

theorem sc_trunc (s : Nat) :
    shiftCount .W64 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 s)) = s % 64 := by
  simp only [shiftCount, shiftMask, UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [show (63 : Nat) = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem sc_lit (s : Nat) : shiftCount .W64 (BitVec.ofNat 64 s) = s % 64 := by
  simp only [shiftCount, shiftMask, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [show (63 : Nat) = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shrd_val (x y : BitVec 64) {s : Nat} (hs : s < 64) :
    TernOp.apply .shrd .W64 x y (UnOp.apply .trunc .W32 (BitVec.ofNat 64 s)) =
      BitVec.ofNat 64 ((x.toNat + 2 ^ 64 * y.toNat) >>> s) := by
  have hsc := sc_trunc s
  rw [Nat.mod_eq_of_lt hs] at hsc
  apply BitVec.eq_of_toNat_eq
  simp only [TernOp.apply, hsc]
  by_cases h0 : s = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits,
      Nat.shiftRight_zero]
    omega
  · simp only [show (s == 0) = false from by simp [h0], Bool.false_eq_true, ↓reduceIte, ext, low,
      BitVec.toNat_setWidth, BitVec.take, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, Width.bits,
      BitVec.toNat_ofNat]
    rw [show BitVec.append (BitVec.setWidth 64 y) (BitVec.setWidth 64 x) = y ++ x by simp, append_toNat]
    simp only [Nat.shiftRight_zero, Nat.mod_mod]

theorem shr_val (x y : BitVec 64) {s : Nat} (h1 : 64 ≤ s) (h2 : s < 128) :
    BinOp.apply .shr .W64 y (BitVec.ofNat 64 s) = BitVec.ofNat 64 ((x.toNat + 2 ^ 64 * y.toNat) >>> s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, sc_lit s]
  rw [show y.ushiftRight (s % 64) = y >>> (s % 64) from rfl, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have e : s = 64 + s % 64 := by omega
  have hx := x.isLt
  rw [e, Nat.pow_add, ← Nat.div_div_eq_div_mul, show (x.toNat + 2 ^ 64 * y.toNat) / 2 ^ 64 = y.toNat by omega,
    ← e, show s % 64 = s - 64 by omega]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) y.isLt)]

/-- **The element**: `elemS` at `r14 = s < 128` is `(word >> s) as u64 & rdx`. -/
theorem elem_eval [Labels] (env : Env) {x y mask : BitVec 64} {s : Nat} (hs : s < 128) (hx : env.regs .r13 = x)
    (hy : env.regs .r11 = y) (hr : env.regs .r14 = BitVec.ofNat 64 s) (hm : env.regs .rdx = mask) :
    elemS.eval env = BitVec.ofNat 64 ((x.toNat + 2 ^ 64 * y.toNat) >>> s) &&& mask := by
  simp only [elemS, Sym.eval, SBool.eval, hx, hy, hr, hm]
  have hb : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 s) (BitVec.ofNat 64 64))
      (BitVec.ofNat 64 0) = decide (s < 64) := by
    have key : ∀ t : Fin 128, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 t.val)
        (BitVec.ofNat 64 64)) (BitVec.ofNat 64 0) = decide (t.val < 64) := by decide +kernel
    exact key ⟨s, hs⟩
  rw [hb]
  by_cases h : s < 64
  · simp only [h, decide_true, ↓reduceIte]
    rw [shrd_val x y h]
    simp only [BinOp.apply, low_W64, ext_W64]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [shr_val x y (by omega) hs]
    simp only [BinOp.apply, low_W64, ext_W64]

end

end X86.Pilot.WsqElem
