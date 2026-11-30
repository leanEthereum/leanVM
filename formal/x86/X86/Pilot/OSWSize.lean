module

public import X86.Pilot.OSWEntry

/-!
# `slot_weights`: the output's size as the binary computes it

`x_eval`: RAX at 28 is `25 segments - 1` (saturating). `sh_eval`: the shift `-lzcnt(x)` is `slot_log`
(`LayoutOf.log2CeilN (25 segments)`, through `LayoutOf.clz_log2`), so `cap_eval` and `byt_eval` give `64 << slot_log`
and `1024 << slot_log`; `c4_eval`: the capacity's and the size's checks pass.
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Cfg X86.Pilot.OSWWalks

@[expose] public section

section
variable [Labels]

theorem ev_bin (env : Env) (op : BinOp) (w : Width) (a b : Sym) :
    (Sym.bin op w a b).eval env = op.apply w (a.eval env) (b.eval env) := rfl
theorem ev_un (env : Env) (op : UnOp) (w : Width) (a : Sym) : (Sym.un op w a).eval env = op.apply w (a.eval env) :=
  rfl
theorem ev_lit (env : Env) (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl
theorem ev_reg (env : Env) (r : Reg64) : (Sym.reg r).eval env = env.regs r := rfl

end

theorem mulN64 (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod]

theorem addN64 (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

/-- **`slots - 1`**, saturating. -/
theorem x_eval [Labels] (E : Env) {s : Nat} (hr : E.regs .r14 = BitVec.ofNat 64 s) (hs : 25 * s ≤ 2 ^ 40) :
    xS.eval E = BitVec.ofNat 64 (25 * s - 1) := by
  have hy : y25S.eval E = BitVec.ofNat 64 (25 * s) := by
    simp only [y25S, r5S, ev_bin, ev_reg, ev_lit, hr, mulN64, addN64]
    congr 1
    omega
  show (if (SBool.not (.cmp .ult .W64 y25S (.lit 1))).eval E then (Sym.bin .sub .W64 y25S (.lit 1)).eval E
    else BitVec.ofNat 64 0) = _
  simp only [SBool.eval, ev_bin, ev_lit, hy, ult_nat (a := 25 * s) (b := 1) (by omega) (by decide)]
  by_cases h : 25 * s < 1
  · have : s = 0 := by omega
    subst this
    simp
  · simp only [h, decide_false, Bool.not_false, ite_true]
    exact subN (by omega)

/-- The shift a count `c ≤ 64` gives: `-c` in the low byte, masked. -/
theorem sh_tab : ∀ n : Fin 65, shiftCount .W64 (BinOp.apply .merge .W8 (BitVec.ofNat 64 n.val)
    (UnOp.apply .neg .W8 (BitVec.ofNat 64 n.val))) = (64 - n.val) % 64 := by decide +kernel

theorem clz_le (x : BitVec 64) : x.clz.toNat ≤ 64 := by
  have := BitVec.clz_le (x := x)
  rw [BitVec.le_def] at this
  simpa using this

/-- **The shift is `slot_log`**. -/
theorem sh_eval [Labels] (E : Env) {s : Nat} (hr : E.regs .rax = BitVec.ofNat 64 (25 * s - 1))
    (hs : 25 * s ≤ 2 ^ 40) : shiftCount .W64 (shS.eval E) = LayoutOf.log2CeilN (25 * s) := by
  have hc : czS.eval E = BitVec.ofNat 64 (BitVec.ofNat 64 (25 * s - 1)).clz.toNat := by
    rw [czS, ev_un, ev_reg, hr]
    simp only [UnOp.apply, low_W64, ext_W64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hle := clz_le (BitVec.ofNat 64 (25 * s - 1))
  have ht := sh_tab ⟨_, Nat.lt_succ_of_le hle⟩
  rw [shS, ev_bin, ev_un, hc, ht]
  unfold LayoutOf.log2CeilN
  by_cases h : 25 * s < 2
  · have : s = 0 := by omega
    subst this
    simp only [h, ite_true]
    decide
  · simp only [h, ite_false]
    have h1 : (BitVec.ofNat 64 (25 * s - 1)).toNat = 25 * s - 1 := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hx : BitVec.ofNat 64 (25 * s - 1) ≠ 0#64 := fun h0 => by
      rw [h0, show (0#64).toNat = 0 from rfl] at h1
      omega
    have hl := LayoutOf.clz_log2 hx
    have hlt := LayoutOf.clz_lt hx
    rw [h1] at hl
    have hlog : (25 * s - 1).log2 < 41 := by
      rw [Nat.log2_lt (by omega)]
      omega
    omega

theorem shl_eval {a k : Nat} (y : BitVec 64) (hy : shiftCount .W64 y = k) (h : a * 2 ^ k < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) y = BitVec.ofNat 64 (a * 2 ^ k) := by
  simp only [BinOp.apply, low_W64, ext_W64, hy]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits, Nat.reducePow]
  have : a < 18446744073709551616 := by
    have := Nat.one_le_two_pow (n := k)
    have := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a this) h
    omega
  have h' : a * 2 ^ k < 18446744073709551616 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h']

theorem log_le {s : Nat} (hs : 25 * s ≤ 2 ^ 40) : LayoutOf.log2CeilN (25 * s) ≤ 40 := by
  unfold LayoutOf.log2CeilN
  split
  · omega
  · have : (25 * s - 1).log2 < 40 := by
      rw [Nat.log2_lt (by omega)]
      omega
    omega

/-- **The capacity `64 << slot_log`** and **the bytes `1024 << slot_log`**. -/
theorem cap_eval [Labels] (E : Env) {s : Nat} (hr : E.regs .rax = BitVec.ofNat 64 (25 * s - 1))
    (hs : 25 * s ≤ 2 ^ 40) : capS.eval E = BitVec.ofNat 64 (64 * 2 ^ LayoutOf.log2CeilN (25 * s)) := by
  have hk := log_le hs
  have : 2 ^ LayoutOf.log2CeilN (25 * s) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) hk
  rw [capS, ev_bin, ev_lit]
  exact shl_eval _ (sh_eval E hr hs) (by omega)

theorem byt_eval [Labels] (E : Env) {s : Nat} (hr : E.regs .rax = BitVec.ofNat 64 (25 * s - 1))
    (hs : 25 * s ≤ 2 ^ 40) : bytS.eval E = BitVec.ofNat 64 (1024 * 2 ^ LayoutOf.log2CeilN (25 * s)) := by
  have hk := log_le hs
  have : 2 ^ LayoutOf.log2CeilN (25 * s) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) hk
  rw [bytS, ev_bin, ev_lit]
  exact shl_eval _ (sh_eval E hr hs) (by omega)

theorem shr60 {a : Nat} (h : a < 2 ^ 60) : BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 60) = 0#64 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 60) = 60 from rfl]
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 a) >>> 60).toNat = (0#64).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, show (0#64).toNat = 0 from rfl,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  exact Nat.div_eq_of_lt h

theorem shr53 {a : Nat} (h : a < 2 ^ 53) : BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 53) = 0#64 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 53) = 53 from rfl]
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 a) >>> 53).toNat = (0#64).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, show (0#64).toNat = 0 from rfl,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  exact Nat.div_eq_of_lt h

theorem ev_ite [Labels] (env : Env) (c : SBool) (a b : Sym) :
    (Sym.ite c a b).eval env = if c.eval env then a.eval env else b.eval env := rfl

/-- **The checks pass.** -/
theorem c4_eval [Labels] (E : Env) {s : Nat} (hr : E.regs .rax = BitVec.ofNat 64 (25 * s - 1))
    (hs : 25 * s ≤ 2 ^ 40) : c4S.eval E = true := by
  have hk := log_le hs
  have : 2 ^ LayoutOf.log2CeilN (25 * s) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) hk
  simp only [c4S, SBool.eval, ev_bin, ev_lit, ev_ite, cap_eval E hr hs, byt_eval E hr hs, shr60 (by omega : 64 * 2 ^
    LayoutOf.log2CeilN (25 * s) < 2 ^ 60), ult_nat (by omega : 1024 * 2 ^ LayoutOf.log2CeilN (25 * s) < 2 ^ 64)
    (by decide : 9223372036854775801 < 2 ^ 64), decide_eq_true (by omega : 1024 * 2 ^ LayoutOf.log2CeilN (25 * s) <
    9223372036854775801)]
  decide

/-- `slots - 1 < 2^53`: the allocation is not empty. -/
theorem x53 [Labels] (E : Env) {s : Nat} (hr : E.regs .rax = BitVec.ofNat 64 (25 * s - 1)) (hs : 25 * s ≤ 2 ^ 40) :
    (SBool.cmp .eq .W64 (.bin .shr .W64 (.reg .rax) (.lit 53)) (.lit 0)).eval E = true := by
  simp only [SBool.eval, ev_bin, ev_reg, ev_lit, hr, shr53 (by omega : 25 * s - 1 < 2 ^ 53)]
  decide

end

end X86.Pilot.OSW
