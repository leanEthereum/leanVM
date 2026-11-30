module

public import X86.Pilot.AHxAfWalks
public import X86.Sym.LaneSimp
public import X86.Sym.Gf2

/-!
# `apply_hint`, arm 1: the span and the overflow test as the binary computes them

`spanB x a`: the low 64 bits of `x * a` in `F64` as `vpclmulqdq` and the reduction compute them (`hiB`, `loB` the
carry-less product's halves, `tB` the fold of the high half); `sp_eval`: the walks' `spS`. `ov_eval`: the walks'
`ovS` is `2^32 <= size * n + tail`, `checked_mul` and `checked_add` on `u32`.
-/

namespace X86.Pilot.AHxAf

open X86.Sym

@[expose] public section

def hiB (x a : BitVec 64) : BitVec 64 := (BitVec.clmul x a).extractLsb' 64 64
def loB (x a : BitVec 64) : BitVec 64 := (BitVec.clmul x a).extractLsb' 0 64

def tB (h : BitVec 64) : BitVec 64 :=
  BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .shr .W64 h (BitVec.ofNat 64 60)) h)
    (BinOp.apply .xor .W64 (BinOp.apply .shr .W64 h (BitVec.ofNat 64 61))
      (BinOp.apply .shr .W64 h (BitVec.ofNat 64 63)))

/-- The span `x * a` as the binary computes it. -/
def spanB (x a : BitVec 64) : BitVec 64 :=
  BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .xor .W64
    (BinOp.apply .shl .W64 (tB (hiB x a)) (BitVec.ofNat 64 4))
      (BinOp.apply .mul .W64 (tB (hiB x a)) (BitVec.ofNat 64 8)))
    (BinOp.apply .xor .W64 (BinOp.apply .add .W64 (tB (hiB x a)) (tB (hiB x a))) (loB x a))) (tB (hiB x a))

section
variable [Labels] (E : Env)

theorem cl_lane (i : Nat) (hi : i < 2) :
    (clS.eval E).extractLsb' (64 * i) 64 =
      (BitVec.clmul (E.regs .rdx) ((Sym.load 0 56 8).eval E)).extractLsb' (64 * i) 64 := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp only [clS, VSym.eval, VBin.apply]
  all_goals lane_simp
  all_goals rfl

theorem sp_eval : spS.eval E = spanB (E.regs .rdx) ((Sym.load 0 56 8).eval E) := by
  have h1 := cl_lane E 1 (by decide)
  have h0 := cl_lane E 0 (by decide)
  simp only [spS, tS, hiS, loS, Sym.eval]
  rw [h1, h0]
  rfl

end

theorem mulC32 {a n : Nat} (ha : a < 2 ^ 32) (hn : n < 2 ^ 32) :
    CmpOp.apply .mulC .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 n) = decide (2 ^ 32 ≤ a * n) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.unsigned, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a % 2 ^ 64 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show n % 2 ^ 64 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), ← Int.natCast_mul]
  rcases Nat.lt_or_ge (a * n) (2 ^ 32) with h | h
  · rw [Nat.mod_eq_of_lt h]; simp; omega
  · simp [h]; omega

theorem addC32 {t p : Nat} (ht : t < 2 ^ 32) (hp : p < 2 ^ 32) :
    CmpOp.apply .addC .W32 (BitVec.ofNat 64 t) (BitVec.ofNat 64 p) = decide (2 ^ 32 ≤ t + p) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.unsigned, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show t % 2 ^ 64 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show p % 2 ^ 64 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show p < 2 ^ 64 by omega), ← Int.natCast_add]
  rcases Nat.lt_or_ge (t + p) (2 ^ 32) with h | h
  · rw [Nat.mod_eq_of_lt h]; simp; omega
  · simp [h]; omega

theorem flags8 (u v : Bool) (x y : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 x (if u then BitVec.ofNat 64 1 else
      BitVec.ofNat 64 0)) (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x (if u then BitVec.ofNat 64 1 else
      BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 y (if v then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))))
      (BitVec.ofNat 64 1) = (u || v) := by
  cases u <;> cases v <;> simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow] <;> decide

/-- **The overflow test**: `size * n + tail` past `u32`. -/
theorem ov_eval [Labels] {E : Env} {a n t : Nat} (ha : a < 2 ^ 32) (hn : n < 2 ^ 32) (ht : t < 2 ^ 32)
    (h24 : (Sym.load 0 24 4).eval E = BitVec.ofNat 64 a) (hdx : E.regs .rdx = BitVec.ofNat 64 n)
    (h13 : E.regs .r13 = BitVec.ofNat 64 t) : ovS.eval E = decide (2 ^ 32 ≤ a * n + t) := by
  have hpr : prS.eval E = BitVec.ofNat 64 (a * n % 2 ^ 32) := by
    show BinOp.apply .mul .W32 ((Sym.load 0 24 4).eval E) (E.regs .rdx) = _
    rw [h24, hdx]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show a % 2 ^ 64 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show n % 2 ^ 64 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  have hc : (SBool.cmp .addC .W32 (.reg .r13) prS).eval E = decide (2 ^ 32 ≤ t + a * n % 2 ^ 32) := by
    show CmpOp.apply .addC .W32 (E.regs .r13) (prS.eval E) = _
    rw [h13, hpr]
    exact addC32 ht (Nat.mod_lt _ (by decide))
  have hf : (SBool.cmp .mulC .W32 (.load 0 24 4) (.reg .rdx)).eval E = decide (2 ^ 32 ≤ a * n) := by
    show CmpOp.apply .mulC .W32 ((Sym.load 0 24 4).eval E) (E.regs .rdx) = _
    rw [h24, hdx]
    exact mulC32 ha hn
  show CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 (dS.eval E) (BinOp.apply .or .W8 (dS.eval E) (fS.eval E)))
    (BitVec.ofNat 64 1) = _
  simp only [dS, fS, cS, Sym.eval, hc, hf]
  rw [flags8]
  rcases Nat.lt_or_ge (a * n) (2 ^ 32) with h | h
  · rw [Nat.mod_eq_of_lt h]; simp [show ¬2 ^ 32 ≤ a * n by omega]; omega
  · have : 2 ^ 32 ≤ a * n + t := by omega
    simp [h, this]

end

end X86.Pilot.AHxAf
