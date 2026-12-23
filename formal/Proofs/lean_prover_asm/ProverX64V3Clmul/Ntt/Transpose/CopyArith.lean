module

public import ProverX64V3Clmul.Ntt.Transpose.CopyOne

/-!
# `transpose_lane_major`'s task closure: the stream copy out's values

With `stream` the copy out copies the tile's first `firstOf` bytes, up to the output's next 64-byte
boundary (`gapOf`) or the tile's end, by `memcpy`; then the rest's 64-byte blocks; then the rest's
last `rest % 64` bytes by `memcpy`. The output word-aligned makes every count a multiple of `8`, so
the last count, the rest masked by `56`, is the rest modulo `64`.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The bytes from `D` to the next 64-byte boundary. -/
def gapOf (D : Nat) : Nat := (64 - D % 64) % 64

/-- The bytes of a tile of `B` bytes at `D` the first `memcpy` copies. -/
def firstOf (D B : Nat) : Nat := min B (gapOf D)

end

public section

theorem or64 {a b : Nat} (ha : a % 64 = 0) (hb : b < 64) : a ||| b = a + b := by
  rw [show a = 2 ^ 6 * (a / 64) by omega, ← Nat.two_pow_add_eq_or_of_lt (by simpa using hb)]

/-- Clearing a word's low six bits. -/
theorem and_m64 {y : Nat} (hy : y < 2 ^ 64) : y &&& 18446744073709551552 = y - y % 64 := by
  have h1 : (y &&& 18446744073709551552) % 64 = 0 := by
    rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc,
      show 18446744073709551552 &&& (2 ^ 6 - 1) = 0 by decide, Nat.and_zero]
  have h2 : y = (y &&& 18446744073709551552) ||| y % 64 := by
    conv_lhs => rw [← Nat.mod_eq_of_lt hy, ← Nat.and_two_pow_sub_one_eq_mod,
      show 2 ^ 64 - 1 = 18446744073709551552 ||| (2 ^ 6 - 1) by decide, Nat.and_or_distrib_left,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [or64 h1 (Nat.mod_lt _ (by decide))] at h2
  omega

/-- A multiple of `8` masked by `56`: its remainder by `64`. -/
theorem and56 {n : Nat} (h : n % 8 = 0) : n &&& 56 = n % 64 := by
  rw [show n % 64 = n % 2 ^ 6 from rfl, ← Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 6 - 1 = 56 ||| 7 from rfl,
    Nat.and_or_distrib_left, show 7 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show n % 2 ^ 3 = 0 from h, Nat.or_zero]

theorem firstOf_le (D B : Nat) : firstOf D B ≤ B := Nat.min_le_left _ _

theorem firstOf_lt (D B : Nat) : firstOf D B < 64 := by
  unfold firstOf gapOf; omega

theorem firstOf_mod (D B : Nat) (hD : D % 8 = 0) (hB : B % 8 = 0) : firstOf D B % 8 = 0 := by
  unfold firstOf gapOf; omega

/-- Past the first bytes, when any of the tile is left, the output is 64-aligned. -/
theorem firstOf_align {D B : Nat} (h : firstOf D B < B) : (D + firstOf D B) % 64 = 0 := by
  unfold firstOf gapOf at *; omega

section
variable [Kraken.Labels]

/-- The output's next 64-byte boundary, as `memcpy`'s first count computes it. -/
@[expose] def gapS : Sym :=
  .bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.var 44) (.lit 56)) (.lit 18446744073709551552)) (.var 44)

theorem gap_eval {env : Env} {dst : BitVec 64} (h44 : (Sym.var 44).eval env = dst)
    (ha : dst.toNat % 8 = 0) : gapS.eval env = BitVec.ofNat 64 (gapOf dst.toNat) := by
  have h44' : env.vars 44 = dst := h44
  have e : gapS.eval env = ((dst + BitVec.ofNat 64 56) &&& BitVec.ofNat 64 18446744073709551552) - dst := by
    simp only [gapS, Sym.eval, BinOp.apply, low_W64, ext_W64, h44']
  rw [e]
  apply BitVec.eq_of_toNat_eq
  have hd := dst.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, and_m64 (Nat.mod_lt _ (by decide))]
  unfold gapOf
  rw [Nat.mod_eq_of_lt (show (64 - dst.toNat % 64) % 64 < 2 ^ 64 by omega)]
  omega

/-- `memcpy`'s first count. -/
theorem v60_eval {env : Env} {dst : BitVec 64} {chunk : Nat} (h43 : (Sym.var 43).eval env = BitVec.ofNat 64 chunk)
    (h44 : (Sym.var 44).eval env = dst) (ha : dst.toNat % 8 = 0) (hB : 8 * chunk < 2 ^ 64) :
    v60S.eval env = BitVec.ofNat 64 (firstOf dst.toNat (8 * chunk)) := by
  have e1 := shl3_eval (env := env) h43
  have e2 := gap_eval h44 ha
  have e : v60S.eval env = if (SBool.cmp .ult .W64 (.bin .shl .W64 (.var 43) (.lit 3)) gapS).eval env
      then (Sym.bin .shl .W64 (.var 43) (.lit 3)).eval env else gapS.eval env := rfl
  rw [e]
  simp only [SBool.eval, CmpOp.apply, low_W64, e1, e2, BitVec.ult, decide_eq_true_eq,
    BitVec.toNat_ofNat]
  have hg : gapOf dst.toNat < 64 := by unfold gapOf; omega
  rw [Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt (show gapOf dst.toNat < 2 ^ 64 by omega)]
  unfold firstOf
  split <;> congr 1 <;> omega

/-- The rest past the first `memcpy`. -/
theorem v61_eval {env : Env} {dst : BitVec 64} {chunk : Nat} (h43 : (Sym.var 43).eval env = BitVec.ofNat 64 chunk)
    (h44 : (Sym.var 44).eval env = dst) (ha : dst.toNat % 8 = 0) (hB : 8 * chunk < 2 ^ 64) :
    v61S.eval env = BitVec.ofNat 64 (8 * chunk - firstOf dst.toNat (8 * chunk)) := by
  have e : v61S.eval env = (Sym.bin .shl .W64 (.var 43) (.lit 3)).eval env - v60S.eval env := by
    simp only [v61S, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  rw [e, shl3_eval h43, v60_eval h43 h44 ha hB, ofNat_sub_ofNat (firstOf_le _ _) hB]

/-- The rest's 64-byte blocks. -/
theorem v66_eval {env : Env} {r : Nat} (h61 : (Sym.var 61).eval env = BitVec.ofNat 64 r) (hr : r < 2 ^ 64) :
    v66S.eval env = BitVec.ofNat 64 (r - r % 64) := by
  have h61' : env.vars 61 = BitVec.ofNat 64 r := h61
  have e : v66S.eval env = BitVec.ofNat 64 r &&& BitVec.ofNat 64 18446744073709551552 := by
    simp only [v66S, Sym.eval, BinOp.apply, low_W64, ext_W64, h61']
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr,
    show 18446744073709551552 % 2 ^ 64 = 18446744073709551552 from rfl, and_m64 hr,
    Nat.mod_eq_of_lt (show r - r % 64 < 2 ^ 64 by omega)]

/-- The last `memcpy`'s addresses: past the first bytes and the blocks. -/
theorem vLast_eval {env : Env} {v : Sym} {R n1 base : Nat} (hv : v.eval env = BitVec.ofNat 64 R)
    (h60 : (Sym.var 60).eval env = BitVec.ofNat 64 n1) (hR : R % 64 = 0) (hn1 : n1 < 64)
    (hlt : R + n1 < 2 ^ 64) :
    (vLastS v base).eval env = (Sym.var base).eval env + BitVec.ofNat 64 (R + n1) := by
  have h60' : env.vars 60 = BitVec.ofNat 64 n1 := h60
  have e : (vLastS v base).eval env = (BitVec.ofNat 64 R ||| BitVec.ofNat 64 n1) + (Sym.var base).eval env := by
    simp only [vLastS, Sym.eval, BinOp.apply, low_W64, ext_W64, hv, h60']
  rw [e, BitVec.add_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt, or64 hR hn1]

/-- The last `memcpy`'s count. -/
theorem vTail_eval {env : Env} {r : Nat} (h61 : (Sym.var 61).eval env = BitVec.ofNat 64 r) (hr : r < 2 ^ 64)
    (h8 : r % 8 = 0) : (vTailS.eval env).toNat = r % 64 := by
  have h61' : env.vars 61 = BitVec.ofNat 64 r := h61
  simp only [vTailS, Sym.eval, BinOp.apply, h61']
  simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (56 : Nat) % 2 ^ 64 % 2 ^ Width.W32.bits = 56 from rfl, Nat.mod_eq_of_lt hr]
  have hb : Width.W32.bits = 32 := rfl
  rw [hb, and56 (by omega)]
  omega

end

end

end ProverX64V3Clmul.Ntt.Transpose
