module

public import ProverX64V3Clmul.Pool.Leaves.BlockOnes

/-!
# `build_leaves`' trampoline: the copies' numbers

A copy of `n` bytes to `D` (8-aligned) in three parts: the head up to `D`'s next 64-byte boundary,
`h = min n ((64 - D % 64) % 64)` (`head_eval`, from the code's `((D + 56) & -64) - D`), the 64-byte
blocks of the rest `n - h` (`rest & -64`), and its tail (`rest & 56`, `rest % 64`).
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Lin

public section

theorem sub_apply (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem and_mask64 (y : BitVec 64) :
    (BinOp.apply .and .W64 y (BitVec.ofNat 64 mask64)).toNat = y.toNat - y.toNat % 64 := by
  rw [and_apply, BitVec.toNat_and, show (BitVec.ofNat 64 mask64).toNat = 2 ^ 6 * (2 ^ 58 - 1) from rfl,
    nat_and_low (a := 6) (k := 58) y.isLt]
  omega

/-- The bytes up to the next 64-byte boundary. -/
def toAlign (D : Nat) : Nat := (64 - D % 64) % 64

theorem al_val {D : BitVec 64} (h8 : D.toNat % 8 = 0) {s : BitVec 64} (hs : s = D + BitVec.ofNat 64 56) :
    BinOp.apply .sub .W64 (BinOp.apply .and .W64 s (BitVec.ofNat 64 mask64)) D =
      BitVec.ofNat 64 (toAlign D.toNat) := by
  have hst : s.toNat = (D.toNat + 56) % 2 ^ 64 := by rw [hs, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hD := D.isLt
  rw [sub_apply]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, and_mask64, hst, BitVec.toNat_ofNat, toAlign]
  omega

/-- **A head's length** `min n (toAlign D)`, with `D`'s alignment bytes as the code computes them. -/
theorem head_eval [Kraken.Labels] {env : Env} {nS aS : Sym} {n a : Nat} (hn : nS.eval env = BitVec.ofNat 64 n)
    (ha : aS.eval env = BitVec.ofNat 64 a) (hn' : n < 2 ^ 64) (ha' : a < 2 ^ 64) :
    (minS nS aS).eval env = BitVec.ofNat 64 (min n a) := by
  show (if CmpOp.apply .ult .W64 (nS.eval env) (aS.eval env) then nS.eval env else aS.eval env) = _
  rw [hn, ha, ult_ofNat' hn' ha']
  by_cases h : n < a
  · simp only [h, decide_true, ↓reduceIte]; congr 1; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; congr 1; omega

theorem al1_eval [Kraken.Labels] {env : Env} {DS : Sym} {D : BitVec 64} (hD : DS.eval env = D)
    (h8 : D.toNat % 8 = 0) :
    (al1 DS).eval env = BitVec.ofNat 64 (toAlign D.toNat) := by
  show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (DS.eval env) (BitVec.ofNat 64 56))
    (BitVec.ofNat 64 mask64)) (DS.eval env) = _
  rw [hD]; exact al_val h8 (add_apply _ _)

theorem al2_eval [Kraken.Labels] {env : Env} {DS : Sym} {D : BitVec 64} (hD : DS.eval env = D)
    (h8 : D.toNat % 8 = 0) :
    (al2 DS).eval env = BitVec.ofNat 64 (toAlign D.toNat) := by
  show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 56) (DS.eval env))
    (BitVec.ofNat 64 mask64)) (DS.eval env) = _
  rw [hD]; exact al_val h8 (by rw [add_apply, BitVec.add_comm])

theorem alL_eval [Kraken.Labels] {env : Env} {SS BS QS : Sym} {B Q : BitVec 64} (hB : BS.eval env = B)
    (hQ : QS.eval env = Q) (hS : SS.eval env = B + Q) (h8 : (B + Q).toNat % 8 = 0) :
    (alL SS BS QS).eval env = BitVec.ofNat 64 (toAlign (B + Q).toNat) := by
  show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64
    (BitVec.ofNat 64 56) (SS.eval env)) (BitVec.ofNat 64 mask64)) (BS.eval env)) (QS.eval env) = _
  rw [hB, hQ, hS, sub_apply, sub_apply, BitVec.sub_sub, ← sub_apply,
    al_val h8 (s := BinOp.apply .add .W64 (BitVec.ofNat 64 56) (B + Q)) (by rw [add_apply, BitVec.add_comm])]

theorem toAlign_lt (D : Nat) : toAlign D < 64 := by unfold toAlign; omega

/-- The destination plus its head is 64-aligned, when the head is the whole alignment. -/
theorem toAlign_mod8 {D : Nat} (h : D % 8 = 0) : toAlign D % 8 = 0 := by unfold toAlign; omega

/-- The destination plus its head is 64-aligned, when the head is the whole alignment. -/
theorem toAlign_add (D : Nat) : (D + toAlign D) % 64 = 0 := by unfold toAlign; omega

/-- `B ||| h` is `B + h` for `B` a multiple of 64 and `h < 64`. -/
theorem or_add {B h : Nat} (hB : B % 64 = 0) (hBl : B < 2 ^ 64) (hh : h < 64) :
    BinOp.apply .or .W64 (BitVec.ofNat 64 B) (BitVec.ofNat 64 h) = BitVec.ofNat 64 (h + B) := by
  rw [or_apply]
  apply BitVec.eq_of_toNat_eq
  have hB' : B = 2 ^ 6 * (B / 2 ^ 6) := by
    have := Nat.div_add_mod B 64; rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega
  rw [BitVec.toNat_or, toNat_ofNat_lt hBl, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), hB',
    ← Nat.two_pow_add_eq_or_of_lt (show h < 2 ^ 6 by simpa using hh)]
  omega

/-- A rest's 64-byte blocks. -/
theorem and64_ofNat {r : Nat} (hr : r < 2 ^ 64) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 mask64) = BitVec.ofNat 64 (r - r % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_mask64, toNat_ofNat_lt hr, toNat_ofNat_lt (by omega)]

/-- A rest's tail, `rest & 56` in 32 bits, for an 8-aligned rest. -/
theorem and56_ofNat {r : Nat} (hr : r < 2 ^ 32) (h8 : r % 8 = 0) :
    BinOp.apply .and .W32 (BitVec.ofNat 64 r) (BitVec.ofNat 64 56) = BitVec.ofNat 64 (r % 64) := by
  rw [and32_apply _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide), toNat_ofNat_lt (by omega)]
  have e : r &&& 56 = (r % 64) &&& 56 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod r 6, Nat.and_assoc]
    rfl
  rw [e, show (56 : Nat) = 2 ^ 3 * (2 ^ 3 - 1) from rfl, nat_and_low (a := 3) (k := 3) (by omega)]
  omega

end

end ProverX64V3Clmul.Pool.Leaves
