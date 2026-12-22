module

public import ProverAsm.Commit.X64.Merkle.Bits

/-!
# The values the walks of `MerkleBuilder::new` compute

The symbolic values the cuts' ghosts take (`cutS`, `lenS`, `bytesS`, ...), as numbers of the arguments: the
cut (`cutOf`), the nodes' length (`lenOf`).
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `num_leaves ≥ CUT_FROM`, a byte. -/
def bigS : Sym := .ite (.not (.cmp .ult .W64 (.var 4) (.lit 4096))) (.lit 1) (.lit 0)

/-- The cut, `4` or `0` (ESI). -/
def cutS : Sym :=
  .bin .shl .W32 (.bin .merge .W8 (.lit 0) (.un .trunc .W8 (.bin .merge .W8 (.var 0) bigS))) (.lit 2)

/-- The nodes' length, `(2N >> cut) - 1` (R15). -/
def lenS : Sym := .bin .sub .W64 (.bin .shr .W64 (.bin .add .W64 (.var 4) (.var 4)) cutS) (.lit 1)

/-- The nodes' bytes (RBP). -/
def bytesS : Sym := .bin .shl .W64 lenS (.lit 5)

/-- The nodes' bytes are zero (the branch to the dangling buffer). -/
def bytesZ : SBool := .cmp .eq .W64 (.bin .and .W64 bytesS bytesS) (.lit 0)

/-- The capacity check passes: the length below `2^59`, the bytes below `2^63`. -/
def capOk : SBool :=
  .not (.cmp .eq .W8 (.bin .and .W8
    (.bin .merge .W8 (.bin .shr .W64 lenS (.lit 59))
      (.ite (.cmp .eq .W64 (.bin .shr .W64 lenS (.lit 59)) (.lit 0)) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.un .popcnt .W64 (.var 4))
      (.ite (.not (.msb .W64 (.bin .and .W64 bytesS bytesS))) (.lit 1) (.lit 0)))) (.lit 0))

/-- `num_leaves` is not a power of two. -/
def notPow2 : SBool := .not (.cmp .eq .W32 (.un .popcnt .W64 (.var 4)) (.lit 1))

/-- The cut of `n` leaves. -/
def cutOf (n : Nat) : Nat := if 4096 ≤ n then 4 else 0

/-- The nodes' length of `n` leaves. -/
def lenOf (n : Nat) : Nat := (2 * n) >>> cutOf n - 1

end

public section

theorem toNat_replaceLow8 (x : BitVec 64) (y : BitVec 8) :
    (x.replaceLow y).toNat = x.toNat / 256 * 256 + y.toNat := by
  unfold BitVec.replaceLow BitVec.drop
  rw [BitVec.toNat_setWidth]
  change ((BitVec.extractLsb' 8 (64 - 8) x) ++ y).toNat % 2 ^ 64 = _
  rw [BitVec.toNat_append, BitVec.extractLsb'_toNat]
  have := y.isLt
  have := x.isLt
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

@[simp] theorem low8_replaceLow (x : BitVec 64) (y : BitVec 8) : low .W8 (x.replaceLow y) = y := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_low, toNat_replaceLow8]
  have := y.isLt
  simp only [Width.bits]
  omega

variable [Kraken.Labels] {env : Env} {N : BitVec 64}

theorem cutS_eval (hN : env.vars 4 = N) : (cutS.eval env).toNat = cutOf N.toNat := by
  unfold cutOf
  by_cases h : 4096 ≤ N.toNat
  · have hc : (bigS.eval env) = 1#64 := by
      simp [bigS, Sym.eval, SBool.eval, CmpOp.apply, hN, BitVec.ult, low_W64]
      omega
    simp only [cutS, Sym.eval, UnOp.apply, BinOp.apply, hc, h, ↓reduceIte]
    simp [toNat_ext, toNat_low, toNat_replaceLow8, shiftCount, shiftMask, Width.bits]
  · have hc : (bigS.eval env) = 0#64 := by
      simp [bigS, Sym.eval, SBool.eval, CmpOp.apply, hN, BitVec.ult, low_W64]
      omega
    simp only [cutS, Sym.eval, UnOp.apply, BinOp.apply, hc, h, ↓reduceIte]
    simp [toNat_ext, toNat_low, toNat_replaceLow8, shiftCount, shiftMask, Width.bits]

theorem cpop_of_notPow2 (hN : env.vars 4 = N) (h : notPow2.eval env = false) : N.cpop.toNat = 1 := by
  simp only [notPow2, SBool.eval, CmpOp.apply, Sym.eval, UnOp.apply, hN, Bool.not_eq_false',
    beq_iff_eq] at h
  have h1 := congrArg BitVec.toNat h
  have h2 := BitVec.toNat_cpop_le N
  simp only [toNat_low, toNat_ext, low_W64, Width.bits] at h1
  simp at h1
  omega

/-- **The first assertions**: `num_leaves` a power of two `2^kk`, `kk ≤ 62` (the capacity check), and the
nodes' length and bytes, without a wrap. -/
theorem condsEA (hN : env.vars 4 = N) (h2 : capOk.eval env = true)
    (h3 : notPow2.eval env = false) :
    ∃ kk, N.toNat = 2 ^ kk ∧ kk ≤ 62 ∧ (lenS.eval env).toNat = lenOf N.toNat ∧
      (bytesS.eval env).toNat = 32 * lenOf N.toNat ∧ 0 < lenOf N.toNat ∧ lenOf N.toNat < 2 ^ 59 := by
  obtain ⟨kk, hkk, hpow⟩ := toNat_of_cpop_one (cpop_of_notPow2 hN h3)
  have hc := cutS_eval hN
  have hshift : shiftCount .W64 (cutS.eval env) = cutOf N.toNat := by
    unfold shiftCount shiftMask
    rw [toNat_low, hc]
    unfold cutOf; split <;> rfl
  have hlenE : lenS.eval env = (N + N) >>> cutOf N.toNat - 1#64 := by
    simp only [lenS, Sym.eval, BinOp.apply, hN, low_W64, ext_W64, hshift]
    rfl
  have hbytesE : bytesS.eval env = lenS.eval env <<< 5 := by
    simp only [bytesS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  have h62 : kk ≤ 62 := by
    refine Classical.byContradiction fun hk => ?_
    have hN0 : N + N = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hpow, show kk = 63 by omega]
      rfl
    have hl : lenS.eval env = BitVec.allOnes 64 := by
      rw [hlenE, hN0]; unfold cutOf; split <;> rfl
    have h59 : (lenS.eval env).ushiftRight (shiftCount .W64 (BitVec.ofNat 64 59)) = 31#64 := by
      rw [hl]; decide
    simp only [capOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, h59] at h2
    revert h2
    generalize (Sym.eval env (.un .popcnt .W64 (.var 4))) = z
    intro h2
    simp at h2
  have hpow2 : 2 ^ kk ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) h62
  have hpos := Nat.two_pow_pos kk
  have hNN : (N + N).toNat = 2 * N.toNat := by
    rw [BitVec.toNat_add, hpow]; omega
  have hcases : (cutOf N.toNat = 4 ∧ 4096 ≤ N.toNat) ∨ (cutOf N.toNat = 0 ∧ N.toNat < 4096) := by
    unfold cutOf; split <;> omega
  have hlen : (lenS.eval env).toNat = lenOf N.toNat ∧ 0 < lenOf N.toNat ∧ lenOf N.toNat < 2 ^ 59 := by
    rw [hlenE]
    unfold lenOf
    rcases hcases with ⟨hc4, hb⟩ | ⟨hc0, hb⟩
    · rw [hc4, BitVec.toNat_sub, BitVec.toNat_ushiftRight, hNN, Nat.shiftRight_eq_div_pow]
      simp only [BitVec.toNat_ofNat]
      omega
    · rw [hc0, BitVec.toNat_sub, BitVec.toNat_ushiftRight, hNN, Nat.shiftRight_eq_div_pow]
      simp only [BitVec.toNat_ofNat]
      omega
  refine ⟨kk, hpow, h62, hlen.1, ?_, hlen.2⟩
  rw [hbytesE, BitVec.toNat_shiftLeft, hlen.1]
  have := hlen.2.2
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

end

end ProverAsm.Commit.X64.Merkle
