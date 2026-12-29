module

public import ProverX64V3Clmul.Shim.DecodeHint.ArmKit

/-!
# `decode_hint`'s arms with an extra check: their arithmetic

The ghosts at `chk` of `FieldLimbs` (kind `13`) and `WindowsExp` (`12`); the length check, the
windows' sum, `DigitDecomposeExp`'s stored words. No `2^64` literal reaches `omega` or `decide`.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Start (DecodeHintPre)
open ProverX64V3Clmul.Shim.Callees (NoH objAddrs)
open ProverX64V3Clmul.Shim.DecodeOp (toNat_trunc32 eval_orhl_lo eval_orhl_hi eval_lohi_lo eval_lohi_hi)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

@[expose] public section

/-- A destination's word as the code builds it: word `3` low, word `4` high. -/
def destSym : Sym :=
  .bin .or .W64 (.un .trunc .W32 (.bin .or .W64 (.bin .shl .W64 (.load 3 32 8) (.lit 32))
    (.load 3 24 8))) (.bin .shl .W64 (.load 3 32 8) (.lit 32))

/-- `FieldLimbs`'s ghosts at `chk`. -/
def σ13A : List (Nat × Sym) :=
  [(22, .lit 0), (23, .load 3 16 8), (24, .load 3 24 8), (25, .load 3 32 8), (26, .reg .rdi),
    (27, .lit 0), (28, .lit 40), (29, .lit 13)]

/-- `WindowsExp`'s ghosts at `chk`. -/
def σ12A : List (Nat × Sym) :=
  [(22, destSym), (23, .load 3 16 8), (24, .load 3 40 8), (25, .load 3 48 8), (26, .load 3 56 8),
    (27, .load 3 64 8), (28, .lit 72), (29, .lit 12)]

end

public section

/-! ## Arithmetic of the checks -/

theorem lt32_64 : 2 ^ 32 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)

/-- `x - 1` in 32 bits. -/
theorem dec32 (n : Nat) :
    (n + (2 ^ 64 - 1)) % 2 ^ 64 % 2 ^ 32 = (n + (2 ^ 32 - 1)) % 2 ^ 32 := by
  -- `2^64 - 1 = (2^32 - 1) + 2^32 · (2^32 - 1)`, with `2^32` a variable
  have h64 : 2 ^ 64 - 1 = (2 ^ 32 - 1) + 2 ^ 32 * (2 ^ 32 - 1) := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by rw [← Nat.pow_add]]
    obtain ⟨u, hu⟩ : ∃ u, 2 ^ 32 = u + 1 := ⟨2 ^ 32 - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
    rw [hu, Nat.add_sub_cancel]
    refine Nat.sub_eq_of_eq_add ?_
    rw [Nat.mul_add_one, ← Nat.add_assoc, Nat.add_comm ((u + 1) * u) u]
  rw [h64, ← Nat.add_assoc, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 32 ≤ 64)),
    Nat.add_mul_mod_self_left]

theorem eval_ult32 [Kraken.Labels] (E : Env) (a : Sym) {n : Nat} (hn : n < 2 ^ 32) :
    (SBool.cmp .ult .W32 a (.lit n)).eval E = decide ((a.eval E).toNat % 2 ^ 32 < n) := by
  show ((low .W32 (a.eval E)).ult (low .W32 (BitVec.ofNat 64 n))) = _
  simp only [low, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hn lt32_64), Nat.mod_eq_of_lt hn]

/-- `x - 1 < 3` in 32 bits: `x` from `1` to `3`. -/
theorem dec32_lt3 (n : Nat) :
    (n + (2 ^ 32 - 1)) % 2 ^ 32 < 3 ↔ 1 ≤ n % 2 ^ 32 ∧ n % 2 ^ 32 ≤ 3 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 2 ^ 32 - 1 < 2 ^ 32 from Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)]
  have hr := Nat.mod_lt n (Nat.two_pow_pos 32)
  generalize n % 2 ^ 32 = r at hr ⊢
  obtain _ | s := r
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)]
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h.1 (by decide)⟩
  · rw [show s + 1 + (2 ^ 32 - 1) = s + 2 ^ 32 from by rw [Nat.add_assoc, Nat.add_sub_cancel' (Nat.two_pow_pos _)],
      Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hr)]
    omega

/-- **`FieldLimbs`'s length check** `(len - 1) as u32 < 3`, the walk's `-1` the literal `N`
(`2^64 - 1`), kept a variable so that the kernel never evaluates it. -/
theorem len_check [Kraken.Labels] (E : Env) (a : Sym) {N : Nat} (hN : N = 2 ^ 64 - 1) :
    (SBool.cmp .ult .W32 (.un .trunc .W32 (.bin .add .W64 a (.lit N))) (.lit 3)).eval E =
      decide (1 ≤ (a.eval E).toNat % 2 ^ 32 ∧ (a.eval E).toNat % 2 ^ 32 ≤ 3) := by
  rw [eval_ult32 _ _ (by decide), toNat_trunc32, Nat.mod_mod]
  have hlt : N < 2 ^ 64 := hN ▸ Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos
  have : ((Sym.bin .add .W64 a (.lit N)).eval E).toNat = ((a.eval E).toNat + (2 ^ 64 - 1)) % 2 ^ 64 := by
    show (BinOp.apply .add .W64 (a.eval E) (BitVec.ofNat 64 N)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt, hN]
  rw [this, dec32, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  exact dec32_lt3 _

/-- `x + y · z` of three words below `2^32` does not wrap. -/
theorem win_sum [Kraken.Labels] (E : Env) (x y z : Sym) (hx : (x.eval E).toNat < 2 ^ 32)
    (hy : (y.eval E).toNat < 2 ^ 32) (hz : (z.eval E).toNat < 2 ^ 32) :
    ((Sym.bin .add .W64 x (.bin .mul .W64 y z)).eval E).toNat =
      (x.eval E).toNat + (z.eval E).toNat * (y.eval E).toNat := by
  show (BinOp.apply .add .W64 (x.eval E) (BinOp.apply .mul .W64 (y.eval E) (z.eval E))).toNat = _
  -- `y · z ≤ y · 2^32`, so `x + y · z < 2^64` as two halves
  have hs : (x.eval E).toNat + (y.eval E).toNat * (z.eval E).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_lt hz)) _)
      (lt64_of_halves hx hy)
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hs), Nat.mod_eq_of_lt hs,
    Nat.mul_comm]

/-- **The destination's word**: word `3` its low half, word `4` its high. -/
theorem destSym_lo [Kraken.Labels] (E : Env) :
    (destSym.eval E).toNat % 2 ^ 32 = ((Sym.load 3 24 8).eval E).toNat % 2 ^ 32 := by
  unfold destSym
  rw [eval_lohi_lo, eval_orhl_lo]

theorem destSym_hi [Kraken.Labels] (E : Env) :
    (destSym.eval E).toNat / 2 ^ 32 % 2 ^ 32 = ((Sym.load 3 32 8).eval E).toNat % 2 ^ 32 := by
  unfold destSym
  rw [eval_lohi_hi]

/-- A `Some` start cell's word: `1` low, the cell high. -/
theorem someSym_lo [Kraken.Labels] (E : Env) (b : Sym) :
    ((Sym.bin .or .W64 (.lit 1) (.bin .shl .W64 b (.lit 32))).eval E).toNat % 2 ^ 32 = 1 := by
  have := eval_orhl_lo E (.lit 1) b
  rw [show (Sym.bin .or .W64 (.lit 1) (.bin .shl .W64 b (.lit 32))).eval E =
    (Sym.bin .or .W64 (.bin .shl .W64 b (.lit 32)) (.lit 1)).eval E from by
      show BinOp.apply .or .W64 _ _ = BinOp.apply .or .W64 _ _
      simp only [BinOp.apply, BitVec.or_comm]]
  rw [this]
  rfl

theorem someSym_hi [Kraken.Labels] (E : Env) (b : Sym) :
    ((Sym.bin .or .W64 (.lit 1) (.bin .shl .W64 b (.lit 32))).eval E).toNat / 2 ^ 32 % 2 ^ 32 =
      (b.eval E).toNat % 2 ^ 32 := by
  have := eval_orhl_hi E (.lit 1) b (by show (BitVec.ofNat 64 1).toNat < 2 ^ 32; decide)
  rw [show (Sym.bin .or .W64 (.lit 1) (.bin .shl .W64 b (.lit 32))).eval E =
    (Sym.bin .or .W64 (.bin .shl .W64 b (.lit 32)) (.lit 1)).eval E from by
      show BinOp.apply .or .W64 _ _ = BinOp.apply .or .W64 _ _
      simp only [BinOp.apply, BitVec.or_comm]]
  exact this

theorem lit_mod32 [Kraken.Labels] (E : Env) (n : Nat) (h : n < 2 ^ 32 := by decide) :
    ((Sym.lit n).eval E).toNat % 2 ^ 32 = n := by
  show (BitVec.ofNat 64 n).toNat % 2 ^ 32 = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h lt32_64), Nat.mod_eq_of_lt h]

theorem trunc_mod [Kraken.Labels] (E : Env) (a : Sym) {x : Nat} (ha : (a.eval E).toNat = x)
    (hx : x < 2 ^ 32) : ((Sym.un .trunc .W32 a).eval E).toNat % 2 ^ 32 = x := by
  rw [toNat_trunc32, Nat.mod_mod, ha, Nat.mod_eq_of_lt hx]

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k Sf : Nat} {g : Nat → BitVec 64} {st : MachineState}


theorem wmod {E : Env} (hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval E).toNat = w m0 (o / 8))
    (j : Nat) (hj : j < 11 := by decide) (hw : w m0 j < 2 ^ 32) :
    ((Sym.load 3 (8 * j) 8).eval E).toNat % 2 ^ 32 = w m0 j := by
  rw [hR (8 * j) (by omega) (by omega), show 8 * j / 8 = j by omega]; exact Nat.mod_eq_of_lt hw

end

end ProverX64V3Clmul.Shim.DecodeHint
