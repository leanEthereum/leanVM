module

public import ProverAsm.Witness.X64.Lanes.Loop
public import ProverAsm.Runtime.Bytes

/-!
# The commit's walks, their leaves and their arithmetic

The leaves of the commit's walks (`ProverAsm.Witness.X64.Lanes.CommitWalks`), as symbolic values
(`dS` the destination, `hS` its distance `h` to the next 64-byte boundary, `bS` the loop's bound,
...) checked against the walks by the kernel, and the arithmetic of their values: with `D` the
destination (no wrap over its 512 bytes), `h = hOf D`, the aligned destination `D + h`, the loop's
bound `bOf h = (512 - h) / 64 · 64` and the tail `(512 - h) mod 64`.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1

@[expose] public section

/-- The distance of `d` to the next multiple of 64. -/
def hOf (d : Nat) : Nat := (64 - d % 64) % 64

/-- The loop's bound for a distance `h`. -/
def bOf (h : Nat) : Nat := (512 - h) / 64 * 64

end

public section

/-! ## Arithmetic -/

theorem and_m64 (x : BitVec 64) : (x &&& BitVec.ofNat 64 M64).toNat = x.toNat / 64 * 64 := by
  have hc0 : ∀ i : Fin 64, (BitVec.ofNat 64 M64).getLsbD i = decide (6 ≤ i.val) := by decide
  have h : x &&& BitVec.ofNat 64 M64 = (x >>> 6) <<< 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hc0 ⟨i, hi⟩]
    by_cases h6 : i < 6
    · simp [h6, show ¬ 6 ≤ i by omega]
    · simp [h6, hi, show 6 ≤ i by omega, show 6 + (i - 6) = i by omega]
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

theorem and_m32 (x : BitVec 32) : (x &&& 4294967232#32).toNat = x.toNat / 64 * 64 := by
  have hc0 : ∀ i : Fin 32, (4294967232#32).getLsbD i = decide (6 ≤ i.val) := by decide
  have h : x &&& 4294967232#32 = (x >>> 6) <<< 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hc0 ⟨i, hi⟩]
    by_cases h6 : i < 6
    · simp [h6, show ¬ 6 ≤ i by omega]
    · simp [h6, hi, show 6 ≤ i by omega, show 6 + (i - 6) = i by omega]
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

theorem hOf_lt (d : Nat) : hOf d < 64 := by unfold hOf; omega

theorem hOf_mod (d : Nat) : (d + hOf d) % 64 = 0 := by unfold hOf; omega

theorem hOf_eq (d : Nat) : (d + 63) / 64 * 64 = d + hOf d := by unfold hOf; omega

theorem bOf_le (h : Nat) : bOf h ≤ 512 - h := by unfold bOf; omega

theorem bOf_ge {h : Nat} (hh : h < 64) : 448 ≤ bOf h := by unfold bOf; omega

theorem bOf_mod (h : Nat) : bOf h % 64 = 0 := by unfold bOf; omega

theorem bOf_tail {h : Nat} (hh : h < 64) : (512 - h) % 64 = 512 - h - bOf h := by unfold bOf; omega

theorem or_eq_add {B h : Nat} (hB : B % 64 = 0) (hh : h < 64) : B ||| h = B + h := by
  have := (Nat.shiftLeft_add_eq_or_of_lt (show h < 2 ^ 6 by omega) (B / 64)).symm
  rw [Nat.shiftLeft_eq, show B / 64 * 2 ^ 6 = B by omega] at this
  exact this

section
variable [Kraken.Labels] {env : Env}

theorem eval_shl12 (x : Sym) : (Sym.bin .shl .W64 x (.lit 12)).eval env = x.eval env <<< 12 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl

theorem eval_shl9 (x : Sym) : (Sym.bin .shl .W64 x (.lit 9)).eval env = x.eval env <<< 9 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl

/-- **The distance**: `hS` is `hOf D`, `D` the destination, when its 512 bytes do not wrap. -/
theorem eval_hS {D : BitVec 64} (hd : dS.eval env = D) (hnw : D.toNat + 512 ≤ 2 ^ 64) :
    hS.eval env = BitVec.ofNat 64 (hOf D.toNat) := by
  have hd' : (Sym.bin .add .W64 wS9 baseS).eval env = D := by
    rw [← hd]; simp only [dS, Sym.eval, BinOp.apply, low_W64, ext_W64]; exact BitVec.add_comm _ _
  simp only [hS, Sym.eval, BinOp.apply, low_W64, ext_W64] at hd' ⊢
  rw [hd', hd]
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 63 + D).toNat = D.toNat + 63 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h2 := and_m64 (BitVec.ofNat 64 63 + D)
  rw [h1, hOf_eq] at h2
  rw [BitVec.toNat_sub, h2, BitVec.toNat_ofNat]
  have := hOf_lt D.toNat
  have := D.isLt
  simp only [Width.bits] at *
  omega

/-- **The tail's word**: `tS` is `512 - h`. -/
theorem eval_tS {D : BitVec 64} (hd : dS.eval env = D) (hnw : D.toNat + 512 ≤ 2 ^ 64) :
    tS.eval env = BitVec.ofNat 64 (512 - hOf D.toNat) := by
  simp only [tS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show (hS.eval env) = _ from eval_hS hd hnw]
  apply BitVec.eq_of_toNat_eq
  have := hOf_lt D.toNat
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits] at *
  omega

/-- **The loop's bound**: `bS` is `bOf h`. -/
theorem eval_bS {D : BitVec 64} (hd : dS.eval env = D) (hnw : D.toNat + 512 ≤ 2 ^ 64) :
    bS.eval env = BitVec.ofNat 64 (bOf (hOf D.toNat)) := by
  simp only [bS, Sym.eval, BinOp.apply]
  rw [show (tS.eval env) = _ from eval_tS hd hnw]
  have := hOf_lt D.toNat
  apply BitVec.eq_of_toNat_eq
  rw [Sym.ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hm : Sym.low .W32 (BitVec.ofNat 64 M64) = 4294967232#32 := by decide
  rw [hm, and_m32, Sym.low, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  unfold bOf
  omega

end

end

end ProverAsm.Witness.X64.Lanes
