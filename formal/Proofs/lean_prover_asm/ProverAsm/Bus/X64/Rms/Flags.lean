module

public import ProverAsm.Bus.X64.FoldWindow.Inv

/-!
# `round_message_scalar`'s window: the runs' iterator's flags

The runs' loop keeps `Peekable`'s state in two bytes: the peek's flag (R9, the frame's 176) and
whether the cursor was at the runs' end (the frame's 11). At a run's end the cursor moves past the run
read unless it was peeked or the runs were done: `advS`, sixteen bytes exactly when both flags'
low bits are clear (`adv_eval`).
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Bus.X64.FoldWindow (flag flag_merge)

@[expose] public section

/-- The peek's flag `x` or'ed with the done byte `c`, its low byte. -/
def orS (x c : Sym) : Sym := .bin .merge .W8 x (.bin BinOp.or .W8 x (.un (UnOp.bytes 0 1) .W64 c))

/-- The cursor `cur` moved past the run read unless `x`'s or `c`'s low bit is set. -/
def advS (x c cur : Sym) : Sym :=
  .bin .add .W64 (.bin .shl .W32 (.bin .and .W32 (.un (UnOp.zext .W8) .W32
    (.bin .merge .W8 (orS x c) (.un .not .W8 (orS x c)))) (.lit 1)) (.lit 4)) cur

end

public section

theorem flag_lt (x : BitVec 64) : flag x < 256 := Nat.mod_lt _ (by decide)

theorem flag_or (x y : BitVec 64) : flag (BinOp.apply .or .W8 x y) = flag x ||| flag y := by
  unfold flag
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_or, Width.bits]
  have h1 : x.toNat % 2 ^ 8 ||| y.toNat % 2 ^ 8 < 2 ^ 8 :=
    Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show _ < 256 from h1)]
  rfl

theorem flag_bytes (x : BitVec 64) : flag (UnOp.apply (.bytes 0 1) .W64 x) = flag x := by
  unfold flag
  simp only [UnOp.apply, Sym.bytesOf, BitVec.toNat_ofNat]
  omega

theorem flag_not (x : BitVec 64) : flag (UnOp.apply .not .W8 x) = 255 - flag x := by
  unfold flag
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_not, Width.bits]
  omega

theorem zext8_toNat (X : BitVec 64) : (UnOp.apply (.zext .W8) .W32 X).toNat = flag X := by
  unfold flag
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

theorem and1_toNat (Y : BitVec 64) : (BinOp.apply .and .W32 Y (BitVec.ofNat 64 1)).toNat = Y.toNat % 2 := by
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, Width.bits, BitVec.toNat_ofNat]
  rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shl4_toNat32 (Z : BitVec 64) (h : Z.toNat < 2) : (BinOp.apply .shl .W32 Z (BitVec.ofNat 64 4)).toNat = 16 * Z.toNat := by
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Width.bits, shiftCount,
    shiftMask, BitVec.toNat_ofNat]
  rw [show (4 % 2 ^ 64 % 2 ^ 8 &&& 31 : Nat) = 4 from rfl, Nat.shiftLeft_eq]
  omega

/-- **The cursor's move.** -/
theorem adv_val (x c cur : BitVec 64) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W32 (BinOp.apply .and .W32 (UnOp.apply (.zext .W8) .W32
      (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 x (BinOp.apply .or .W8 x (UnOp.apply (.bytes 0 1) .W64 c)))
        (UnOp.apply .not .W8 (BinOp.apply .merge .W8 x (BinOp.apply .or .W8 x (UnOp.apply (.bytes 0 1) .W64 c))))))
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 4)) cur =
      cur + BitVec.ofNat 64 (if flag x % 2 = 1 ∨ flag c % 2 = 1 then 0 else 16) := by
  generalize hm : BinOp.apply .merge .W8 x (BinOp.apply .or .W8 x (UnOp.apply (.bytes 0 1) .W64 c)) = m
  have fm : flag m = flag x ||| flag c := by rw [← hm, flag_merge]; exact (flag_or _ _).trans (by rw [flag_bytes])
  generalize hX : BinOp.apply .merge .W8 m (UnOp.apply .not .W8 m) = X
  have fX : flag X = 255 - (flag x ||| flag c) := by rw [← hX, flag_merge, ← fm]; exact flag_not m
  have hl : flag x ||| flag c < 256 := Nat.or_lt_two_pow (n := 8) (flag_lt x) (flag_lt c)
  have h1 : (flag x ||| flag c) % 2 = flag x % 2 ||| flag c % 2 := by
    have := Nat.or_mod_two_pow (a := flag x) (b := flag c) (n := 1); simpa using this
  have hv : (flag x ||| flag c) % 2 = if flag x % 2 = 1 ∨ flag c % 2 = 1 then 1 else 0 := by
    rw [h1]
    rcases Nat.mod_two_eq_zero_or_one (flag x) with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one (flag c) with hb | hb <;> simp [ha, hb]
  have v1 := zext8_toNat X
  have v2 := and1_toNat (UnOp.apply (.zext .W8) .W32 X)
  have v3 := shl4_toNat32 (BinOp.apply .and .W32 (UnOp.apply (.zext .W8) .W32 X) (BitVec.ofNat 64 1))
    (by rw [v2]; omega)
  apply BitVec.eq_of_toNat_eq
  rw [v2, v1, fX] at v3
  have hp : (255 - (flag x ||| flag c)) % 2 = 1 - (flag x ||| flag c) % 2 := by omega
  rw [hp, hv] at v3
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat] at v3 ⊢
  rw [v3]
  split <;> omega

end

end ProverAsm.Bus.X64.Rms
