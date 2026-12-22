module

public import ProverX64V3Clmul.Calib.Frobenius.Exec
public import ProverX64V3Clmul.Calib.Frobenius.Model

/-!
# The indices rustc computes are the model's

`toNat_idxS`: nibble `p`'s index (`idxS p`, `Frobenius.Exec`) is `16 p + nibble v p`, the index
the model looks up, for `v` the value of RDI.
-/

namespace ProverX64V3Clmul.Calib.Frobenius

open NativeRustcX64 NativeRustcX64.Sym

public section

theorem shiftCount_W32 {s : Nat} (hs : s < 32) : shiftCount .W32 (BitVec.ofNat 64 s) = s := by
  simp only [shiftCount, shiftMask, toNat_low, BitVec.toNat_ofNat]
  rw [show Width.W8.bits = 8 from rfl, show (31 : Nat) = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shiftCount_W64 {s : Nat} (hs : s < 64) : shiftCount .W64 (BitVec.ofNat 64 s) = s := by
  simp only [shiftCount, shiftMask, toNat_low, BitVec.toNat_ofNat]
  rw [show Width.W8.bits = 8 from rfl, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem toNat_trunc32 (a : BitVec 64) : (UnOp.apply .trunc .W32 a).toNat = a.toNat % 2 ^ 32 := by
  simp only [UnOp.apply, toNat_ext, toNat_low]

theorem toNat_shr32 (a : BitVec 64) {s : Nat} (hs : s < 32) :
    (BinOp.apply .shr .W32 a (BitVec.ofNat 64 s)).toNat = (a.toNat % 2 ^ 32) >>> s := by
  simp only [BinOp.apply, toNat_ext, shiftCount_W32 hs]
  show ((low .W32 a) >>> s).toNat = _
  rw [BitVec.toNat_ushiftRight, toNat_low]

theorem toNat_shr64 (a : BitVec 64) {s : Nat} (hs : s < 64) :
    (BinOp.apply .shr .W64 a (BitVec.ofNat 64 s)).toNat = a.toNat >>> s := by
  simp only [BinOp.apply, toNat_ext, shiftCount_W64 hs]
  show ((low .W64 a) >>> s).toNat = _
  rw [low_W64, BitVec.toNat_ushiftRight]

theorem toNat_and15 (a : BitVec 64) :
    (BinOp.apply .and .W32 a (BitVec.ofNat 64 15)).toNat = a.toNat % 16 := by
  simp only [BinOp.apply, toNat_ext, BitVec.toNat_and, toNat_low]
  rw [show Width.W32.bits = 32 from rfl, BitVec.toNat_ofNat,
    show (15 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem toNat_or (a : BitVec 64) {c : Nat} (hc : c < 2 ^ 64) :
    (BinOp.apply .or .W64 a (BitVec.ofNat 64 c)).toNat = a.toNat ||| c := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hc]

/-- A nibble below the bits of `16 q`. -/
theorem or_sixteen {a : Nat} (q : Nat) (h : a < 16) : a ||| 16 * q = 16 * q + a := by
  rw [Nat.or_comm, show 16 * q = q <<< 4 by rw [Nat.shiftLeft_eq]; omega]
  exact (Nat.shiftLeft_add_eq_or_of_lt h q).symm

/-- The bits from `s` of the low 32 bits are those of the value, below bit 32. -/
theorem low_shift (x s : Nat) (hs : s + 4 ≤ 32) : (x % 2 ^ 32) >>> s % 16 = x >>> s % 16 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show 2 ^ 32 = 2 ^ s * 2 ^ (32 - s) by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mpr (by omega : 4 ≤ 32 - s)

variable [Kraken.Labels] (env : Env)

theorem toNat_shiftS {p : Nat} (hp : p < 16) :
    ((shiftS p).eval env).toNat % 16 = (env.regs .rdi).toNat >>> (4 * p) % 16 := by
  unfold shiftS
  split
  · simp only [Sym.eval, low32, toNat_shr32 _ (by omega : 4 * p < 32), toNat_trunc32, Nat.mod_mod]
    exact low_shift _ _ (by omega)
  · simp only [Sym.eval, toNat_shr64 _ (by omega : 4 * p < 64)]

theorem toNat_midS {p : Nat} (hp : p < 16) :
    ((midS p).eval env).toNat = 16 * p + (env.regs .rdi).toNat >>> (4 * p) % 16 := by
  simp only [midS, Sym.eval, toNat_or _ (by omega : 16 * p < 2 ^ 64), toNat_and15,
    toNat_shiftS env hp]
  exact or_sixteen p (Nat.mod_lt _ (by decide))

theorem toNat_idxS {p : Nat} (hp : p < 16) :
    ((idxS p).eval env).toNat = 16 * p + nibble (UInt64.ofBitVec (env.regs .rdi)) p := by
  have hx := (env.regs .rdi).isLt
  simp only [nibble, UInt64.toNat_ofBitVec]
  interval_cases p
  · simp only [idxS, low32, Sym.eval, toNat_and15, toNat_trunc32]
    omega
  · exact toNat_midS env (p := 1) (by decide)
  · exact toNat_midS env (p := 2) (by decide)
  · exact toNat_midS env (p := 3) (by decide)
  · exact toNat_midS env (p := 4) (by decide)
  · exact toNat_midS env (p := 5) (by decide)
  · exact toNat_midS env (p := 6) (by decide)
  · simp only [idxS, low32, Sym.eval, toNat_or _ (by decide : 112 < 2 ^ 64),
      toNat_shr32 _ (by decide : 28 < 32), toNat_trunc32, Nat.mod_mod, Nat.shiftRight_eq_div_pow]
    rw [show (112 : Nat) = 16 * 7 from rfl, or_sixteen 7 (by omega)]
    omega
  · exact toNat_midS env (p := 8) (by decide)
  · exact toNat_midS env (p := 9) (by decide)
  · exact toNat_midS env (p := 10) (by decide)
  · exact toNat_midS env (p := 11) (by decide)
  · exact toNat_midS env (p := 12) (by decide)
  · exact toNat_midS env (p := 13) (by decide)
  · exact toNat_midS env (p := 14) (by decide)
  · simp only [idxS, Sym.eval, toNat_or _ (by decide : 240 < 2 ^ 64),
      toNat_shr64 _ (by decide : 60 < 64), Nat.shiftRight_eq_div_pow]
    rw [show (240 : Nat) = 16 * 15 from rfl, or_sixteen 15 (by omega)]
    omega

end

end ProverX64V3Clmul.Calib.Frobenius
