module

public import NativeRustcVmX64.Sumcheck.InsD.Exec
public import Mathlib.Tactic.Ring

/-!
# `ins_d`'s index arithmetic (x86-64)

rustc reduces an index `k` modulo `223` by multiplying `k` by `magic`, keeping the high
half `h` and taking `(h + (k - h) / 2) / 2^7` (`qf`, the quotient); every index `ins_d` reduces is below `223`, so the
quotient is `0` (`qf_zero`) and the remainder the index (`mf_eq`, `mf1_eq`). Hence the addresses
the blocks compute are the words' (`scanAddr_eval`, …, the shift's `shift_k1` to `shift_k3`).
-/

namespace NativeRustcVmX64.Sumcheck.InsD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVm.Transcript

@[expose] public section

/-- The quotient by `223`, as rustc computes it. -/
def qf (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BinOp.apply .mulhi .W64 x (BitVec.ofNat 64 magic))
    (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 x
    (BinOp.apply .mulhi .W64 x (BitVec.ofNat 64 magic))) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 7)

/-- The remainder by `223`, in 32 bits. -/
def mf (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .sub .W32 x (BinOp.apply .mul .W32 (qf x) (BitVec.ofNat 64 223))

/-- `x - 1`. -/
def dec (x : BitVec 64) : BitVec 64 := BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551615)

/-- The remainder of `x - 1` by `223`, in 32 bits. -/
def mf1 (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (dec x))
    (BinOp.apply .mul .W32 (qf (dec x)) (BitVec.ofNat 64 223))

end

public section

theorem shr_eval (x : BitVec 64) (s : Nat) (hs : s < 64) :
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 s)).toNat = x.toNat / 2 ^ s := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 s) = s := by
    simp only [shiftCount, shiftMask, toNat_low]
    rw [BitVec.toNat_ofNat]
    show s % 2 ^ 64 % 2 ^ 8 &&& 63 = s
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) (by omega)
  simp only [BinOp.apply, low_W64, ext_W64, hc, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

theorem mul32_zero : BinOp.apply .mul .W32 0 (BitVec.ofNat 64 223) = 0 := by
  apply BitVec.eq_of_toNat_eq
  show (ext .W32 (low .W32 0 * low .W32 (BitVec.ofNat 64 223))).toNat = (0 : BitVec 64).toNat
  rw [toNat_ext, BitVec.toNat_mul, toNat_low, show (0 : BitVec 64).toNat = 0 from rfl,
    Nat.zero_mod, Nat.zero_mul, Nat.zero_mod]
theorem sub32_zero (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    BinOp.apply .sub .W32 x (BinOp.apply .mul .W32 0 (BitVec.ofNat 64 223)) = x := by
  rw [mul32_zero]
  apply BitVec.eq_of_toNat_eq
  show (ext .W32 (low .W32 x - low .W32 0)).toNat = x.toNat
  rw [toNat_ext, BitVec.toNat_sub, toNat_low, toNat_low, show (0 : BitVec 64).toNat = 0 from rfl,
    Nat.zero_mod, Nat.sub_zero, show (2 : Nat) ^ Width.W32.bits = 2 ^ 32 from rfl,
    Nat.mod_eq_of_lt hx]
  omega
theorem trunc32_of_lt (x : BitVec 64) (hx : x.toNat < 2 ^ 32) : UnOp.apply .trunc .W32 x = x := by
  apply BitVec.eq_of_toNat_eq
  show (ext .W32 (low .W32 x)).toNat = x.toNat
  rw [toNat_ext, toNat_low, show (2 : Nat) ^ Width.W32.bits = 2 ^ 32 from rfl, Nat.mod_eq_of_lt hx]
theorem dec_toNat (x : BitVec 64) (h : 1 ≤ x.toNat) : (dec x).toNat = x.toNat - 1 := by
  show (ext .W64 (low .W64 x + low .W64 (BitVec.ofNat 64 18446744073709551615))).toNat = _
  rw [ext_W64, low_W64, low_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  omega
theorem dec_eq {k : Nat} (h : 1 ≤ k) (hk : k < 2 ^ 64) :
    dec (BitVec.ofNat 64 k) = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [dec_toNat _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega
theorem mulhi_eval (x y : BitVec 64) :
    (BinOp.apply .mulhi .W64 x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  have h1 : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' x.isLt y.isLt)
  show (ext .W64 (BitVec.ofInt 64 (((x.toNat : Int) * (y.toNat : Int)) >>> 64))).toNat = _
  rw [ext_W64, show ((x.toNat : Int) * (y.toNat : Int)) >>> 64 =
      ((x.toNat * y.toNat / 2 ^ 64 : Nat) : Int) by
    rw [Int.shiftRight_eq_div_pow]; push_cast; rfl]
  rw [BitVec.toNat_ofInt]
  push_cast
  omega
theorem add_mul8 (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 k * BitVec.ofNat 64 8 = off p (8 * k) := by
  unfold off
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low_W64, ext_W64]

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low_W64, ext_W64]

theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp [BinOp.apply, low_W64, ext_W64]

theorem zero_mul64 (y : BitVec 64) : (0 : BitVec 64) * y = 0 := BitVec.zero_mul

theorem add_zero64 (x : BitVec 64) : x + (0 : BitVec 64) = x := BitVec.add_zero x

/-- **The quotient of an index below `223` is `0`.** -/
theorem qf_zero (x : BitVec 64) (hx : x.toNat < 223) : qf x = 0 := by
  apply BitVec.eq_of_toNat_eq
  unfold qf
  generalize hh : BinOp.apply .mulhi .W64 x (BitVec.ofNat 64 magic) = h
  have hhn : h.toNat = x.toNat * magic / 2 ^ 64 := by
    rw [← hh, mulhi_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [magic]; omega)]
  have hle : h.toNat ≤ x.toNat := by rw [hhn]; simp only [magic]; omega
  have hh33 : h.toNat ≤ 33 := by rw [hhn]; simp only [magic]; omega
  rw [shr_eval _ _ (by omega), add64, BitVec.toNat_add, shr_eval _ _ (by omega), sub64,
    BitVec.toNat_sub, show (0 : BitVec 64).toNat = 0 from rfl]
  have := x.isLt
  omega

theorem mf_eq (x : BitVec 64) (hx : x.toNat < 223) : mf x = x := by
  rw [mf, qf_zero x hx, sub32_zero x (by omega)]

theorem mf1_eq {k : Nat} (h : 1 ≤ k) (hk : k < 224) :
    mf1 (BitVec.ofNat 64 k) = BitVec.ofNat 64 (k - 1) := by
  rw [mf1, dec_eq h (by omega), qf_zero _ (by rw [BitVec.toNat_ofNat]; omega),
    trunc32_of_lt _ (by rw [BitVec.toNat_ofNat]; omega)]
  exact sub32_zero _ (by rw [BitVec.toNat_ofNat]; omega)

theorem ofNat_neg {d : Nat} (h : d < 2 ^ 64) : BitVec.ofNat 64 (2 ^ 64 - d) = -BitVec.ofNat 64 d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rfl
  · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - d < 2 ^ 64), Nat.mod_eq_of_lt h,
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - d < 2 ^ 64)]

variable [Labels] {env : Env}

theorem q223_eval_qf (hMagic : env.regs .r14 = BitVec.ofNat 64 magic) (x : Sym) :
    (q223 x).eval env = qf (x.eval env) := by
  show BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BinOp.apply .mulhi .W64 (x.eval env) (env.regs .r14))
    (BinOp.apply .shr .W64 (BinOp.apply .sub .W64
    (x.eval env) (BinOp.apply .mulhi .W64 (x.eval env) (env.regs .r14))) (BitVec.ofNat 64 1)))
    (BitVec.ofNat 64 7) = _
  rw [hMagic]
  rfl

theorem q223_eval (hMagic : env.regs .r14 = BitVec.ofNat 64 magic) {x : Sym}
    (hx : (x.eval env).toNat < 223) : (q223 x).eval env = 0 := by
  rw [q223_eval_qf hMagic, qf_zero _ hx]

theorem neg1784_eval (hMagic : env.regs .r14 = BitVec.ofNat 64 magic) {x : Sym}
    (hx : (x.eval env).toNat < 223) : (neg1784 x).eval env = 0 := by
  show BinOp.apply .mul .W64 ((q223 x).eval env) _ = 0
  rw [q223_eval hMagic hx, mul64, zero_mul64]

theorem mod223_eval (hMagic : env.regs .r14 = BitVec.ofNat 64 magic) {x : Sym}
    (hx : (x.eval env).toNat < 223) : (mod223 x).eval env = x.eval env := by
  show BinOp.apply .sub .W32 (x.eval env) (BinOp.apply .mul .W32 ((q223 x).eval env)
    (BitVec.ofNat 64 223)) = _
  rw [q223_eval_qf hMagic]
  exact mf_eq _ hx

theorem scanAddr_eval (hMagic : env.regs .r14 = BitVec.ofNat 64 magic) {p : BitVec 64} {k : Nat}
    (hk : k < 223) (hdi : env.regs .rdi = p) (h8 : env.regs .r8 = BitVec.ofNat 64 k) :
    scanAddr.eval env = off p (8 * k) := by
  have hn := neg1784_eval hMagic (x := .reg .r8) (by
    show (env.regs .r8).toNat < 223; rw [h8, BitVec.toNat_ofNat]; omega)
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.regs .rdi) ((neg1784 (.reg .r8)).eval env))
    (BinOp.apply .mul .W64 (env.regs .r8) (BitVec.ofNat 64 8)) = _
  rw [hn, hdi, h8, add64, add64, mul64, add_zero64]
  exact add_mul8 p k

theorem oddStore_eval {p : BitVec 64} {k : Nat} (hdi : env.regs .rdi = p)
    (hCount : env.regs .r10 = BitVec.ofNat 64 k) : oddStore.eval env = off p (8 * k) := by
  show BinOp.apply .add .W64 (env.regs .rdi) (BinOp.apply .mul .W64 (env.regs .r10)
    (BitVec.ofNat 64 8)) = _
  rw [hdi, hCount, add64, mul64]
  exact add_mul8 p k

theorem oddLoad_eval (hMagic : env.regs .r14 = BitVec.ofNat 64 magic) {p : BitVec 64} {k : Nat}
    (hk1 : 1 ≤ k) (hk : k < 224) (hdi : env.regs .rdi = p)
    (hCount : env.regs .r10 = BitVec.ofNat 64 k) : oddLoad.eval env = off p (8 * (k - 1)) := by
  have := mf1_eq hk1 hk
  show BinOp.apply .add .W64 (env.regs .rdi) (BinOp.apply .mul .W64 (BinOp.apply .sub .W32
    (UnOp.apply .trunc .W32 (dec (env.regs .r10)))
    (BinOp.apply .mul .W32 ((q223 r10m1).eval env) (BitVec.ofNat 64 223))) (BitVec.ofNat 64 8)) = _
  rw [q223_eval_qf hMagic, show r10m1.eval env = dec (env.regs .r10) from rfl, hdi, hCount]
  rw [show BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (dec (BitVec.ofNat 64 k)))
    (BinOp.apply .mul .W32 (qf (dec (BitVec.ofNat 64 k))) (BitVec.ofNat 64 223)) =
      BitVec.ofNat 64 (k - 1) from this]
  rw [add64, mul64]
  exact add_mul8 p (k - 1)

theorem endAddr_eval (hMagic : env.regs .r14 = BitVec.ofNat 64 magic) {p : BitVec 64} {k : Nat}
    (hk : k < 223) (hdi : env.regs .rdi = p) (h8 : env.regs .r8 = BitVec.ofNat 64 k) :
    endAddr.eval env = off p (8 * k) := by
  have hm := mod223_eval hMagic (x := .reg .r8) (by
    show (env.regs .r8).toNat < 223; rw [h8, BitVec.toNat_ofNat]; omega)
  show BinOp.apply .add .W64 (env.regs .rdi) (BinOp.apply .mul .W64 ((mod223 (.reg .r8)).eval env)
    (BitVec.ofNat 64 8)) = _
  rw [hm]
  show BinOp.apply .add .W64 (env.regs .rdi) (BinOp.apply .mul .W64 (env.regs .r8)
    (BitVec.ofNat 64 8)) = _
  rw [hdi, h8, add64, mul64]
  exact add_mul8 p k

theorem shift_k1 (hMagic : env.regs .r14 = BitVec.ofNat 64 magic) {p : BitVec 64} {T j : Nat}
    (hj : 2 ≤ j) (hjT : j ≤ T) (hT : T < 223) (hBase : env.regs .r13 = off p (8 * (T - 1)))
    (hMid : env.regs .r11 = BitVec.ofNat 64 (j - 1))
    (hDelta : env.regs .rbp = BitVec.ofNat 64 (2 ^ 64 - (T - j))) :
    (w8 k1).eval env = off p (8 * (j - 2)) + BitVec.ofInt 64 8 := by
  have hn := neg1784_eval hMagic (x := .reg .r11) (by
    show (env.regs .r11).toNat < 223; rw [hMid, BitVec.toNat_ofNat]; omega)
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.regs .r13) ((neg1784 (.reg .r11)).eval env))
    (BinOp.apply .mul .W64 (env.regs .rbp) (BitVec.ofNat 64 8)) = _
  rw [hn, hBase, hDelta, add64, add64, mul64, add_zero64, ofNat_neg (by omega),
    show 8 * (T - 1) = 8 * (j - 2) + 8 + 8 * (T - j) by omega]
  unfold off
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
  simp only [← BitVec.natCast_eq_ofNat]
  push_cast
  simp only [show (8#64 : BitVec 64) = 8 from rfl]
  ring

theorem shift_k2 (hMagic : env.regs .r14 = BitVec.ofNat 64 magic) {p : BitVec 64} {T j : Nat}
    (hj : 2 ≤ j) (hjT : j ≤ T) (hT : T < 223) (hdi : env.regs .rdi = p)
    (hTop : env.regs .r9 = BitVec.ofNat 64 T) (hHi : env.regs .rbx = BitVec.ofNat 64 j)
    (hDelta : env.regs .rbp = BitVec.ofNat 64 (2 ^ 64 - (T - j))) :
    (w8 k2).eval env = off p (8 * (j - 2)) + BitVec.ofInt 64 16 := by
  have hn := neg1784_eval hMagic (x := .reg .rbx) (by
    show (env.regs .rbx).toNat < 223; rw [hHi, BitVec.toNat_ofNat]; omega)
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.regs .rdi)
    (BinOp.apply .mul .W64 (env.regs .r9) (BitVec.ofNat 64 8))) ((neg1784 (.reg .rbx)).eval env))
    (BinOp.apply .mul .W64 (env.regs .rbp) (BitVec.ofNat 64 8)) = _
  rw [hn, hdi, hTop, hDelta, add64, add64, add64, mul64, mul64, add_zero64, ofNat_neg (by omega)]
  obtain ⟨d, rfl⟩ : ∃ d, T = j + d := ⟨T - j, by omega⟩
  rw [Nat.add_sub_cancel_left, show j + d = (j - 2) + 2 + d by omega]
  unfold off
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl]
  simp only [← BitVec.natCast_eq_ofNat]
  push_cast
  simp only [show (2#64 : BitVec 64) = 2 from rfl, show (8#64 : BitVec 64) = 8 from rfl, show (16#64 : BitVec 64) = 16 from rfl]
  ring

theorem shift_k3 (hMagic : env.regs .r14 = BitVec.ofNat 64 magic) {p : BitVec 64} {T j : Nat}
    (hj : 2 ≤ j) (hjT : j ≤ T) (hT : T < 223) (hdi : env.regs .rdi = p)
    (hTop : env.regs .r9 = BitVec.ofNat 64 T) (hLo : env.regs .r10 = BitVec.ofNat 64 (j - 2))
    (hDelta : env.regs .rbp = BitVec.ofNat 64 (2 ^ 64 - (T - j))) :
    (w8 k3).eval env = off p (8 * (j - 2)) + BitVec.ofInt 64 0 := by
  have hn := neg1784_eval hMagic (x := .reg .r10) (by
    show (env.regs .r10).toNat < 223; rw [hLo, BitVec.toNat_ofNat]; omega)
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64
    (BitVec.ofNat 64 18446744073709551600) (BinOp.apply .add .W64 (env.regs .rdi)
    (BinOp.apply .mul .W64 (env.regs .r9) (BitVec.ofNat 64 8)))) ((neg1784 (.reg .r10)).eval env))
    (BinOp.apply .mul .W64 (env.regs .rbp) (BitVec.ofNat 64 8)) = _
  rw [hn, hdi, hTop, hDelta, add64, add64, add64, add64, mul64, mul64, add_zero64, ofNat_neg (by omega),
    ]
  obtain ⟨d, rfl⟩ : ∃ d, T = j + d := ⟨T - j, by omega⟩
  rw [Nat.add_sub_cancel_left, show j + d = (j - 2) + 2 + d by omega]
  unfold off
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, show BitVec.ofInt 64 0 = BitVec.ofNat 64 0 from rfl]
  simp only [← BitVec.natCast_eq_ofNat]
  push_cast
  simp only [show (2#64 : BitVec 64) = 2 from rfl, show (8#64 : BitVec 64) = 8 from rfl, show (0#64 : BitVec 64) = 0 from rfl, show (18446744073709551600#64 : BitVec 64) = -16 by decide]
  ring

end

end NativeRustcVmX64.Sumcheck.InsD
