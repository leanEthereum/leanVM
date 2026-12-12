module

public import NativeRustcVmArm.Sumcheck.InsD.Exec
public import NativeRustcVmArm.Transcript.Arith
public import NativeRustcVm.Transcript.Frame

/-!
# `ins_d`'s index arithmetic (AArch64)

rustc reduces an index `k` modulo `230` by multiplying `k / 2` by `magic` and keeping the high half
shifted by `4` (`q230`, the quotient); every index `ins_d` reduces is below `230`, so the quotient
is `0` (`q230_eval`). Hence the addresses the blocks compute are the words' (`scanAddr_eval`,
`loadAddr_eval`, `storeAddr_eval`, `endAddr_eval`).
-/

namespace NativeRustcVmArm.Sumcheck.InsD

open NativeRustcArm NativeRustcArm.Sym NativeRustcVm.Transcript NativeRustcVmArm.Transcript

public section

theorem umulh_toNat (x y : BitVec 64) :
    (BinOp.apply .umulh .W64 x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  have h1 : x.toNat * y.toNat < 2 ^ 128 := by
    have := Nat.mul_lt_mul'' x.isLt y.isLt; simpa using this
  have h2 : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by simpa using h1)
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.unsigned, RegWidth.bits, MemWidth.bits]
  rw [BitVec.extractLsb'_toNat, show ((x.toNat : Int) * (y.toNat : Int)) =
    ((x.toNat * y.toNat : Nat) : Int) by push_cast; rfl, BitVec.toNat_ofInt]
  rw [← Int.natCast_emod, Int.toNat_natCast, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show x.toNat * y.toNat < 2 ^ (64 + 64) from h1), Nat.mod_eq_of_lt h2]

theorem zero_mul_toNat (x : BitVec 64) : ((0 : BitVec 64) * x).toNat = 0 := by simp

theorem mul_zero_left (x : BitVec 64) : BinOp.apply .mul .W64 0 x = 0 :=
  BitVec.eq_of_toNat_eq (by simp [BinOp.apply])

theorem sub_zero' (x : BitVec 64) : BinOp.apply .sub .W64 x 0 = x := by
  simp [BinOp.apply]

variable [Labels] {env : Env}

theorem q230_eval (h8 : env.regs .X8 = BitVec.ofNat 64 magic) {x : Sym}
    (hx : (x.eval env).toNat < 230) : (q230 x).eval env = 0 := by
  show UnOp.apply (.ubfm 4 63) .W64 (BinOp.apply .umulh .W64
    (UnOp.apply (.ubfm 1 63) .W64 (x.eval env)) (env.regs .X8)) = 0
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low_W64, ext_W64]
  rw [evalUBFM_lsr _ (by decide), BitVec.toNat_ushiftRight, umulh_toNat, h8,
    evalUBFM_lsr _ (by decide), BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  simp only [magic, Nat.shiftRight_eq_div_pow]
  rw [show (0 : BitVec 64).toNat = 0 from rfl]
  omega

theorem reg_lt {r : XReg} {j : Nat} (h : env.regs r = BitVec.ofNat 64 j) (hj : j < 230) :
    ((Sym.reg r).eval env).toNat < 230 := by
  show (env.regs r).toNat < 230
  rw [h, BitVec.toNat_ofNat]
  omega

theorem ext3_toNat (x : Sym) : ((ext3 x).eval env).toNat = (x.eval env).toNat * 8 % 2 ^ 64 :=
  memExtend3_toNat _

omit [Labels] in
theorem off_eq {p : BitVec 64} {o : Nat} {v : BitVec 64} (h : v.toNat = (p.toNat + o) % 2 ^ 64) :
    v = off p o + BitVec.ofInt 64 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [h, ofInt_zero64, BitVec.add_zero, off, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem scanAddr_eval (h8 : env.regs .X8 = BitVec.ofNat 64 magic) {p : BitVec 64} {j : Nat}
    (hj : j < 230) (h0 : env.regs .X0 = p) (h9 : env.regs .X9 = BitVec.ofNat 64 j) :
    scanAddr.eval env = off p (8 * j) + BitVec.ofInt 64 0 := by
  have hq := q230_eval h8 (x := .reg .X9) (reg_lt h9 (by omega))
  have he := ext3_toNat (env := env) (.reg .X9)
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((q230 (.reg .X9)).eval env)
    (env.regs .X10)) (env.regs .X0)) ((ext3 (.reg .X9)).eval env) = _
  apply off_eq
  rw [hq]
  simp only [Sym.eval, h9, BitVec.toNat_ofNat] at he
  simp only [BinOp.apply, low_W64, ext_W64, zero_mul_toNat, BitVec.toNat_add, he,
    h0]
  omega

theorem loadAddr_eval (h8 : env.regs .X8 = BitVec.ofNat 64 magic) {p : BitVec 64} {T j : Nat}
    (hj : 1 ≤ j) (hjT : j ≤ T) (hT : T < 230)
    (h13 : env.regs .X13 = off p (8 * (T - 1)))
    (h14 : env.regs .X14 = BitVec.ofNat 64 (j - 1))
    (h11 : env.regs .X11 = BitVec.ofNat 64 (2 ^ 64 - (T - j))) :
    loadAddr.eval env = off (off p (8 * (j - 1))) 0 + BitVec.ofInt 64 0 := by
  have hq := q230_eval h8 (x := .reg .X14) (reg_lt h14 (by omega))
  have he := ext3_toNat (env := env) (.reg .X11)
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64
    ((q230 (.reg .X14)).eval env) (env.regs .X15)) (env.regs .X13)) ((ext3 (.reg .X11)).eval env) = _
  apply off_eq
  rw [hq]
  simp only [Sym.eval, h11, BitVec.toNat_ofNat] at he
  simp only [BinOp.apply, low_W64, ext_W64, zero_mul_toNat, BitVec.toNat_add, he,
    h13, off, BitVec.toNat_ofNat]
  omega

theorem storeAddr_eval (h8 : env.regs .X8 = BitVec.ofNat 64 magic) {p : BitVec 64} {j : Nat}
    (hj : 1 ≤ j) (hj' : j < 230) (h12 : env.regs .X12 = off p (8 * j))
    (h16 : env.regs .X16 = BitVec.ofNat 64 j) :
    storeAddr.eval env = off (off p (8 * (j - 1))) 0 + BitVec.ofInt 64 8 := by
  have hq := q230_eval h8 (x := .reg .X16) (reg_lt h16 (by omega))
  show BinOp.apply .add .W64 (env.regs .X12) (UnOp.apply (.memExtend ⟨.UXTX, .E0⟩) .W64
    (BinOp.apply .mul .W64 ((q230 (.reg .X16)).eval env) (env.regs .X15))) = _
  rw [hq]
  rw [mul_zero_left, show UnOp.apply (.memExtend ⟨.UXTX, .E0⟩) .W64 0 = 0 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, h12, off, BitVec.toNat_ofNat]
  rw [show (0 : BitVec 64).toNat = 0 from rfl]
  omega

theorem endAddr_eval (h8 : env.regs .X8 = BitVec.ofNat 64 magic) {p : BitVec 64} {i : Nat}
    (hi : i < 230) (h0 : env.regs .X0 = p) (h9 : env.regs .X9 = BitVec.ofNat 64 i) :
    endAddr.eval env = off (off p (8 * i)) 0 + BitVec.ofInt 64 0 := by
  have hq := q230_eval h8 (x := .reg .X9) (reg_lt h9 (by omega))
  show BinOp.apply .add .W64 (env.regs .X0) (UnOp.apply (.memExtend ⟨.UXTX, .E3⟩) .W64
    (BinOp.apply .sub .W64 (env.regs .X9) (BinOp.apply .mul .W64 ((q230 (.reg .X9)).eval env)
      (BitVec.ofNat 64 230)))) = _
  rw [hq, mul_zero_left, sub_zero']
  apply off_eq
  have he := memExtend3_toNat (env.regs .X9)
  change (UnOp.apply (.memExtend ⟨.UXTX, .E3⟩) .W64 (env.regs .X9)).toNat = _ at he
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
  rw [he, h9, h0]
  simp only [BitVec.toNat_ofNat]
  omega

end

end NativeRustcVmArm.Sumcheck.InsD
