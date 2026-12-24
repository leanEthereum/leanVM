module

public import ProverX64V3Clmul.Ntt.Replicate.Env
public import ProverX64V3Clmul.Pool.FillEq.Head
public import Elf.X64.Sym.LinSound

/-!
# `replicate`'s task: its values in the head's environment

In the environment of task `t` at the head (`Run.env`), under `ReplPre`: the captured values
(`load_rep`, `load_len`, `load_dst`, `load_msg`, `load_inPlace`); the head's tests (`zeroC` false,
`smallC` iff both `t` and `replicas` are below `2^32`, `remC` iff `replicas` divides `t`, `inPlaceC`
iff `in_place`); the `div`'s quotient and remainder, the environment's variables; and the copy's
arguments as `copyOk` gives them: `copyDst t`, `copySrc t` and `8 · len t` (`eval_dstS`, `eval_srcS`,
`eval_lenS`).
-/

namespace ProverX64V3Clmul.Ntt.Replicate

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0

namespace Run

variable {R : Run}

public section

variable [Host] (h : R.Pre) {k t : Nat} {d : MachineData} (hd : R.Head t d)
include h hd

/-- A captured word, at offset 0 of its region. -/
theorem load_capt {r : Nat} {a v : BitVec 64} (hr : (a, 8) ∈ reads (reg R.m0 .rdi) R.c)
    (hb : (R.env k t d).base r = a) (hv : KeccakF.WordAt R.m0.dmem a v) : (R.env k t d).load r 0 8 = v :=
  KeccakF.load_of_wordAt (by
    rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact read_word h (Nat.le_of_lt hd.lt_hi) hd.mem hr (o := 0) (by simp)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]) hv)

theorem load_rep : (R.env k t d).load 2 0 8 = BitVec.ofNat 64 R.c.replicas :=
  load_capt h hd (a := R.c.pR) (by simp [reads]) rfl (capture h).2.2.2.2.2.2.1

theorem load_len : (R.env k t d).load 4 0 8 = BitVec.ofNat 64 R.c.msgLen :=
  load_capt h hd (a := R.c.pL) (by simp [reads]) rfl (capture h).2.2.2.2.2.2.2.2.1

theorem load_dst : (R.env k t d).load 5 0 8 = R.c.dst :=
  load_capt h hd (a := R.c.pD) (by simp [reads]) rfl (capture h).2.2.2.2.2.2.2.2.2.1

theorem load_msg : (R.env k t d).load 6 0 8 = R.c.msg :=
  load_capt h hd (a := R.c.pM) (by simp [reads]) rfl (capture h).2.2.2.2.2.2.2.2.2.2.1

theorem load_inPlace :
    (R.env k t d).load 3 0 1 = if R.c.inPlace then BitVec.ofNat 64 1 else BitVec.ofNat 64 0 := by
  have hg : d.dmem.get? (R.c.pI + BitVec.ofNat 64 0) = some (if R.c.inPlace then 1 else 0) := by
    rw [read_same h (Nat.le_of_lt hd.lt_hi) hd.mem (r := (R.c.pI, 1)) (by simp [reads]) Nat.one_pos,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact (capture h).2.2.2.2.2.2.2.1
  unfold Env.load
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
  rw [show (R.env k t d).mem0 = d.dmem from rfl, show (R.env k t d).base 3 = R.c.pI from rfl, hg]
  cases R.c.inPlace <;> rfl

omit hd in
theorem rep_lt : R.c.replicas < 2 ^ 64 := (capture h).2.2.2.2.2.2.2.2.2.2.2.1
omit hd in
theorem len_lt : R.c.msgLen < 2 ^ 64 := (capture h).2.2.2.2.2.2.2.2.2.2.2.2.1

omit h in
theorem t_lt : t < 2 ^ 64 := by
  have := hd.lt_hi
  have := (reg R.m0 .rdx).isLt
  unfold hi at *
  omega

/-- `replicas` is not zero. -/
theorem zeroC_eval : zeroC.eval (R.env k t d) = false := by
  simp only [zeroC, SBool.eval, Sym.eval]
  rw [load_rep h hd, show BinOp.apply .and .W64 (BitVec.ofNat 64 R.c.replicas) (BitVec.ofNat 64 R.c.replicas) =
    BitVec.ofNat 64 R.c.replicas by simp [BinOp.apply], eq_ofNat (rep_lt h) (by decide)]
  have := replicas_pos h
  exact decide_eq_false (by omega)

/-- **The `div`'s width**: 32 bits where `t` and `replicas` are below `2^32`. -/
theorem smallC_eval : smallC.eval (R.env k t d) = decide (t < 2 ^ 32 ∧ R.c.replicas < 2 ^ 32) := by
  have hr := rep_lt h
  have ht := t_lt hd
  simp only [smallC, SBool.eval, Sym.eval]
  rw [show (R.env k t d).regs .r14 = BitVec.ofNat 64 t from hd.r14, load_rep h hd]
  have hor : (t ||| R.c.replicas) < 2 ^ 64 := Nat.or_lt_two_pow ht hr
  have hs : BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 R.c.replicas))
      (BitVec.ofNat 64 32) = BitVec.ofNat 64 ((t ||| R.c.replicas) / 2 ^ 32) := by
    simp only [BinOp.apply, low_W64, ext_W64, Lin.shiftCount_lit (by decide : 32 < 64)]
    apply BitVec.eq_of_toNat_eq
    show ((BitVec.ofNat 64 t ||| BitVec.ofNat 64 R.c.replicas) >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hr, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hor)]
  rw [hs, eq_ofNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hor) (by decide)]
  apply decide_eq_decide.mpr
  rw [Nat.div_eq_zero_iff_lt (by decide)]
  constructor
  · intro hl
    exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or hl, Nat.lt_of_le_of_lt Nat.right_le_or hl⟩
  · rintro ⟨h1, h2⟩
    exact Nat.or_lt_two_pow h1 h2

omit h hd in
/-- The environment's variables are the quotient and the remainder of `t` by `replicas`. -/
theorem var0 : (R.env k t d).vars 0 = BitVec.ofNat 64 (t / R.c.replicas) := rfl
omit h hd in
theorem var1 : (R.env k t d).vars 1 = BitVec.ofNat 64 (t % R.c.replicas) := rfl

omit hd in
/-- The remainder zero. -/
theorem remC_eval : remC.eval (R.env k t d) = decide (t % R.c.replicas = 0) := by
  have hr := replicas_pos h
  have hlt : t % R.c.replicas < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mod_lt _ hr) (Nat.le_of_lt (rep_lt h))
  simp only [remC, SBool.eval, Sym.eval]
  rw [var1, show BinOp.apply .and .W64 (BitVec.ofNat 64 (t % R.c.replicas))
    (BitVec.ofNat 64 (t % R.c.replicas)) = BitVec.ofNat 64 (t % R.c.replicas) by simp [BinOp.apply],
    eq_ofNat hlt (by decide)]

/-- `in_place`. -/
theorem inPlaceC_eval : inPlaceC.eval (R.env k t d) = R.c.inPlace := by
  simp only [inPlaceC, SBool.eval, Sym.eval]
  rw [load_inPlace h hd]
  cases R.c.inPlace <;> decide

/-- The `div`'s quotient and remainder at 64 bits. -/
theorem div64 :
    udivW .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 R.c.replicas) = (R.env k t d).vars 0 ∧
      umodW .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 R.c.replicas) = (R.env k t d).vars 1 :=
  Pool.FillEq.div64_apply t R.c.replicas (t_lt hd) (rep_lt h)

omit h hd in
/-- At 32 bits, both below `2^32`. -/
theorem div32 (h1 : t < 2 ^ 32) (h2 : R.c.replicas < 2 ^ 32) :
    udivW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 t)) (BitVec.ofNat 64 R.c.replicas) = (R.env k t d).vars 0 ∧
      umodW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 t)) (BitVec.ofNat 64 R.c.replicas) =
        (R.env k t d).vars 1 :=
  Pool.FillEq.div32_apply t R.c.replicas h1 h2

omit [Host] h hd in
theorem shl_ofNat {a j : Nat} (hj : j < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 j) = BitVec.ofNat 64 (a * 2 ^ j) := by
  simp only [BinOp.apply, low_W64, ext_W64, Lin.shiftCount_lit hj]
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow]

variable (htask : t < R.c.chunks * R.c.replicas)
include htask

omit [Host] h hd htask in
theorem mul_ofNat (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_mul]

omit htask in
/-- **The copy's destination** is task `t`'s. -/
theorem eval_dstS : dstS.eval (R.env k t d) = R.c.copyDst t := by
  simp only [dstS, Sym.eval]
  rw [var0, var1, load_dst h hd, load_len h hd, mul_ofNat, shl_ofNat (by decide), shl_ofNat (by decide)]
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold Capture.copyDst Capture.start
  rw [show 8 * (t % R.c.replicas * R.c.msgLen + chunk * (t / R.c.replicas)) =
      t % R.c.replicas * R.c.msgLen * 2 ^ 3 + t / R.c.replicas * 2 ^ 17 by simp only [chunk]; ring,
    BitVec.ofNat_add]
  ac_rfl

omit htask in
/-- **The copy's source** is task `t`'s. -/
theorem eval_srcS : srcS.eval (R.env k t d) = R.c.copySrc t := by
  simp only [srcS, Sym.eval]
  rw [var0, load_msg h hd, shl_ofNat (by decide)]
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold Capture.copySrc Capture.start
  rw [show 8 * (chunk * (t / R.c.replicas)) = t / R.c.replicas * 2 ^ 17 by simp only [chunk]; ring]

/-- **The copy's bytes** are task `t`'s `8 · len`. -/
theorem eval_cntS : cntS.eval (R.env k t d) = BitVec.ofNat 64 (8 * R.c.len t) := by
  have hs := start_lt htask (replicas_pos h)
  have hL := len_lt h
  have hst : t / R.c.replicas * 2 ^ 14 = R.c.start t := by
    unfold Capture.start
    simp only [chunk]
    ring
  have hsub : BinOp.apply .sub .W64 (BitVec.ofNat 64 R.c.msgLen) (BitVec.ofNat 64 (R.c.start t)) =
      BitVec.ofNat 64 (R.c.msgLen - R.c.start t) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show R.c.msgLen = (R.c.msgLen - R.c.start t) + R.c.start t by omega, BitVec.ofNat_add,
      BitVec.add_sub_cancel, Nat.add_sub_cancel]
  have hlen : (lenS.eval (R.env k t d)) = BitVec.ofNat 64 (R.c.len t) := by
    have hu := ult_ofNat (a := R.c.msgLen - R.c.start t) (b := 16384) (by omega) (by decide)
    simp only [lenS, Sym.eval, SBool.eval, var0, load_len h hd, shl_ofNat (show 14 < 64 by decide), hst, hsub]
    rw [show BitVec.ofNat 64 16384 = 16384#64 from rfl] at hu
    simp only [hu]
    unfold Capture.len
    by_cases hc : R.c.msgLen - R.c.start t < 16384
    · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.min_eq_right (by simp only [chunk]; omega)]
    · simp only [hc, decide_false, Bool.not_false, ↓reduceIte]
      rw [Nat.min_eq_left (by simp only [chunk]; omega)]
  have hl : R.c.len t ≤ 16384 := len_le t
  simp only [cntS, Sym.eval]
  rw [hlen]
  apply BitVec.eq_of_toNat_eq
  have hc3 : shiftCount .W32 (BitVec.ofNat 64 3) = 3 := by decide
  simp only [BinOp.apply, toNat_ext, hc3, BitVec.toNat_shiftLeft, toNat_low, BitVec.toNat_ofNat]
  rw [show Width.W32.bits = 32 from rfl, Nat.shiftLeft_eq]
  omega

end

end Run

end ProverX64V3Clmul.Ntt.Replicate
