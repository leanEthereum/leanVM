module

public import ProverX64V3Clmul.Ntt.Replicate.Facts
public import ProverX64V3Clmul.Calib.Run
public import Elf.X64.Sym.LinSound

/-!
# A task's copy, as the machine computes it

Both copies of `replicate`'s task loop, the task closure's (`Replicate.Run`) and the one `source::replicate`
inlines (`ReplicateFn`), compute the arguments of task `t`'s `memcpy` the same way, from the quotient and the
remainder of `t` by `replicas` (an environment's variables `0` and `1`) and the captured values, each read
from where its code keeps it: `dstOf D L` (the window's base at `D`, `msg_len` at `L`), `srcOf M` (the
message's address at `M`) and `cntOf L`. `eval_dstOf`, `eval_srcOf` and `eval_cntOf`: they are task `t`'s
`copyDst`, `copySrc` and `8 · len`.
-/

namespace ProverX64V3Clmul.Ntt.Replicate

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib

@[expose] public section

/-- The copy's chunk length, `min chunk (msg_len - start)`, `msg_len` at `L`. -/
def lenOf (L : Sym) : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 L (.bin .shl .W64 (.var 0) (.lit 14))) (.lit 16384)))
    (.lit 16384) (.bin .sub .W64 L (.bin .shl .W64 (.var 0) (.lit 14)))

/-- The copy's destination, `dst + 8 (rem · msg_len) + 8 start`, the window's base at `D`. -/
def dstOf (D L : Sym) : Sym := .bin .add .W64 (.bin .shl .W64 (.var 0) (.lit 17))
  (.bin .add .W64 D (.bin .shl .W64 (.bin .mul .W64 (.var 1) L) (.lit 3)))

/-- The copy's source, `msg + 8 start`, the message's address at `M`. -/
def srcOf (M : Sym) : Sym := .bin .add .W64 M (.bin .shl .W64 (.var 0) (.lit 17))

/-- The copy's bytes, `8 len`. -/
def cntOf (L : Sym) : Sym := .bin .shl .W32 (lenOf L) (.lit 3)

end

public section

theorem shl_ofNat {a j : Nat} (hj : j < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 j) = BitVec.ofNat 64 (a * 2 ^ j) := by
  simp only [BinOp.apply, low_W64, ext_W64, Lin.shiftCount_lit hj]
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow]

theorem mul_ofNat (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_mul]

variable [Kraken.Labels] {c : Capture} {t : Nat} {env : Env}

/-- **The copy's destination** is task `t`'s. -/
theorem eval_dstOf {D L : Sym} (hD : D.eval env = c.dst) (hL : L.eval env = BitVec.ofNat 64 c.msgLen)
    (h0 : env.vars 0 = BitVec.ofNat 64 (t / c.replicas)) (h1 : env.vars 1 = BitVec.ofNat 64 (t % c.replicas)) :
    (dstOf D L).eval env = c.copyDst t := by
  simp only [dstOf, Sym.eval]
  rw [h0, h1, hD, hL, mul_ofNat, shl_ofNat (by decide), shl_ofNat (by decide)]
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold Capture.copyDst Capture.start
  rw [show 8 * (t % c.replicas * c.msgLen + chunk * (t / c.replicas)) =
      t % c.replicas * c.msgLen * 2 ^ 3 + t / c.replicas * 2 ^ 17 by simp only [chunk]; ring,
    BitVec.ofNat_add]
  ac_rfl

/-- **The copy's source** is task `t`'s. -/
theorem eval_srcOf {M : Sym} (hM : M.eval env = c.msg) (h0 : env.vars 0 = BitVec.ofNat 64 (t / c.replicas)) :
    (srcOf M).eval env = c.copySrc t := by
  simp only [srcOf, Sym.eval]
  rw [h0, hM, shl_ofNat (by decide)]
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold Capture.copySrc Capture.start
  rw [show 8 * (chunk * (t / c.replicas)) = t / c.replicas * 2 ^ 17 by simp only [chunk]; ring]

/-- **The copy's bytes** are task `t`'s `8 · len`, for a task of `replicate`. -/
theorem eval_cntOf {L : Sym} (hL : L.eval env = BitVec.ofNat 64 c.msgLen)
    (h0 : env.vars 0 = BitVec.ofNat 64 (t / c.replicas)) (htask : t < c.chunks * c.replicas)
    (hR : 0 < c.replicas) (hLlt : c.msgLen < 2 ^ 64) :
    (cntOf L).eval env = BitVec.ofNat 64 (8 * c.len t) := by
  have hs : c.start t < c.msgLen := Run.start_lt (R := ⟨0, c, {}⟩) htask hR
  have hst : t / c.replicas * 2 ^ 14 = c.start t := by
    unfold Capture.start
    simp only [chunk]
    ring
  have hsub : BinOp.apply .sub .W64 (BitVec.ofNat 64 c.msgLen) (BitVec.ofNat 64 (c.start t)) =
      BitVec.ofNat 64 (c.msgLen - c.start t) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show c.msgLen = (c.msgLen - c.start t) + c.start t by omega, BitVec.ofNat_add,
      BitVec.add_sub_cancel, Nat.add_sub_cancel]
  have hlen : (lenOf L).eval env = BitVec.ofNat 64 (c.len t) := by
    have hu := ult_ofNat (a := c.msgLen - c.start t) (b := 16384) (by omega) (by decide)
    simp only [lenOf, Sym.eval, SBool.eval, h0, hL, shl_ofNat (show 14 < 64 by decide), hst, hsub]
    rw [show BitVec.ofNat 64 16384 = 16384#64 from rfl] at hu
    simp only [hu]
    unfold Capture.len
    by_cases hc : c.msgLen - c.start t < 16384
    · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.min_eq_right (by simp only [chunk]; omega)]
    · simp only [hc, decide_false, Bool.not_false, ↓reduceIte]
      rw [Nat.min_eq_left (by simp only [chunk]; omega)]
  have hl : c.len t ≤ 16384 := Run.len_le (R := ⟨0, c, {}⟩) t
  simp only [cntOf, Sym.eval]
  rw [hlen]
  apply BitVec.eq_of_toNat_eq
  have hc3 : shiftCount .W32 (BitVec.ofNat 64 3) = 3 := by decide
  simp only [BinOp.apply, toNat_ext, hc3, BitVec.toNat_shiftLeft, toNat_low, BitVec.toNat_ofNat]
  rw [show Width.W32.bits = 32 from rfl, Nat.shiftLeft_eq]
  omega

end

end ProverX64V3Clmul.Ntt.Replicate
