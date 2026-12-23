module

public import ProverAsm.Bus.X64.Products.Slots.Shape
public meta import ProverAsm.Bus.X64.Products.Slots.Shape
public import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure6Closure1
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure6Closure1

/-!
# `vertical::fold`'s trampoline: its code

`vfoldCode`: the trampoline `trampoline 0` (`FoldClosure6Closure1`), nine `ymm`s, as `TrampCode`; the
kernel runs the symbolic executor on its blocks.
-/

namespace ProverAsm.Bus.X64.Products.Tramp.VFoldCode

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Bus.FoldClosure6Closure1

@[expose] public section

/-- The slot's address: the slots plus `WORKER_ID · width · 384`. -/
def sa : Sym :=
  .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 7))

end

public section

theorem sa_eval [Kraken.Labels] (env : Env) :
    sa.eval env = env.load 2 0 8 + env.regs .rax * BitVec.ofNat 64 384 := by
  simp only [sa, Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount]
  rw [show (BitVec.toNat (low Width.W8 (BitVec.ofNat 64 7)) &&& shiftMask Width.W64) = 7 by decide,
    BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  show (env.regs .rax + env.regs .rax * 2#64) * 128#64 = env.regs .rax * 384#64
  rw [BitVec.add_mul, BitVec.mul_assoc, ← BitVec.mul_add]
  · rfl

end

set_option Elab.async false

sym_part p0 := exec b0 (entryS (3 * 3))
sym_part p1 := exec b1 (b1S (3 * 3))
sym_part p2 := exec b2 (b2S (3 * 3) sa)
sym_part p3 := exec b3 p2.out
sym_part p4 := exec b4 p3.out
sym_part p5 := exec b5 (frS (3 * 3))
sym_part p7 := exec b7 p3.out
sym_part p8 := exec b8 (frS (3 * 3))
sym_part p9 := exec b9 (yS (3 * 3))
sym_part p10 := exec b10 (yS (3 * 3))
sym_part p11 := exec b11 (frS (3 * 3))
sym_part p12 := exec b12 (exitS (3 * 3))

@[expose] public section

/-- The blocks. -/
def bs : List (List Directive) := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]

/-- Their places. -/
def os : List Nat := [b0Offset, b1Offset, b2Offset, b3Offset, b4Offset, b5Offset, b6Offset, b7Offset,
  b8Offset, b9Offset, b10Offset, b11Offset, b12Offset]

/-- The executor's results. -/
def ss : List SState := [p0.out, p1.out, p2.out, p3.out, p4.out, p5.out, yS (3 * 3), p7.out, p8.out, p9.out,
  p10.out, p11.out, p12.out]

end

public section

/-- **`round_message_scalar`'s trampoline as a `TrampCode`.** -/
def vfoldCode : TrampCode where
  m3 := 3
  stride := 384
  code := code
  entry := entryLabel
  cl := ProverAsm.Bus.X64.Products.vFoldLabel
  L3 := label_3
  L6 := label_6
  L7 := label_7
  L8 := label_8
  L9 := label_9
  sa := sa
  b i := bs.getD i []
  o i := os.getD i 0
  s i := ss.getD i (init [])
  c1 := .cmp .eq .W64 (.bin .and .W64 minS minS) (.lit 0)
  m3_pos := by decide
  m3_le := by decide
  sa_eval := sa_eval
  in_code i hi := by
    match i, hi with
    | 0, _ => exact b0_in_code | 1, _ => exact b1_in_code | 2, _ => exact b2_in_code
    | 3, _ => exact b3_in_code | 4, _ => exact b4_in_code | 5, _ => exact b5_in_code
    | 6, _ => exact b6_in_code | 7, _ => exact b7_in_code | 8, _ => exact b8_in_code
    | 9, _ => exact b9_in_code | 10, _ => exact b10_in_code | 11, _ => exact b11_in_code
    | 12, _ => exact b12_in_code
  entry_at := by rw [show os.getD 0 0 = entryOffset by decide]; exact entry_at
  l3_at := by rw [show os.getD 7 0 = label_3Offset by decide]; exact label_3_at
  l6_at := by rw [show os.getD 9 0 = label_6Offset by decide]; exact label_6_at
  l7_at := by rw [show os.getD 10 0 = label_7Offset by decide]; exact label_7_at
  l8_at := by rw [show os.getD 12 0 = label_8Offset by decide]; exact label_8_at
  next i hi := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [b0_next, b1_next, b2_next, b3_next, b4_next, b5_next, b7_next, b8_next, b9_next,
      b10_next, b11_next]
  r0 := p0.run
  f0 := by decide +kernel
  r1 := p1.run
  f1 := by decide +kernel
  r2 := p2.run
  r3 := p3.run
  f3 := by decide +kernel
  r4 := p4.run
  f4 := by unfold Spills; decide +kernel
  r5 := p5.run
  f5 := by decide +kernel
  r6 := by decide +kernel
  r7 := p7.run
  f7 := by decide +kernel
  r8 := p8.run
  f8 := by decide +kernel
  r9 := p9.run
  f9 := by decide +kernel
  r10 := p10.run
  f10 := by unfold Spills; decide +kernel
  r11 := p11.run
  f11 := by decide +kernel
  r12 := p12.run
  f12 := by decide +kernel


theorem vfoldCode_m3 : vfoldCode.m3 = 3 := by unfold vfoldCode; rfl
theorem vfoldCode_stride : vfoldCode.stride = 384 := by unfold vfoldCode; rfl
theorem vfoldCode_cl : vfoldCode.cl = ProverAsm.Bus.X64.Products.vFoldLabel := by unfold vfoldCode; rfl
/-- The trampoline is the job's, `trampoline 0`. -/
theorem vfoldCode_entry : ProverAsm.Bus.X64.Products.trampoline 0 = vfoldCode.entry := by unfold vfoldCode; rfl

end

end ProverAsm.Bus.X64.Products.Tramp.VFoldCode
