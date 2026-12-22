module

public import ProverAsm.FieldLanes64.Tactic

/-!
# `eq_eval`'s product, on Kraken's semantics

`eq_eval`'s loop body multiplies its accumulator `acc` (`[c0, c1]` in XMM1, `c2` in R8) by the
factor `b` of the coordinate (its limbs in R9, R10, R11), `F192 * F192` inlined (`x86_64::mul`):
the operand registers of `x86_64::karatsuba` built from the limbs, six products, the reduction by
`G_SPILL_256`'s first 16 bytes (in XMM0). `mul_spec`: the 49 instructions (directives 20 to 68 of
`MultilinearEqEval.code`) end with the product's limbs in XMM1 and R8, proved by `field_e`.
-/

namespace ProverX64V3Clmul.Mle.EqEval

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Tactic

@[expose] public section

/-- `eq_eval`'s product: `[xmm1, r8] ← [xmm1, r8] · [r9, r10, r11]`. -/
def mulProg : Program := ⸨prog|
  vmovq %r10, %xmm2
  vmovq %r9, %xmm3
  vpunpcklqdq %xmm2, %xmm3, %xmm2
  vpbroadcastq %xmm1, %xmm4
  vpxor %xmm1, %xmm4, %xmm4
  vpinsrq $0, %r8, %xmm4, %xmm5
  xorq %r9, %r10
  vmovq %r10, %xmm6
  vpbroadcastq %xmm6, %xmm6
  vmovq %r8, %xmm7
  vpbroadcastq %xmm7, %xmm7
  vpxor %xmm7, %xmm1, %xmm7
  vmovq %r11, %xmm8
  vpbroadcastq %xmm8, %xmm8
  vpxor %xmm2, %xmm8, %xmm9
  vpclmulqdq $0, %xmm3, %xmm1, %xmm3
  vpclmulqdq $17, %xmm2, %xmm1, %xmm1
  vpclmulqdq $0, %xmm9, %xmm7, %xmm2
  vpclmulqdq $17, %xmm9, %xmm7, %xmm7
  vpclmulqdq $0, %xmm8, %xmm5, %xmm5
  vpclmulqdq $17, %xmm6, %xmm4, %xmm4
  vpxor %xmm3, %xmm7, %xmm6
  vpxor %xmm1, %xmm5, %xmm5
  vpxor %xmm6, %xmm5, %xmm5
  vpxor %xmm6, %xmm4, %xmm4
  vpxor %xmm1, %xmm3, %xmm1
  vpxor %xmm2, %xmm1, %xmm2
  vpunpcklqdq %xmm4, %xmm5, %xmm1
  vpunpckhqdq %xmm4, %xmm5, %xmm3
  vpsrlq $60, %xmm3, %xmm4
  vpshufb %xmm4, %xmm0, %xmm4
  vpxor %xmm4, %xmm1, %xmm1
  vpaddq %xmm3, %xmm3, %xmm4
  vpxor %xmm3, %xmm4, %xmm3
  vpsllq $3, %xmm3, %xmm4
  vpxor %xmm4, %xmm1, %xmm1
  vpxor %xmm3, %xmm1, %xmm1
  vpsrlq $60, %xmm2, %xmm3
  vpshufd $238, %xmm3, %xmm3
  vpshufb %xmm3, %xmm0, %xmm3
  vpextrq $1, %xmm2, %r8
  leaq (%r8,%r8), %r9
  xorq %r8, %r9
  leaq (,%r9,8), %r10
  vmovq %xmm3, %r11
  vmovq %xmm2, %r8
  xorq %r11, %r8
  xorq %r10, %r8
  xorq %r9, %r8⸩

/-- **`eq_eval`'s product.** With the accumulator `a` in XMM1 and R8, the factor `b` in R9, R10,
R11 and the table in XMM0, the 49 instructions end with the product's limbs in XMM1 and R8, the
general registers but R8 to R11, the vector registers but XMM1 to XMM9 and the memory unchanged. -/
theorem mul_spec [Kraken.Labels] (n : Fin 49 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : F192)
    (h0 : s.zmms.get (⸨reg| %xmm1 ⸩) = pair a.c0 a.c1)
    (h1 : s.regs.get (⸨reg| %r8 ⸩) = a.c2)
    (h2 : s.regs.get (⸨reg| %r9 ⸩) = b.c0)
    (h3 : s.regs.get (⸨reg| %r10 ⸩) = b.c1)
    (h4 : s.regs.get (⸨reg| %r11 ⸩) = b.c2)
    (h5 : s.zmms.get (⸨reg| %xmm0 ⸩) = ProverAsm.FieldE.gSpill)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → r ≠ .mm5 → r ≠ .mm6 →
        r ≠ .mm7 → r ≠ .mm8 → r ≠ .mm9 → z.get512 r = s.zmms.get512 r) →
      F192.toE ⟨(z.get (⸨reg| %xmm1 ⸩)).lane 64 0, (z.get (⸨reg| %xmm1 ⸩)).lane 64 1,
        regs.get (⸨reg| %r8 ⸩)⟩ = a.toE * b.toE →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk mulProg (List.ofFn n)) s pc ret).All post := by
  field_e mulProg hpost [h0, h1, h2, h3, h4, h5]

end

end ProverX64V3Clmul.Mle.EqEval
