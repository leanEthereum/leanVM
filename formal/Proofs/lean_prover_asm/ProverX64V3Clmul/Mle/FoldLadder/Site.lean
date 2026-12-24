module

public import ProverAsm.FieldLanes64.Tactic

/-!
# `fold_ladder`'s interpolation, on Kraken's semantics

`fold_ladder`'s inner loop computes `interp(lo, hi, p) = lo + p · (lo + hi)` for the pair `lo`,
`hi` of the current table and the coordinate `p`, `F192 * F192` inlined (`x86_64::mul`): `p`'s
operand registers of `x86_64::karatsuba` built once per coordinate (XMM1, XMM2, XMM3), the sum
`t = lo + hi`'s built per pair (XMM6, XMM5, RBP), six products, the reduction by `G_SPILL_256`'s
first 16 bytes (in XMM0), then `lo` (XMM4, RBX) added. `ladder_spec`: the 39 instructions
(directives 56 to 94 of `MultilinearFoldLadder.code`) end with `lo + p · t`'s limbs in XMM4 and
R13, proved by `field_e`.
-/

namespace ProverX64V3Clmul.Mle.FoldLadder

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Tactic

@[expose] public section

/-- `fold_ladder`'s interpolation: `[xmm4, r13] ← [xmm4, rbx] + [xmm1, xmm2, xmm3] · [xmm6, xmm5, rbp]`. -/
def ladderProg : Program := ⸨prog|
  vpclmulqdq $0, %xmm6, %xmm1, %xmm7
  vpxor %xmm6, %xmm5, %xmm5
  vpclmulqdq $0, %xmm5, %xmm3, %xmm8
  vpclmulqdq $17, %xmm6, %xmm1, %xmm9
  vpxor %xmm7, %xmm9, %xmm10
  vpxor %xmm10, %xmm8, %xmm8
  vpextrq $1, %xmm8, %r8
  lea (%r8, %r8), %r13
  xorq %r8, %r13
  lea (, %r13, 8), %r8
  vpsrlq $60, %xmm8, %xmm10
  vpshufd $238, %xmm10, %xmm10
  vpshufb %xmm10, %xmm0, %xmm10
  vpxor %xmm10, %xmm8, %xmm8
  vmovq %xmm8, %rdx
  xorq %r8, %rdx
  xorq %rbx, %r13
  vpbroadcastq %xmm6, %xmm8
  vpxor %xmm6, %xmm8, %xmm6
  vpinsrq $0, %rbp, %xmm6, %xmm8
  xorq %rdx, %r13
  vpclmulqdq $0, %xmm8, %xmm2, %xmm8
  vpclmulqdq $17, %xmm5, %xmm3, %xmm5
  vpxor %xmm7, %xmm5, %xmm5
  vpxor %xmm5, %xmm9, %xmm7
  vpxor %xmm7, %xmm8, %xmm7
  vpclmulqdq $17, %xmm6, %xmm2, %xmm6
  vpxor %xmm5, %xmm6, %xmm5
  vpunpcklqdq %xmm5, %xmm7, %xmm6
  vpunpckhqdq %xmm5, %xmm7, %xmm5
  vpsrlq $60, %xmm5, %xmm7
  vpshufb %xmm7, %xmm0, %xmm7
  vpxor %xmm7, %xmm6, %xmm6
  vpaddq %xmm5, %xmm5, %xmm7
  vpxor %xmm5, %xmm7, %xmm5
  vpsllq $3, %xmm5, %xmm7
  vpxor %xmm7, %xmm6, %xmm6
  vpxor %xmm4, %xmm5, %xmm4
  vpxor %xmm4, %xmm6, %xmm4⸩

/-- **`fold_ladder`'s interpolation.** With the coordinate `p`'s operands in XMM1 (`[p₀, p₁]`), XMM2
(`[p₂, p₀ ⊕ p₁]`) and XMM3 (`[p₀ ⊕ p₂, p₁ ⊕ p₂]`), the sum `t`'s in XMM6 (`[t₀, t₁]`), XMM5
(`[t₂, t₂]`) and RBP (`t₂`), `lo` in XMM4 and RBX, and the table in XMM0, the 39 instructions end
with `lo + p · t`'s limbs in XMM4 and R13, the general registers but R8, R13 and RDX, the vector
registers but XMM4 to XMM10 and the memory unchanged. -/
theorem ladder_spec [Kraken.Labels] (n : Fin 39 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (p lo t : F192)
    (h1 : s.zmms.get (⸨reg| %xmm1 ⸩) = pair p.c0 p.c1)
    (h2 : s.zmms.get (⸨reg| %xmm2 ⸩) = pair p.c2 (p.c1 ^^^ p.c0))
    (h3 : s.zmms.get (⸨reg| %xmm3 ⸩) = pair (p.c2 ^^^ p.c0) (p.c2 ^^^ p.c1))
    (h4 : s.zmms.get (⸨reg| %xmm4 ⸩) = pair lo.c0 lo.c1)
    (h5 : s.zmms.get (⸨reg| %xmm5 ⸩) = pair t.c2 t.c2)
    (h6 : s.zmms.get (⸨reg| %xmm6 ⸩) = pair t.c0 t.c1)
    (h7 : s.regs.get (⸨reg| %rbx ⸩) = lo.c2)
    (h8 : s.regs.get (⸨reg| %rbp ⸩) = t.c2)
    (h0 : s.zmms.get (⸨reg| %xmm0 ⸩) = ProverAsm.FieldE.gSpill)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .r8 → r ≠ .r13 → r ≠ .rdx → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm4 → r ≠ .mm5 → r ≠ .mm6 → r ≠ .mm7 → r ≠ .mm8 → r ≠ .mm9 →
        r ≠ .mm10 → z.get512 r = s.zmms.get512 r) →
      F192.toE ⟨(z.get (⸨reg| %xmm4 ⸩)).lane 64 0, (z.get (⸨reg| %xmm4 ⸩)).lane 64 1,
        regs.get (⸨reg| %r13 ⸩)⟩ = lo.toE + p.toE * t.toE →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk ladderProg (List.ofFn n)) s pc ret).All post := by
  field_e ladderProg hpost [h1, h2, h3, h4, h5, h6, h7, h8, h0]

end

end ProverX64V3Clmul.Mle.FoldLadder
