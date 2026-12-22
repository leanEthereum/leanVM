module

public import ProverAsm.FieldLanes64.Tactic

/-! A variant of `F192 * F192` of the pinned assembly that accumulates, proved by `field_e`:
`fold_ladder`'s `interp(lo, hi, p) = lo + p · (lo + hi)`, the sum `lo + hi` (`a`) given, the
product by `p` (`b`) added to `lo` (`c`). -/

namespace ProverAsm.FieldLanes64.Sites.E_314883

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Tactic

@[expose] public section

/-- Lines 314883 to 314921 of the pinned `prover-x86v3clmul.s`. -/
def e314883Prog : Program := ⸨prog|
  vpclmulqdq $0, %xmm6, %xmm1, %xmm7
  vpxor %xmm6, %xmm5, %xmm5
  vpclmulqdq $0, %xmm5, %xmm3, %xmm8
  vpclmulqdq $17, %xmm6, %xmm1, %xmm9
  vpxor %xmm7, %xmm9, %xmm10
  vpxor %xmm10, %xmm8, %xmm8
  vpextrq $1, %xmm8, %r8
  leaq (%r8,%r8), %r13
  xorq %r8, %r13
  leaq (,%r13,8), %r8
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

theorem e314883_spec [Kraken.Labels] (n : Fin 39 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b c : F192)
    (h0 : s.zmms.get (⸨reg| %xmm6 ⸩) = pair a.c0 a.c1)
    (h1 : s.regs.get (⸨reg| %rbp ⸩) = a.c2)
    (h2 : s.zmms.get (⸨reg| %xmm5 ⸩) = pair a.c2 a.c2)
    (h3 : s.zmms.get (⸨reg| %xmm1 ⸩) = pair b.c0 b.c1)
    (h4 : s.zmms.get (⸨reg| %xmm2 ⸩) = pair b.c2 (b.c0 ^^^ b.c1))
    (h5 : s.zmms.get (⸨reg| %xmm3 ⸩) = pair (b.c0 ^^^ b.c2) (b.c1 ^^^ b.c2))
    (h6 : s.zmms.get (⸨reg| %xmm0 ⸩) = FieldE.gSpill)
    (h7 : s.zmms.get (⸨reg| %xmm4 ⸩) = pair c.c0 c.c1)
    (h8 : s.regs.get (⸨reg| %rbx ⸩) = c.c2)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .r8 → r ≠ .r13 → r ≠ .rdx → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm4 → r ≠ .mm5 → r ≠ .mm6 → r ≠ .mm7 → r ≠ .mm8 → r ≠ .mm9 → r ≠ .mm10 →
        z.get512 r = s.zmms.get512 r) →
      F192.toE ⟨(z.get (⸨reg| %xmm4 ⸩)).lane 64 0, (z.get (⸨reg| %xmm4 ⸩)).lane 64 1,
        regs.get (⸨reg| %r13 ⸩)⟩ = c.toE + a.toE * b.toE →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk e314883Prog (List.ofFn n)) s pc ret).All post := by
  field_e e314883Prog hpost [h0, h1, h2, h3, h4, h5, h6, h7, h8]

end

end ProverAsm.FieldLanes64.Sites.E_314883
