module

public import ProverAsm.FieldLanes64.Tactic

/-! A variant of `F192 * F192` of the pinned assembly, proved by `field_e`. -/

namespace ProverAsm.FieldLanes64.Sites.E_261119

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Tactic

@[expose] public section

/-- Lines 261119 to 261157 of the pinned `prover-x86v3clmul.s`. -/
def e261119Prog : Program := ⸨prog|
  vpxor %xmm4, %xmm3, %xmm4
  vpinsrq $0, %rdx, %xmm4, %xmm5
  vmovq %rdx, %xmm6
  vpbroadcastq %xmm6, %xmm6
  vpxor %xmm3, %xmm6, %xmm6
  vpclmulqdq $0, %xmm0, %xmm3, %xmm7
  vpclmulqdq $17, %xmm0, %xmm3, %xmm3
  vpclmulqdq $0, %xmm2, %xmm6, %xmm8
  vpclmulqdq $17, %xmm2, %xmm6, %xmm6
  vpclmulqdq $0, %xmm1, %xmm5, %xmm5
  vpclmulqdq $17, %xmm1, %xmm4, %xmm4
  vpxor %xmm7, %xmm6, %xmm6
  vpxor %xmm6, %xmm3, %xmm9
  vpxor %xmm5, %xmm9, %xmm5
  vpxor %xmm6, %xmm4, %xmm4
  vpxor %xmm3, %xmm7, %xmm3
  vpxor %xmm3, %xmm8, %xmm3
  vpunpcklqdq %xmm4, %xmm5, %xmm6
  vpunpckhqdq %xmm4, %xmm5, %xmm4
  vpsrlq $60, %xmm4, %xmm5
  vpshufb %xmm5, %xmm10, %xmm5
  vpxor %xmm5, %xmm6, %xmm5
  vpaddq %xmm4, %xmm4, %xmm6
  vpxor %xmm4, %xmm6, %xmm4
  vpsllq $3, %xmm4, %xmm6
  vpxor %xmm6, %xmm5, %xmm5
  vpxor %xmm4, %xmm5, %xmm4
  vpsrlq $60, %xmm3, %xmm5
  vpshufd $238, %xmm5, %xmm5
  vpshufb %xmm5, %xmm10, %xmm5
  vpextrq $1, %xmm3, %rdx
  leaq (%rdx,%rdx), %rsi
  xorq %rdx, %rsi
  leaq (,%rsi,8), %rdx
  vmovq %xmm5, %rdi
  vmovq %xmm3, %r8
  xorq %rdi, %r8
  xorq %rdx, %r8
  xorq %rsi, %r8⸩

theorem e261119_spec [Kraken.Labels] (n : Fin 39 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : F192)
    (h0 : s.zmms.get (⸨reg| %xmm3 ⸩) = pair a.c0 a.c1)
    (h1 : s.zmms.get (⸨reg| %xmm4 ⸩) = pair a.c0 a.c0)
    (h2 : s.regs.get (⸨reg| %rdx ⸩) = a.c2)
    (h3 : s.zmms.get (⸨reg| %xmm0 ⸩) = pair b.c0 b.c1)
    (h4 : s.zmms.get (⸨reg| %xmm2 ⸩) = pair (b.c0 ^^^ b.c2) (b.c1 ^^^ b.c2))
    (h5 : s.zmms.get (⸨reg| %xmm1 ⸩) = pair b.c2 (b.c0 ^^^ b.c1))
    (h6 : s.zmms.get (⸨reg| %xmm10 ⸩) = FieldE.gSpill)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .r8 → r ≠ .rdi → r ≠ .rdx → r ≠ .rsi → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm3 → r ≠ .mm4 → r ≠ .mm5 → r ≠ .mm6 → r ≠ .mm7 → r ≠ .mm8 → r ≠ .mm9 → z.get512 r = s.zmms.get512 r) →
      F192.toE ⟨(z.get (⸨reg| %xmm4 ⸩)).lane 64 0, (z.get (⸨reg| %xmm4 ⸩)).lane 64 1,
        regs.get (⸨reg| %r8 ⸩)⟩ = a.toE * b.toE →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk e261119Prog (List.ofFn n)) s pc ret).All post := by
  field_e e261119Prog hpost [h0, h1, h2, h3, h4, h5, h6]

end

end ProverAsm.FieldLanes64.Sites.E_261119
