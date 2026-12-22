module

public import ProverAsm.FieldLanes64.Tactic

/-! A variant of `F192 * F192` of the pinned assembly, proved by `field_e`. -/

namespace ProverAsm.FieldLanes64.Sites.E_51004

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Tactic

@[expose] public section

/-- Lines 51004 to 51043 of the pinned `prover-x86v3clmul.s`. -/
def e51004Prog : Program := ⸨prog|
  vpbroadcastq %xmm1, %xmm2
  vpxor %xmm1, %xmm2, %xmm2
  vpinsrq $0, %rdx, %xmm2, %xmm3
  vmovq %rdx, %xmm4
  vpbroadcastq %xmm4, %xmm4
  vpxor %xmm4, %xmm1, %xmm4
  vpclmulqdq $0, %xmm8, %xmm1, %xmm5
  vpclmulqdq $17, %xmm8, %xmm1, %xmm1
  vpclmulqdq $0, %xmm10, %xmm4, %xmm6
  vpclmulqdq $17, %xmm10, %xmm4, %xmm4
  vpclmulqdq $0, %xmm9, %xmm3, %xmm3
  vpclmulqdq $17, %xmm9, %xmm2, %xmm2
  vpxor %xmm5, %xmm4, %xmm4
  vpxor %xmm1, %xmm3, %xmm3
  vpxor %xmm4, %xmm3, %xmm3
  vpxor %xmm4, %xmm2, %xmm2
  vpxor %xmm1, %xmm5, %xmm1
  vpxor %xmm6, %xmm1, %xmm4
  vpunpcklqdq %xmm2, %xmm3, %xmm1
  vpunpckhqdq %xmm2, %xmm3, %xmm2
  vpsrlq $60, %xmm2, %xmm3
  vpshufb %xmm3, %xmm7, %xmm3
  vpxor %xmm3, %xmm1, %xmm1
  vpaddq %xmm2, %xmm2, %xmm3
  vpxor %xmm2, %xmm3, %xmm2
  vpsllq $3, %xmm2, %xmm3
  vpxor %xmm3, %xmm1, %xmm1
  vpxor %xmm2, %xmm1, %xmm1
  vpsrlq $60, %xmm4, %xmm2
  vpshufd $238, %xmm2, %xmm2
  vpshufb %xmm2, %xmm7, %xmm2
  vpextrq $1, %xmm4, %rdx
  leaq (%rdx,%rdx), %rsi
  xorq %rdx, %rsi
  leaq (,%rsi,8), %rdi
  vmovq %xmm2, %r8
  vmovq %xmm4, %rdx
  xorq %r8, %rdx
  xorq %rdi, %rdx
  xorq %rsi, %rdx⸩

theorem e51004_spec [Kraken.Labels] (n : Fin 40 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : F192)
    (h0 : s.zmms.get (⸨reg| %xmm1 ⸩) = pair a.c0 a.c1)
    (h1 : s.regs.get (⸨reg| %rdx ⸩) = a.c2)
    (h2 : s.zmms.get (⸨reg| %xmm8 ⸩) = pair b.c0 b.c1)
    (h3 : s.zmms.get (⸨reg| %xmm10 ⸩) = pair (b.c0 ^^^ b.c2) (b.c1 ^^^ b.c2))
    (h4 : s.zmms.get (⸨reg| %xmm9 ⸩) = pair b.c2 (b.c0 ^^^ b.c1))
    (h5 : s.zmms.get (⸨reg| %xmm7 ⸩) = FieldE.gSpill)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .r8 → r ≠ .rdi → r ≠ .rdx → r ≠ .rsi → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → r ≠ .mm5 → r ≠ .mm6 → z.get512 r = s.zmms.get512 r) →
      F192.toE ⟨(z.get (⸨reg| %xmm1 ⸩)).lane 64 0, (z.get (⸨reg| %xmm1 ⸩)).lane 64 1,
        regs.get (⸨reg| %rdx ⸩)⟩ = a.toE * b.toE →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk e51004Prog (List.ofFn n)) s pc ret).All post := by
  field_e e51004Prog hpost [h0, h1, h2, h3, h4, h5]

end

end ProverAsm.FieldLanes64.Sites.E_51004
