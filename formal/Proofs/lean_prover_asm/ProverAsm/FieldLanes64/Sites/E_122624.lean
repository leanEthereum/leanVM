module

public import ProverAsm.FieldLanes64.Tactic

/-! A variant of `F192 * F192` of the pinned assembly, proved by `field_e`. -/

namespace ProverAsm.FieldLanes64.Sites.E_122624

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Tactic

@[expose] public section

/-- Lines 122624 to 122663 of the pinned `prover-x86v3clmul.s`. -/
def e122624Prog : Program := ⸨prog|
  vpxor %xmm4, %xmm3, %xmm4
  vpinsrq $0, %rcx, %xmm4, %xmm5
  vmovq %rcx, %xmm6
  vpbroadcastq %xmm6, %xmm6
  vpxor %xmm3, %xmm6, %xmm6
  vpclmulqdq $0, %xmm0, %xmm3, %xmm7
  vpclmulqdq $17, %xmm0, %xmm3, %xmm0
  vpclmulqdq $0, %xmm2, %xmm6, %xmm3
  vpclmulqdq $17, %xmm2, %xmm6, %xmm2
  vpclmulqdq $0, %xmm1, %xmm5, %xmm5
  vpclmulqdq $17, %xmm1, %xmm4, %xmm1
  vpxor %xmm7, %xmm2, %xmm2
  vpxor %xmm2, %xmm0, %xmm4
  vpxor %xmm4, %xmm5, %xmm4
  vpxor %xmm2, %xmm1, %xmm1
  vpxor %xmm0, %xmm7, %xmm0
  vpxor %xmm3, %xmm0, %xmm0
  vpunpcklqdq %xmm1, %xmm4, %xmm2
  vpunpckhqdq %xmm1, %xmm4, %xmm1
  vpsrlq $60, %xmm1, %xmm3
  vmovdqa .LCPI334_0(%rip), %xmm4
  vpshufb %xmm3, %xmm4, %xmm3
  vpxor %xmm3, %xmm2, %xmm2
  vpaddq %xmm1, %xmm1, %xmm3
  vpxor %xmm1, %xmm3, %xmm1
  vpsllq $3, %xmm1, %xmm3
  vpxor %xmm3, %xmm2, %xmm2
  vpxor %xmm1, %xmm2, %xmm1
  vpsrlq $60, %xmm0, %xmm2
  vpshufd $238, %xmm2, %xmm2
  vpshufb %xmm2, %xmm4, %xmm2
  vpextrq $1, %xmm0, %rcx
  leaq (%rcx,%rcx), %rdx
  xorq %rcx, %rdx
  leaq (,%rdx,8), %rcx
  vmovq %xmm2, %rsi
  vmovq %xmm0, %rdi
  xorq %rsi, %rdi
  xorq %rcx, %rdi
  xorq %rdx, %rdi⸩

theorem e122624_spec [Kraken.Labels] (n : Fin 40 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : F192)
    (h0 : s.zmms.get (⸨reg| %xmm3 ⸩) = pair a.c0 a.c1)
    (h1 : s.zmms.get (⸨reg| %xmm4 ⸩) = pair a.c0 a.c0)
    (h2 : s.regs.get (⸨reg| %rcx ⸩) = a.c2)
    (h3 : s.zmms.get (⸨reg| %xmm0 ⸩) = pair b.c0 b.c1)
    (h4 : s.zmms.get (⸨reg| %xmm2 ⸩) = pair (b.c0 ^^^ b.c2) (b.c1 ^^^ b.c2))
    (h5 : s.zmms.get (⸨reg| %xmm1 ⸩) = pair b.c2 (b.c0 ^^^ b.c1))
    (ht : Mem.loadInt s.dmem (Kraken.label! ".LCPI334_0").toBitVec 16 = some (FieldE.gSpill.toNat : Int))
    (htal : isAligned 16 (Kraken.label! ".LCPI334_0").toBitVec = true)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .rcx → r ≠ .rdi → r ≠ .rdx → r ≠ .rsi → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm0 → r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → r ≠ .mm5 → r ≠ .mm6 → r ≠ .mm7 → z.get512 r = s.zmms.get512 r) →
      F192.toE ⟨(z.get (⸨reg| %xmm1 ⸩)).lane 64 0, (z.get (⸨reg| %xmm1 ⸩)).lane 64 1,
        regs.get (⸨reg| %rdi ⸩)⟩ = a.toE * b.toE →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk e122624Prog (List.ofFn n)) s pc ret).All post := by
  field_e e122624Prog hpost [h0, h1, h2, h3, h4, h5, ht, htal]

end

end ProverAsm.FieldLanes64.Sites.E_122624
