module

public import ProverAsm.FieldLanes64.Tactic

/-! A variant of `F192 * F192` of the pinned assembly, proved by `field_e`. -/

namespace ProverAsm.FieldLanes64.Sites.E_313946

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Tactic

@[expose] public section

/-- Lines 313946 to 313991 of the pinned `prover-x86v3clmul.s`. -/
def e313946Prog : Program := ⸨prog|
  vpbroadcastq %xmm0, %xmm3
  vpxor %xmm3, %xmm0, %xmm3
  vpinsrq $0, %rcx, %xmm3, %xmm4
  vpbroadcastq %xmm2, %xmm5
  vpxor %xmm5, %xmm2, %xmm5
  vpinsrq $0, %rsi, %xmm5, %xmm6
  vpclmulqdq $0, %xmm6, %xmm4, %xmm4
  vmovq %rcx, %xmm6
  vpbroadcastq %xmm6, %xmm6
  vpxor %xmm0, %xmm6, %xmm6
  vmovq %rsi, %xmm7
  vpbroadcastq %xmm7, %xmm7
  vpxor %xmm2, %xmm7, %xmm7
  vpclmulqdq $0, %xmm2, %xmm0, %xmm8
  vpclmulqdq $17, %xmm2, %xmm0, %xmm0
  vpclmulqdq $0, %xmm7, %xmm6, %xmm2
  vpclmulqdq $17, %xmm7, %xmm6, %xmm6
  vpclmulqdq $17, %xmm5, %xmm3, %xmm3
  vpxor %xmm6, %xmm8, %xmm5
  vpxor %xmm0, %xmm4, %xmm4
  vpxor %xmm5, %xmm4, %xmm4
  vpxor %xmm5, %xmm3, %xmm3
  vpxor %xmm0, %xmm8, %xmm0
  vpxor %xmm2, %xmm0, %xmm0
  vpunpcklqdq %xmm3, %xmm4, %xmm2
  vpunpckhqdq %xmm3, %xmm4, %xmm3
  vpsrlq $60, %xmm3, %xmm4
  vpshufb %xmm4, %xmm1, %xmm4
  vpxor %xmm4, %xmm2, %xmm2
  vpaddq %xmm3, %xmm3, %xmm4
  vpxor %xmm3, %xmm4, %xmm3
  vpsllq $3, %xmm3, %xmm4
  vpxor %xmm4, %xmm2, %xmm2
  vpxor %xmm3, %xmm2, %xmm2
  vpsrlq $60, %xmm0, %xmm3
  vpshufd $238, %xmm3, %xmm3
  vpshufb %xmm3, %xmm1, %xmm1
  vpextrq $1, %xmm0, %rax
  leaq (%rax,%rax), %rcx
  xorq %rax, %rcx
  leaq (,%rcx,8), %rax
  vmovq %xmm1, %rdx
  vmovq %xmm0, %rsi
  xorq %rdx, %rsi
  xorq %rax, %rsi
  xorq %rcx, %rsi⸩

theorem e313946_spec [Kraken.Labels] (n : Fin 46 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : F192)
    (h0 : s.zmms.get (⸨reg| %xmm0 ⸩) = pair a.c0 a.c1)
    (h1 : s.regs.get (⸨reg| %rcx ⸩) = a.c2)
    (h2 : s.zmms.get (⸨reg| %xmm2 ⸩) = pair b.c0 b.c1)
    (h3 : s.regs.get (⸨reg| %rsi ⸩) = b.c2)
    (h4 : s.zmms.get (⸨reg| %xmm1 ⸩) = FieldE.gSpill)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm0 → r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → r ≠ .mm5 → r ≠ .mm6 → r ≠ .mm7 → r ≠ .mm8 → z.get512 r = s.zmms.get512 r) →
      F192.toE ⟨(z.get (⸨reg| %xmm2 ⸩)).lane 64 0, (z.get (⸨reg| %xmm2 ⸩)).lane 64 1,
        regs.get (⸨reg| %rsi ⸩)⟩ = a.toE * b.toE →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk e313946Prog (List.ofFn n)) s pc ret).All post := by
  field_e e313946Prog hpost [h0, h1, h2, h3, h4]

end

end ProverAsm.FieldLanes64.Sites.E_313946
