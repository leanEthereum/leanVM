module

public import ProverAsm.FieldLanes64.Tactic

/-! A variant of `F192 * F192` of the pinned assembly, proved by `field_e`. -/

namespace ProverAsm.FieldLanes64.Sites.E_51188

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Tactic

@[expose] public section

/-- Lines 51188 to 51229 of the pinned `prover-x86v3clmul.s`. -/
def e51188Prog : Program := ⸨prog|
  xorq %rbx, %rcx
  vmovq %rcx, %xmm1
  vpbroadcastq %xmm1, %xmm1
  vmovq %rax, %xmm2
  vpbroadcastq %xmm2, %xmm2
  vpxor %xmm2, %xmm0, %xmm3
  vpclmulqdq $0, %xmm7, %xmm0, %xmm4
  vpclmulqdq $17, %xmm7, %xmm0, %xmm0
  vpclmulqdq $0, %xmm9, %xmm3, %xmm5
  vpclmulqdq $17, %xmm9, %xmm3, %xmm3
  vpclmulqdq $0, %xmm8, %xmm2, %xmm2
  vpclmulqdq $17, %xmm8, %xmm1, %xmm1
  vpxor %xmm4, %xmm3, %xmm3
  vpxor %xmm0, %xmm2, %xmm2
  vpxor %xmm3, %xmm2, %xmm2
  vpxor %xmm3, %xmm1, %xmm1
  vpxor %xmm0, %xmm4, %xmm3
  vpunpcklqdq %xmm1, %xmm2, %xmm0
  vpunpckhqdq %xmm1, %xmm2, %xmm1
  vpsrlq $60, %xmm1, %xmm2
  vpshufb %xmm2, %xmm6, %xmm2
  vpxor %xmm2, %xmm0, %xmm0
  vpaddq %xmm1, %xmm1, %xmm2
  vpxor %xmm1, %xmm2, %xmm1
  vpsllq $3, %xmm1, %xmm2
  vpxor %xmm2, %xmm0, %xmm0
  vpxor %xmm1, %xmm0, %xmm0
  vpextrq $1, %xmm0, %rcx
  vpxor %xmm5, %xmm3, %xmm1
  vmovq %xmm0, %rbx
  vpsrlq $60, %xmm1, %xmm2
  vpshufd $238, %xmm2, %xmm2
  vpshufb %xmm2, %xmm6, %xmm2
  vpextrq $1, %xmm1, %rax
  leaq (%rax,%rax), %rsi
  xorq %rax, %rsi
  leaq (,%rsi,8), %rdi
  vmovq %xmm2, %r8
  vmovq %xmm1, %rax
  xorq %r8, %rax
  xorq %rdi, %rax
  xorq %rsi, %rax⸩

theorem e51188_spec [Kraken.Labels] (n : Fin 42 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : F192)
    (h0 : s.zmms.get (⸨reg| %xmm0 ⸩) = pair a.c0 a.c1)
    (h1 : s.regs.get (⸨reg| %rbx ⸩) = a.c0)
    (h2 : s.regs.get (⸨reg| %rcx ⸩) = a.c1)
    (h3 : s.regs.get (⸨reg| %rax ⸩) = a.c2)
    (h4 : s.zmms.get (⸨reg| %xmm7 ⸩) = pair b.c0 b.c1)
    (h5 : s.zmms.get (⸨reg| %xmm9 ⸩) = pair (b.c0 ^^^ b.c2) (b.c1 ^^^ b.c2))
    (h6 : s.zmms.get (⸨reg| %xmm8 ⸩) = pair b.c2 (b.c0 ^^^ b.c1))
    (h7 : s.zmms.get (⸨reg| %xmm6 ⸩) = FieldE.gSpill)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .r8 → r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdi → r ≠ .rsi → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm0 → r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → r ≠ .mm5 → z.get512 r = s.zmms.get512 r) →
      F192.toE ⟨(z.get (⸨reg| %xmm0 ⸩)).lane 64 0, (z.get (⸨reg| %xmm0 ⸩)).lane 64 1,
        regs.get (⸨reg| %rax ⸩)⟩ = a.toE * b.toE →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk e51188Prog (List.ofFn n)) s pc ret).All post := by
  field_e e51188Prog hpost [h0, h1, h2, h3, h4, h5, h6, h7]

end

end ProverAsm.FieldLanes64.Sites.E_51188
