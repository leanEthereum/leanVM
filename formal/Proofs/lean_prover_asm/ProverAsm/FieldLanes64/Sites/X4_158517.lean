module

public import ProverAsm.FieldLanes64.Tactic

/-! A variant of `F192x4 * F192x4` of the pinned assembly, proved by `field_x4`. -/

namespace ProverAsm.FieldLanes64.Sites.X4_158517

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes
  ProverAsm.FieldLanes64.Tactic Kraken.Stack

@[expose] public section

/-- Lines 158517 to 158580 of the pinned `prover-x86v3clmul.s`. -/
def s158517Prog : Program := ⸨prog|
  vpclmulqdq $0, %ymm11, %ymm9, %ymm4
  vpxor %ymm5, %ymm6, %ymm12
  vpxor %ymm7, %ymm8, %ymm13
  vpclmulqdq $0, %ymm13, %ymm12, %ymm14
  vpxor %ymm4, %ymm14, %ymm14
  vpclmulqdq $0, %ymm7, %ymm5, %ymm15
  vpclmulqdq $0, %ymm8, %ymm6, %ymm10
  vpxor %ymm15, %ymm10, %ymm10
  vpxor %ymm14, %ymm10, %ymm10
  vpxor %ymm5, %ymm9, %ymm1
  vpxor %ymm7, %ymm11, %ymm0
  vpclmulqdq $0, %ymm0, %ymm1, %ymm2
  vpxor %ymm2, %ymm14, %ymm2
  vpxor %ymm4, %ymm15, %ymm4
  vpxor %ymm6, %ymm9, %ymm14
  vpxor %ymm11, %ymm8, %ymm15
  vpclmulqdq $0, %ymm15, %ymm14, %ymm3
  vpxor %ymm3, %ymm4, %ymm4
  vpclmulqdq $17, %ymm11, %ymm9, %ymm3
  vpclmulqdq $17, %ymm7, %ymm5, %ymm5
  vpclmulqdq $17, %ymm8, %ymm6, %ymm6
  vpclmulqdq $17, %ymm0, %ymm1, %ymm0
  vpclmulqdq $17, %ymm15, %ymm14, %ymm1
  vpclmulqdq $17, %ymm13, %ymm12, %ymm7
  vpxor %ymm3, %ymm7, %ymm7
  vpxor %ymm5, %ymm6, %ymm6
  vpxor %ymm7, %ymm6, %ymm6
  vpxor %ymm0, %ymm7, %ymm0
  vpxor %ymm5, %ymm3, %ymm3
  vpxor %ymm1, %ymm3, %ymm1
  vpunpcklqdq %ymm6, %ymm10, %ymm3
  vpunpckhqdq %ymm6, %ymm10, %ymm5
  vpsrlq $60, %ymm5, %ymm6
  vmovdqa .LCPI400_1(%rip), %ymm7
  vpshufb %ymm6, %ymm7, %ymm6
  vpxor %ymm6, %ymm3, %ymm3
  vpaddq %ymm5, %ymm5, %ymm6
  vpxor %ymm5, %ymm6, %ymm5
  vpsllq $3, %ymm5, %ymm6
  vpxor %ymm6, %ymm3, %ymm3
  vpxor %ymm5, %ymm3, %ymm3
  vmovdqa %ymm3, 384(%rsp)
  vpunpcklqdq %ymm0, %ymm2, %ymm3
  vpunpckhqdq %ymm0, %ymm2, %ymm0
  vpsrlq $60, %ymm0, %ymm2
  vpshufb %ymm2, %ymm7, %ymm2
  vpxor %ymm2, %ymm3, %ymm2
  vpaddq %ymm0, %ymm0, %ymm3
  vpxor %ymm0, %ymm3, %ymm0
  vpsllq $3, %ymm0, %ymm3
  vpxor %ymm3, %ymm2, %ymm2
  vpxor %ymm0, %ymm2, %ymm0
  vmovdqa %ymm0, 352(%rsp)
  vpunpcklqdq %ymm1, %ymm4, %ymm0
  vpunpckhqdq %ymm1, %ymm4, %ymm1
  vpsrlq $60, %ymm1, %ymm2
  vpshufb %ymm2, %ymm7, %ymm2
  vpxor %ymm2, %ymm0, %ymm0
  vpaddq %ymm1, %ymm1, %ymm2
  vpxor %ymm1, %ymm2, %ymm1
  vpsllq $3, %ymm1, %ymm2
  vpxor %ymm2, %ymm0, %ymm0
  vpxor %ymm1, %ymm0, %ymm0
  vmovdqa %ymm0, 192(%rsp)⸩

theorem s158517_spec [Kraken.Labels] (n : Fin 64 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : Fin 3 → BitVec 256)
    (R : Mem 64 → Prop) (hal : s.regs.rsp.toBitVec.toNat % 32 = 0)
    (ha0 : s.zmms.get (⸨reg| %ymm9 ⸩) = a 0)
    (ha1 : s.zmms.get (⸨reg| %ymm5 ⸩) = a 1)
    (ha2 : s.zmms.get (⸨reg| %ymm6 ⸩) = a 2)
    (hb0 : s.zmms.get (⸨reg| %ymm11 ⸩) = b 0)
    (hb1 : s.zmms.get (⸨reg| %ymm7 ⸩) = b 1)
    (hb2 : s.zmms.get (⸨reg| %ymm8 ⸩) = b 2)
    (ht : Mem.loadInt s.dmem (Kraken.label! ".LCPI400_1").toBitVec 32 = some ((gSpillTable .W256).toNat : Int))
    (htal : isAligned 32 (Kraken.label! ".LCPI400_1").toBitVec = true)
    (hmem : Owned3 (s.regs.rsp.toBitVec + 384) (s.regs.rsp.toBitVec + 352) (s.regs.rsp.toBitVec + 192) R s.dmem)
    (hpost : ∀ (z : RegZmms) (v : Fin 3 → BitVec 256), v = (F192x4.mul ⟨a⟩ ⟨b⟩).regs →
      (∀ r : RegMm, r ≠ .mm0 → r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → r ≠ .mm5 → r ≠ .mm6 → r ≠ .mm7 → r ≠ .mm10 → r ≠ .mm12 → r ≠ .mm13 → r ≠ .mm14 → r ≠ .mm15 → z.get512 r = s.zmms.get512 r) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with zmms := z, dmem := (Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem (s.regs.rsp.toBitVec + 384) 32 (v 0).toInt) (s.regs.rsp.toBitVec + 352) 32 (v 1).toInt) (s.regs.rsp.toBitVec + 192) 32 (v 2).toInt) }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk s158517Prog (List.ofFn n)) s pc ret).All post := by
  field_x4 s158517Prog hpost hmem hal [ha0, ha1, ha2, hb0, hb1, hb2, ht, htal]

end

end ProverAsm.FieldLanes64.Sites.X4_158517
