module

public import ProverAsm.FieldLanes64.Tactic

/-! A variant of `F192x4 * F192x4` of the pinned assembly, proved by `field_x4`. -/

namespace ProverAsm.FieldLanes64.Sites.X4_159401

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes
  ProverAsm.FieldLanes64.Tactic Kraken.Stack

@[expose] public section

/-- Lines 159401 to 159464 of the pinned `prover-x86v3clmul.s`. -/
def s159401Prog : Program := ⸨prog|
  vpclmulqdq $0, %ymm10, %ymm7, %ymm6
  vpxor %ymm8, %ymm9, %ymm13
  vpxor %ymm11, %ymm12, %ymm14
  vpclmulqdq $0, %ymm14, %ymm13, %ymm15
  vpxor %ymm6, %ymm15, %ymm15
  vpclmulqdq $0, %ymm11, %ymm8, %ymm0
  vpclmulqdq $0, %ymm12, %ymm9, %ymm1
  vpxor %ymm0, %ymm1, %ymm1
  vpxor %ymm1, %ymm15, %ymm3
  vpxor %ymm7, %ymm8, %ymm2
  vpxor %ymm10, %ymm11, %ymm1
  vpclmulqdq $0, %ymm1, %ymm2, %ymm4
  vpxor %ymm4, %ymm15, %ymm4
  vpxor %ymm0, %ymm6, %ymm0
  vpxor %ymm7, %ymm9, %ymm15
  vpxor %ymm10, %ymm12, %ymm6
  vpclmulqdq $0, %ymm6, %ymm15, %ymm5
  vpxor %ymm5, %ymm0, %ymm0
  vpclmulqdq $17, %ymm10, %ymm7, %ymm5
  vpclmulqdq $17, %ymm11, %ymm8, %ymm7
  vpclmulqdq $17, %ymm12, %ymm9, %ymm8
  vpclmulqdq $17, %ymm1, %ymm2, %ymm1
  vpclmulqdq $17, %ymm6, %ymm15, %ymm2
  vpclmulqdq $17, %ymm14, %ymm13, %ymm6
  vpxor %ymm5, %ymm6, %ymm6
  vpxor %ymm7, %ymm8, %ymm8
  vpxor %ymm6, %ymm8, %ymm8
  vpxor %ymm1, %ymm6, %ymm1
  vpxor %ymm7, %ymm5, %ymm5
  vpxor %ymm2, %ymm5, %ymm2
  vpunpcklqdq %ymm8, %ymm3, %ymm5
  vpunpckhqdq %ymm8, %ymm3, %ymm3
  vpsrlq $60, %ymm3, %ymm6
  vmovdqa .LCPI400_1(%rip), %ymm7
  vpshufb %ymm6, %ymm7, %ymm6
  vpxor %ymm6, %ymm5, %ymm5
  vpaddq %ymm3, %ymm3, %ymm6
  vpxor %ymm3, %ymm6, %ymm3
  vpsllq $3, %ymm3, %ymm6
  vpxor %ymm6, %ymm5, %ymm5
  vpxor %ymm3, %ymm5, %ymm3
  vmovdqa %ymm3, 416(%rsp)
  vpunpcklqdq %ymm1, %ymm4, %ymm3
  vpunpckhqdq %ymm1, %ymm4, %ymm1
  vpsrlq $60, %ymm1, %ymm4
  vpshufb %ymm4, %ymm7, %ymm4
  vpxor %ymm4, %ymm3, %ymm3
  vpaddq %ymm1, %ymm1, %ymm4
  vpxor %ymm1, %ymm4, %ymm1
  vpsllq $3, %ymm1, %ymm4
  vpxor %ymm4, %ymm3, %ymm3
  vpxor %ymm1, %ymm3, %ymm1
  vmovdqa %ymm1, 384(%rsp)
  vpunpcklqdq %ymm2, %ymm0, %ymm1
  vpunpckhqdq %ymm2, %ymm0, %ymm0
  vpsrlq $60, %ymm0, %ymm2
  vpshufb %ymm2, %ymm7, %ymm2
  vpxor %ymm2, %ymm1, %ymm1
  vpaddq %ymm0, %ymm0, %ymm2
  vpxor %ymm0, %ymm2, %ymm0
  vpsllq $3, %ymm0, %ymm2
  vpxor %ymm2, %ymm1, %ymm1
  vpxor %ymm0, %ymm1, %ymm0
  vmovdqa %ymm0, 352(%rsp)⸩

theorem s159401_spec [Kraken.Labels] (n : Fin 64 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : Fin 3 → BitVec 256)
    (R : Mem 64 → Prop) (hal : s.regs.rsp.toBitVec.toNat % 32 = 0)
    (ha0 : s.zmms.get (⸨reg| %ymm7 ⸩) = a 0)
    (ha1 : s.zmms.get (⸨reg| %ymm8 ⸩) = a 1)
    (ha2 : s.zmms.get (⸨reg| %ymm9 ⸩) = a 2)
    (hb0 : s.zmms.get (⸨reg| %ymm10 ⸩) = b 0)
    (hb1 : s.zmms.get (⸨reg| %ymm11 ⸩) = b 1)
    (hb2 : s.zmms.get (⸨reg| %ymm12 ⸩) = b 2)
    (ht : Mem.loadInt s.dmem (Kraken.label! ".LCPI400_1").toBitVec 32 = some ((gSpillTable .W256).toNat : Int))
    (htal : isAligned 32 (Kraken.label! ".LCPI400_1").toBitVec = true)
    (hmem : Owned3 (s.regs.rsp.toBitVec + 416) (s.regs.rsp.toBitVec + 384) (s.regs.rsp.toBitVec + 352) R s.dmem)
    (hpost : ∀ (z : RegZmms) (v : Fin 3 → BitVec 256), v = (F192x4.mul ⟨a⟩ ⟨b⟩).regs →
      (∀ r : RegMm, r ≠ .mm0 → r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → r ≠ .mm5 → r ≠ .mm6 → r ≠ .mm7 → r ≠ .mm8 → r ≠ .mm13 → r ≠ .mm14 → r ≠ .mm15 → z.get512 r = s.zmms.get512 r) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with zmms := z, dmem := (Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem (s.regs.rsp.toBitVec + 416) 32 (v 0).toInt) (s.regs.rsp.toBitVec + 384) 32 (v 1).toInt) (s.regs.rsp.toBitVec + 352) 32 (v 2).toInt) }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk s159401Prog (List.ofFn n)) s pc ret).All post := by
  field_x4 s159401Prog hpost hmem hal [ha0, ha1, ha2, hb0, hb1, hb2, ht, htal]

end

end ProverAsm.FieldLanes64.Sites.X4_159401
