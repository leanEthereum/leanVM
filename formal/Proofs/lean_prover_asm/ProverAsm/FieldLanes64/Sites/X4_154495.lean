module

public import ProverAsm.FieldLanes64.Tactic

/-! A variant of `F192x4 * F192x4` of the pinned assembly, proved by `field_x4`. -/

namespace ProverAsm.FieldLanes64.Sites.X4_154495

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes
  ProverAsm.FieldLanes64.Tactic Kraken.Stack

@[expose] public section

/-- Lines 154495 to 154558 of the pinned `prover-x86v3clmul.s`. -/
def s154495Prog : Program := ⸨prog|
  vpclmulqdq $0, %ymm4, %ymm1, %ymm0
  vpxor %ymm2, %ymm3, %ymm7
  vpxor %ymm5, %ymm6, %ymm8
  vpclmulqdq $0, %ymm8, %ymm7, %ymm9
  vpxor %ymm0, %ymm9, %ymm9
  vpclmulqdq $0, %ymm5, %ymm2, %ymm10
  vpclmulqdq $0, %ymm6, %ymm3, %ymm11
  vpxor %ymm10, %ymm11, %ymm11
  vpxor %ymm9, %ymm11, %ymm11
  vpxor %ymm1, %ymm2, %ymm13
  vpxor %ymm4, %ymm5, %ymm14
  vpclmulqdq $0, %ymm14, %ymm13, %ymm15
  vpxor %ymm15, %ymm9, %ymm9
  vpxor %ymm0, %ymm10, %ymm0
  vpxor %ymm1, %ymm3, %ymm10
  vpxor %ymm4, %ymm6, %ymm15
  vpclmulqdq $0, %ymm15, %ymm10, %ymm12
  vpxor %ymm0, %ymm12, %ymm0
  vpclmulqdq $17, %ymm4, %ymm1, %ymm1
  vpclmulqdq $17, %ymm5, %ymm2, %ymm2
  vpclmulqdq $17, %ymm6, %ymm3, %ymm3
  vpclmulqdq $17, %ymm14, %ymm13, %ymm4
  vpclmulqdq $17, %ymm15, %ymm10, %ymm5
  vpclmulqdq $17, %ymm8, %ymm7, %ymm6
  vpxor %ymm1, %ymm6, %ymm6
  vpxor %ymm2, %ymm3, %ymm3
  vpxor %ymm6, %ymm3, %ymm3
  vpxor %ymm4, %ymm6, %ymm4
  vpxor %ymm2, %ymm1, %ymm1
  vpxor %ymm5, %ymm1, %ymm1
  vpunpcklqdq %ymm3, %ymm11, %ymm2
  vpunpckhqdq %ymm3, %ymm11, %ymm3
  vpsrlq $60, %ymm3, %ymm5
  vmovdqa .LCPI396_0(%rip), %ymm6
  vpshufb %ymm5, %ymm6, %ymm5
  vpxor %ymm5, %ymm2, %ymm2
  vpaddq %ymm3, %ymm3, %ymm5
  vpxor %ymm3, %ymm5, %ymm3
  vpsllq $3, %ymm3, %ymm5
  vpxor %ymm5, %ymm2, %ymm2
  vpxor %ymm3, %ymm2, %ymm2
  vmovdqa %ymm2, 544(%rsp)
  vpunpcklqdq %ymm4, %ymm9, %ymm2
  vpunpckhqdq %ymm4, %ymm9, %ymm3
  vpsrlq $60, %ymm3, %ymm4
  vpshufb %ymm4, %ymm6, %ymm4
  vpxor %ymm4, %ymm2, %ymm2
  vpaddq %ymm3, %ymm3, %ymm4
  vpxor %ymm3, %ymm4, %ymm3
  vpsllq $3, %ymm3, %ymm4
  vpxor %ymm4, %ymm2, %ymm2
  vpxor %ymm3, %ymm2, %ymm2
  vmovdqa %ymm2, 512(%rsp)
  vpunpcklqdq %ymm1, %ymm0, %ymm2
  vpunpckhqdq %ymm1, %ymm0, %ymm0
  vpsrlq $60, %ymm0, %ymm1
  vpshufb %ymm1, %ymm6, %ymm1
  vpxor %ymm1, %ymm2, %ymm1
  vpaddq %ymm0, %ymm0, %ymm2
  vpxor %ymm0, %ymm2, %ymm0
  vpsllq $3, %ymm0, %ymm2
  vpxor %ymm2, %ymm1, %ymm1
  vpxor %ymm0, %ymm1, %ymm0
  vmovdqa %ymm0, 480(%rsp)⸩

theorem s154495_spec [Kraken.Labels] (n : Fin 64 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : Fin 3 → BitVec 256)
    (R : Mem 64 → Prop) (hal : s.regs.rsp.toBitVec.toNat % 32 = 0)
    (ha0 : s.zmms.get (⸨reg| %ymm1 ⸩) = a 0)
    (ha1 : s.zmms.get (⸨reg| %ymm2 ⸩) = a 1)
    (ha2 : s.zmms.get (⸨reg| %ymm3 ⸩) = a 2)
    (hb0 : s.zmms.get (⸨reg| %ymm4 ⸩) = b 0)
    (hb1 : s.zmms.get (⸨reg| %ymm5 ⸩) = b 1)
    (hb2 : s.zmms.get (⸨reg| %ymm6 ⸩) = b 2)
    (ht : Mem.loadInt s.dmem (Kraken.label! ".LCPI396_0").toBitVec 32 = some ((gSpillTable .W256).toNat : Int))
    (htal : isAligned 32 (Kraken.label! ".LCPI396_0").toBitVec = true)
    (hmem : Owned3 (s.regs.rsp.toBitVec + 544) (s.regs.rsp.toBitVec + 512) (s.regs.rsp.toBitVec + 480) R s.dmem)
    (hpost : ∀ (z : RegZmms) (v : Fin 3 → BitVec 256), v = (F192x4.mul ⟨a⟩ ⟨b⟩).regs →
      (∀ r : RegMm, r ≠ .mm0 → r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → r ≠ .mm5 → r ≠ .mm6 → r ≠ .mm7 → r ≠ .mm8 → r ≠ .mm9 → r ≠ .mm10 → r ≠ .mm11 → r ≠ .mm12 → r ≠ .mm13 → r ≠ .mm14 → r ≠ .mm15 → z.get512 r = s.zmms.get512 r) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with zmms := z, dmem := (Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem (s.regs.rsp.toBitVec + 544) 32 (v 0).toInt) (s.regs.rsp.toBitVec + 512) 32 (v 1).toInt) (s.regs.rsp.toBitVec + 480) 32 (v 2).toInt) }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk s154495Prog (List.ofFn n)) s pc ret).All post := by
  field_x4 s154495Prog hpost hmem hal [ha0, ha1, ha2, hb0, hb1, hb2, ht, htal]

end

end ProverAsm.FieldLanes64.Sites.X4_154495
