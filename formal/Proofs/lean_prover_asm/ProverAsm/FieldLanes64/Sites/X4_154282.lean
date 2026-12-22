module

public import ProverAsm.FieldLanes64.Tactic

/-! A variant of `F192x4 * F192x4` of the pinned assembly, proved by `field_x4`. -/

namespace ProverAsm.FieldLanes64.Sites.X4_154282

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes
  ProverAsm.FieldLanes64.Tactic Kraken.Stack

@[expose] public section

/-- Lines 154282 to 154347 of the pinned `prover-x86v3clmul.s`. -/
def s154282Prog : Program := ⸨prog|
  vpclmulqdq $0, %ymm5, %ymm3, %ymm0
  vmovdqa 736(%rsp), %ymm4
  vmovdqa 1056(%rsp), %ymm9
  vpxor %ymm4, %ymm9, %ymm1
  vpxor %ymm6, %ymm7, %ymm2
  vpclmulqdq $0, %ymm2, %ymm1, %ymm10
  vpxor %ymm0, %ymm10, %ymm10
  vpclmulqdq $0, %ymm6, %ymm4, %ymm11
  vpclmulqdq $0, %ymm7, %ymm9, %ymm12
  vpxor %ymm11, %ymm12, %ymm12
  vpxor %ymm10, %ymm12, %ymm12
  vpxor %ymm4, %ymm3, %ymm13
  vpxor %ymm5, %ymm6, %ymm14
  vpclmulqdq $0, %ymm14, %ymm13, %ymm15
  vpxor %ymm15, %ymm10, %ymm10
  vpxor %ymm0, %ymm11, %ymm0
  vpxor %ymm3, %ymm9, %ymm11
  vpxor %ymm5, %ymm7, %ymm15
  vpclmulqdq $0, %ymm15, %ymm11, %ymm8
  vpxor %ymm0, %ymm8, %ymm0
  vpclmulqdq $17, %ymm14, %ymm13, %ymm8
  vpclmulqdq $17, %ymm15, %ymm11, %ymm11
  vpclmulqdq $17, %ymm2, %ymm1, %ymm1
  vpclmulqdq $17, %ymm5, %ymm3, %ymm2
  vpclmulqdq $17, %ymm6, %ymm4, %ymm5
  vpclmulqdq $17, %ymm7, %ymm9, %ymm6
  vpxor %ymm2, %ymm1, %ymm1
  vpxor %ymm5, %ymm6, %ymm6
  vpxor %ymm1, %ymm6, %ymm6
  vpxor %ymm1, %ymm8, %ymm1
  vpxor %ymm5, %ymm2, %ymm2
  vpxor %ymm2, %ymm11, %ymm2
  vpunpcklqdq %ymm6, %ymm12, %ymm5
  vpunpckhqdq %ymm6, %ymm12, %ymm6
  vpsrlq $60, %ymm6, %ymm7
  vmovdqa .LCPI396_0(%rip), %ymm8
  vpshufb %ymm7, %ymm8, %ymm7
  vpxor %ymm7, %ymm5, %ymm5
  vpaddq %ymm6, %ymm6, %ymm7
  vpxor %ymm6, %ymm7, %ymm6
  vpsllq $3, %ymm6, %ymm7
  vpxor %ymm7, %ymm5, %ymm5
  vpxor %ymm6, %ymm5, %ymm5
  vmovdqa %ymm5, 672(%rsp)
  vpunpcklqdq %ymm1, %ymm10, %ymm5
  vpunpckhqdq %ymm1, %ymm10, %ymm1
  vpsrlq $60, %ymm1, %ymm6
  vpshufb %ymm6, %ymm8, %ymm6
  vpxor %ymm6, %ymm5, %ymm5
  vpaddq %ymm1, %ymm1, %ymm6
  vpxor %ymm1, %ymm6, %ymm1
  vpsllq $3, %ymm1, %ymm6
  vpxor %ymm6, %ymm5, %ymm5
  vpxor %ymm1, %ymm5, %ymm1
  vmovdqa %ymm1, 640(%rsp)
  vpunpcklqdq %ymm2, %ymm0, %ymm1
  vpunpckhqdq %ymm2, %ymm0, %ymm0
  vpsrlq $60, %ymm0, %ymm2
  vpshufb %ymm2, %ymm8, %ymm2
  vpxor %ymm2, %ymm1, %ymm1
  vpaddq %ymm0, %ymm0, %ymm2
  vpxor %ymm0, %ymm2, %ymm0
  vpsllq $3, %ymm0, %ymm2
  vpxor %ymm2, %ymm1, %ymm1
  vpxor %ymm0, %ymm1, %ymm0
  vmovdqa %ymm0, 608(%rsp)⸩

theorem s154282_spec [Kraken.Labels] (n : Fin 66 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : Fin 3 → BitVec 256)
    (R : Mem 64 → Prop) (hal : s.regs.rsp.toBitVec.toNat % 32 = 0)
    (ha0 : s.zmms.get (⸨reg| %ymm3 ⸩) = a 0)
    (ha1 : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 736) 32 = some ((a 1).toNat : Int))
    (ha2 : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 1056) 32 = some ((a 2).toNat : Int))
    (hb0 : s.zmms.get (⸨reg| %ymm5 ⸩) = b 0)
    (hb1 : s.zmms.get (⸨reg| %ymm6 ⸩) = b 1)
    (hb2 : s.zmms.get (⸨reg| %ymm7 ⸩) = b 2)
    (ht : Mem.loadInt s.dmem (Kraken.label! ".LCPI396_0").toBitVec 32 = some ((gSpillTable .W256).toNat : Int))
    (htal : isAligned 32 (Kraken.label! ".LCPI396_0").toBitVec = true)
    (hmem : Owned3 (s.regs.rsp.toBitVec + 672) (s.regs.rsp.toBitVec + 640) (s.regs.rsp.toBitVec + 608) R s.dmem)
    (hpost : ∀ (z : RegZmms) (v : Fin 3 → BitVec 256), v = (F192x4.mul ⟨a⟩ ⟨b⟩).regs →
      (∀ r : RegMm, r ≠ .mm0 → r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm4 → r ≠ .mm5 → r ≠ .mm6 → r ≠ .mm7 → r ≠ .mm8 → r ≠ .mm9 → r ≠ .mm10 → r ≠ .mm11 → r ≠ .mm12 → r ≠ .mm13 → r ≠ .mm14 → r ≠ .mm15 → z.get512 r = s.zmms.get512 r) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with zmms := z, dmem := (Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem (s.regs.rsp.toBitVec + 672) 32 (v 0).toInt) (s.regs.rsp.toBitVec + 640) 32 (v 1).toInt) (s.regs.rsp.toBitVec + 608) 32 (v 2).toInt) }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk s154282Prog (List.ofFn n)) s pc ret).All post := by
  field_x4 s154282Prog hpost hmem hal [ha0, ha1, ha2, hb0, hb1, hb2, ht, htal]

end

end ProverAsm.FieldLanes64.Sites.X4_154282
