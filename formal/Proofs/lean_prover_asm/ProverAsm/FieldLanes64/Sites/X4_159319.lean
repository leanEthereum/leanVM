module

public import ProverAsm.FieldLanes64.Tactic

/-! A variant of `F192x4 * F192x4` of the pinned assembly, proved by `field_x4`. -/

namespace ProverAsm.FieldLanes64.Sites.X4_159319

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes
  ProverAsm.FieldLanes64.Tactic Kraken.Stack

@[expose] public section

/-- Lines 159319 to 159382 of the pinned `prover-x86v3clmul.s`. -/
def s159319Prog : Program := ⸨prog|
  vpclmulqdq $0, %ymm4, %ymm1, %ymm0
  vpxor %ymm2, %ymm3, %ymm7
  vpxor %ymm5, %ymm6, %ymm8
  vpclmulqdq $0, %ymm8, %ymm7, %ymm9
  vpxor %ymm0, %ymm9, %ymm9
  vpclmulqdq $0, %ymm5, %ymm2, %ymm10
  vpclmulqdq $0, %ymm6, %ymm3, %ymm11
  vpxor %ymm10, %ymm11, %ymm11
  vpxor %ymm9, %ymm11, %ymm11
  vpxor %ymm1, %ymm2, %ymm12
  vpxor %ymm4, %ymm5, %ymm13
  vpclmulqdq $0, %ymm13, %ymm12, %ymm14
  vpxor %ymm14, %ymm9, %ymm9
  vpxor %ymm0, %ymm10, %ymm0
  vpxor %ymm1, %ymm3, %ymm10
  vpxor %ymm4, %ymm6, %ymm14
  vpclmulqdq $0, %ymm14, %ymm10, %ymm15
  vpxor %ymm0, %ymm15, %ymm0
  vpclmulqdq $17, %ymm13, %ymm12, %ymm12
  vpclmulqdq $17, %ymm14, %ymm10, %ymm10
  vpclmulqdq $17, %ymm8, %ymm7, %ymm7
  vpclmulqdq $17, %ymm4, %ymm1, %ymm8
  vpxor %ymm7, %ymm8, %ymm7
  vpclmulqdq $17, %ymm5, %ymm2, %ymm13
  vpclmulqdq $17, %ymm6, %ymm3, %ymm14
  vpxor %ymm13, %ymm14, %ymm14
  vpxor %ymm7, %ymm14, %ymm14
  vpxor %ymm7, %ymm12, %ymm7
  vpxor %ymm13, %ymm8, %ymm8
  vpxor %ymm10, %ymm8, %ymm8
  vpunpcklqdq %ymm14, %ymm11, %ymm10
  vpunpckhqdq %ymm14, %ymm11, %ymm11
  vpsrlq $60, %ymm11, %ymm12
  vmovdqa .LCPI400_1(%rip), %ymm13
  vpshufb %ymm12, %ymm13, %ymm12
  vpxor %ymm12, %ymm10, %ymm10
  vpaddq %ymm11, %ymm11, %ymm12
  vpxor %ymm11, %ymm12, %ymm11
  vpsllq $3, %ymm11, %ymm12
  vpxor %ymm12, %ymm10, %ymm10
  vpxor %ymm11, %ymm10, %ymm10
  vmovdqa %ymm10, 64(%rsp)
  vpunpcklqdq %ymm7, %ymm9, %ymm10
  vpunpckhqdq %ymm7, %ymm9, %ymm7
  vpsrlq $60, %ymm7, %ymm9
  vpshufb %ymm9, %ymm13, %ymm9
  vpxor %ymm9, %ymm10, %ymm9
  vpaddq %ymm7, %ymm7, %ymm10
  vpxor %ymm7, %ymm10, %ymm7
  vpsllq $3, %ymm7, %ymm10
  vpxor %ymm10, %ymm9, %ymm9
  vpxor %ymm7, %ymm9, %ymm7
  vmovdqa %ymm7, 32(%rsp)
  vpunpcklqdq %ymm8, %ymm0, %ymm7
  vpunpckhqdq %ymm8, %ymm0, %ymm0
  vpsrlq $60, %ymm0, %ymm8
  vpshufb %ymm8, %ymm13, %ymm8
  vpxor %ymm7, %ymm8, %ymm7
  vpaddq %ymm0, %ymm0, %ymm8
  vpxor %ymm0, %ymm8, %ymm0
  vpsllq $3, %ymm0, %ymm8
  vpxor %ymm7, %ymm8, %ymm7
  vpxor %ymm0, %ymm7, %ymm0
  vmovdqa %ymm0, 128(%rsp)⸩

theorem s159319_spec [Kraken.Labels] (n : Fin 64 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : Fin 3 → BitVec 256)
    (R : Mem 64 → Prop) (hal : s.regs.rsp.toBitVec.toNat % 32 = 0)
    (ha0 : s.zmms.get (⸨reg| %ymm1 ⸩) = a 0)
    (ha1 : s.zmms.get (⸨reg| %ymm2 ⸩) = a 1)
    (ha2 : s.zmms.get (⸨reg| %ymm3 ⸩) = a 2)
    (hb0 : s.zmms.get (⸨reg| %ymm4 ⸩) = b 0)
    (hb1 : s.zmms.get (⸨reg| %ymm5 ⸩) = b 1)
    (hb2 : s.zmms.get (⸨reg| %ymm6 ⸩) = b 2)
    (ht : Mem.loadInt s.dmem (Kraken.label! ".LCPI400_1").toBitVec 32 = some ((gSpillTable .W256).toNat : Int))
    (htal : isAligned 32 (Kraken.label! ".LCPI400_1").toBitVec = true)
    (hmem : Owned3 (s.regs.rsp.toBitVec + 64) (s.regs.rsp.toBitVec + 32) (s.regs.rsp.toBitVec + 128) R s.dmem)
    (hpost : ∀ (z : RegZmms) (v : Fin 3 → BitVec 256), v = (F192x4.mul ⟨a⟩ ⟨b⟩).regs →
      (∀ r : RegMm, r ≠ .mm0 → r ≠ .mm7 → r ≠ .mm8 → r ≠ .mm9 → r ≠ .mm10 → r ≠ .mm11 → r ≠ .mm12 → r ≠ .mm13 → r ≠ .mm14 → r ≠ .mm15 → z.get512 r = s.zmms.get512 r) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with zmms := z, dmem := (Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem (s.regs.rsp.toBitVec + 64) 32 (v 0).toInt) (s.regs.rsp.toBitVec + 32) 32 (v 1).toInt) (s.regs.rsp.toBitVec + 128) 32 (v 2).toInt) }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk s159319Prog (List.ofFn n)) s pc ret).All post := by
  field_x4 s159319Prog hpost hmem hal [ha0, ha1, ha2, hb0, hb1, hb2, ht, htal]

end

end ProverAsm.FieldLanes64.Sites.X4_159319
