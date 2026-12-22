module

public import ProverAsm.FieldLanes64.SeqVec2
public import ProverAsm.FieldLanes64.SeqE
public import ProverAsm.FieldLanes64.Tactic
public import ProverAsm.FieldE.Lanes
import ProverAsm.Heavy
public meta import Kraken.X64.SIMD
public meta import ProverAsm.FieldLanes64.Mul
public meta import ProverAsm.FieldE.Model

/-!
# `vertical::Message::flush`: the sums' reductions

`flush` (`gkr.rs`) reduces its four unreduced `Sum4`s (`Sum::reduce`, `x4.rs`: the two 128-bit blocks of each
coefficient register `xor`ed, then `gf2_64::reduce`), scales them by the block's high `eq` factor (`mul4`, two
`mul_vec2`) and adds them to the total. `rProg` is the reduction as the pinned assembly schedules it: all in
`xmm` registers, two coefficients per register (`vpunpck{l,h}qdq`), `G_SPILL_256` from `.LCPI404_0`.
`r_spec` runs it on Kraken's semantics, every value a `pair` of qwords (`ProverAsm.FieldE`'s lemmas), each
qword's reduction `reduce_body`.
-/

namespace ProverAsm.Bus.X64.Flush

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes
  ProverAsm.FieldE ProverAsm.FieldLanes64.Seq ProverAsm.FieldLanes64.SeqX4
  ProverAsm.FieldLanes64.SeqEBase ProverAsm.FieldLanes64.SeqX4Mul ProverAsm.FieldLanes64
  ProverAsm.FieldLanes64.SeqE ProverAsm.FieldLanes64.Tactic

@[expose] public section

/-- Lines 32 to 126 of `flush`'s body (directives 33 to 127 of `MessageFlush.code`): the four `Sum4`s, from the
registers the entry loads them into, folded and reduced, two coefficients at a time. -/
def rProg : Program := ⸨prog|
  vextracti128 $1, %ymm0, %xmm12
  vpxor %xmm0, %xmm12, %xmm12
  vpsrlq $60, %xmm12, %xmm0
  vpshufd $238, %xmm0, %xmm13
  vmovdqa .LCPI404_0(%rip), %ymm0
  vpshufb %xmm13, %xmm0, %xmm13
  vextracti128 $1, %ymm11, %xmm14
  vpxor %xmm11, %xmm14, %xmm11
  vextracti128 $1, %ymm1, %xmm14
  vpxor %xmm1, %xmm14, %xmm1
  vpunpcklqdq %xmm1, %xmm11, %xmm14
  vpunpckhqdq %xmm1, %xmm11, %xmm1
  vpaddq %xmm1, %xmm1, %xmm11
  vpxor %xmm1, %xmm11, %xmm11
  vpsrlq $60, %xmm1, %xmm1
  vpshufb %xmm1, %xmm0, %xmm1
  vpxor %xmm1, %xmm14, %xmm1
  vpsllq $3, %xmm11, %xmm14
  vpxor %xmm1, %xmm14, %xmm1
  vpxor %xmm1, %xmm11, %xmm1
  vextracti128 $1, %ymm2, %xmm11
  vpxor %xmm2, %xmm11, %xmm2
  vpsrlq $60, %xmm2, %xmm11
  vpshufd $238, %xmm11, %xmm11
  vpshufb %xmm11, %xmm0, %xmm11
  vpunpcklqdq %xmm13, %xmm11, %xmm11
  vpunpckhqdq %xmm12, %xmm2, %xmm13
  vpaddq %xmm13, %xmm13, %xmm14
  vpxor %xmm13, %xmm14, %xmm13
  vpsllq $3, %xmm13, %xmm14
  vpunpcklqdq %xmm12, %xmm2, %xmm2
  vpxor %xmm2, %xmm14, %xmm2
  vpxor %xmm13, %xmm11, %xmm11
  vpxor %xmm2, %xmm11, %xmm2
  vextracti128 $1, %ymm10, %xmm11
  vpxor %xmm10, %xmm11, %xmm10
  vextracti128 $1, %ymm5, %xmm11
  vpxor %xmm5, %xmm11, %xmm5
  vpunpcklqdq %xmm5, %xmm10, %xmm11
  vpunpckhqdq %xmm5, %xmm10, %xmm5
  vpaddq %xmm5, %xmm5, %xmm10
  vpxor %xmm5, %xmm10, %xmm10
  vpsllq $3, %xmm10, %xmm12
  vpsrlq $60, %xmm5, %xmm5
  vpshufb %xmm5, %xmm0, %xmm5
  vpxor %xmm5, %xmm11, %xmm5
  vpxor %xmm5, %xmm12, %xmm5
  vpxor %xmm5, %xmm10, %xmm5
  vextracti128 $1, %ymm9, %xmm10
  vpxor %xmm9, %xmm10, %xmm9
  vpsrlq $60, %xmm9, %xmm10
  vpshufd $238, %xmm10, %xmm10
  vpshufb %xmm10, %xmm0, %xmm10
  vextracti128 $1, %ymm8, %xmm11
  vpxor %xmm8, %xmm11, %xmm8
  vextracti128 $1, %ymm7, %xmm11
  vpxor %xmm7, %xmm11, %xmm7
  vpunpcklqdq %xmm7, %xmm8, %xmm11
  vpunpckhqdq %xmm7, %xmm8, %xmm7
  vpaddq %xmm7, %xmm7, %xmm8
  vpxor %xmm7, %xmm8, %xmm8
  vpsllq $3, %xmm8, %xmm12
  vpsrlq $60, %xmm7, %xmm7
  vpshufb %xmm7, %xmm0, %xmm7
  vpxor %xmm7, %xmm11, %xmm7
  vpxor %xmm7, %xmm12, %xmm7
  vpxor %xmm7, %xmm8, %xmm7
  vextracti128 $1, %ymm6, %xmm8
  vpxor %xmm6, %xmm8, %xmm6
  vpsrlq $60, %xmm6, %xmm8
  vpshufd $238, %xmm8, %xmm8
  vpshufb %xmm8, %xmm0, %xmm8
  vpunpcklqdq %xmm10, %xmm8, %xmm8
  vpunpckhqdq %xmm9, %xmm6, %xmm10
  vpaddq %xmm10, %xmm10, %xmm11
  vpxor %xmm10, %xmm11, %xmm10
  vpsllq $3, %xmm10, %xmm11
  vpunpcklqdq %xmm9, %xmm6, %xmm6
  vpxor %xmm6, %xmm11, %xmm6
  vpxor %xmm10, %xmm8, %xmm8
  vpxor %xmm6, %xmm8, %xmm8
  vextracti128 $1, %ymm4, %xmm6
  vpxor %xmm4, %xmm6, %xmm4
  vextracti128 $1, %ymm3, %xmm6
  vpxor %xmm3, %xmm6, %xmm3
  vpunpcklqdq %xmm3, %xmm4, %xmm6
  vpunpckhqdq %xmm3, %xmm4, %xmm3
  vpaddq %xmm3, %xmm3, %xmm4
  vpxor %xmm3, %xmm4, %xmm4
  vpsllq $3, %xmm4, %xmm9
  vpsrlq $60, %xmm3, %xmm3
  vpshufb %xmm3, %xmm0, %xmm3
  vpxor %xmm3, %xmm6, %xmm3
  vpxor %xmm3, %xmm9, %xmm3
  vpxor %xmm4, %xmm3, %xmm9⸩


/-- The low 128 bits of the 256-bit table register: `G_SPILL_256`'s first block. -/
theorem take_gSpillTable : (BitVec.zeroExtend 512 (gSpillTable .W256)).take 128 = ProverAsm.FieldE.gSpill := by
  heavy_decide

/-- A reduced coefficient: the fold of `q k`'s two blocks, `gf2_64::reduce`d. -/
def red (q : Fin 12 → Fin 4 → BitVec 64) (k : Fin 12) : BitVec 64 :=
  ProverAsm.Field.reduceHalves (q k 2 ^^^ q k 0) (q k 3 ^^^ q k 1)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **The reductions of the four sums.** Register `k` of sum `i` (`k = 3 i + c`) holds the qwords `q k`, `.LCPI404_0`
the table: the 95 instructions end with the reduced coefficients (`red q k`, the fold of `q k`'s two blocks reduced)
in XMM9, XMM7, XMM8, XMM5, XMM1 and XMM2 and the table in YMM0. -/
theorem r_spec [Kraken.Labels] (n : Fin 95 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (q : Fin 12 → Fin 4 → BitVec 64)
    (hl4 : BitVec.take s.zmms.zmm4 128 = pair (q 0 0) (q 0 1))
    (hh4 : BitVec.lane 128 1 (BitVec.take s.zmms.zmm4 256) = pair (q 0 2) (q 0 3))
    (hl3 : BitVec.take s.zmms.zmm3 128 = pair (q 1 0) (q 1 1))
    (hh3 : BitVec.lane 128 1 (BitVec.take s.zmms.zmm3 256) = pair (q 1 2) (q 1 3))
    (hl6 : BitVec.take s.zmms.zmm6 128 = pair (q 2 0) (q 2 1))
    (hh6 : BitVec.lane 128 1 (BitVec.take s.zmms.zmm6 256) = pair (q 2 2) (q 2 3))
    (hl8 : BitVec.take s.zmms.zmm8 128 = pair (q 3 0) (q 3 1))
    (hh8 : BitVec.lane 128 1 (BitVec.take s.zmms.zmm8 256) = pair (q 3 2) (q 3 3))
    (hl7 : BitVec.take s.zmms.zmm7 128 = pair (q 4 0) (q 4 1))
    (hh7 : BitVec.lane 128 1 (BitVec.take s.zmms.zmm7 256) = pair (q 4 2) (q 4 3))
    (hl9 : BitVec.take s.zmms.zmm9 128 = pair (q 5 0) (q 5 1))
    (hh9 : BitVec.lane 128 1 (BitVec.take s.zmms.zmm9 256) = pair (q 5 2) (q 5 3))
    (hl10 : BitVec.take s.zmms.zmm10 128 = pair (q 6 0) (q 6 1))
    (hh10 : BitVec.lane 128 1 (BitVec.take s.zmms.zmm10 256) = pair (q 6 2) (q 6 3))
    (hl5 : BitVec.take s.zmms.zmm5 128 = pair (q 7 0) (q 7 1))
    (hh5 : BitVec.lane 128 1 (BitVec.take s.zmms.zmm5 256) = pair (q 7 2) (q 7 3))
    (hl2 : BitVec.take s.zmms.zmm2 128 = pair (q 8 0) (q 8 1))
    (hh2 : BitVec.lane 128 1 (BitVec.take s.zmms.zmm2 256) = pair (q 8 2) (q 8 3))
    (hl11 : BitVec.take s.zmms.zmm11 128 = pair (q 9 0) (q 9 1))
    (hh11 : BitVec.lane 128 1 (BitVec.take s.zmms.zmm11 256) = pair (q 9 2) (q 9 3))
    (hl1 : BitVec.take s.zmms.zmm1 128 = pair (q 10 0) (q 10 1))
    (hh1 : BitVec.lane 128 1 (BitVec.take s.zmms.zmm1 256) = pair (q 10 2) (q 10 3))
    (hl0 : BitVec.take s.zmms.zmm0 128 = pair (q 11 0) (q 11 1))
    (hh0 : BitVec.lane 128 1 (BitVec.take s.zmms.zmm0 256) = pair (q 11 2) (q 11 3))
    (ht : Mem.loadInt s.dmem (Kraken.label! ".LCPI404_0").toBitVec 32 = some ((gSpillTable .W256).toNat : Int))
    (htal : isAligned 32 (Kraken.label! ".LCPI404_0").toBitVec = true)
    (hpost : ∀ z : RegZmms, z.get512 .mm0 = BitVec.zeroExtend 512 (gSpillTable .W256) →
      z.get512 .mm9 = BitVec.zeroExtend 512 (pair (red q 0) (red q 1)) →
      z.get512 .mm7 = BitVec.zeroExtend 512 (pair (red q 3) (red q 4)) →
      z.get512 .mm8 = BitVec.zeroExtend 512 (pair (red q 2) (red q 5)) →
      z.get512 .mm5 = BitVec.zeroExtend 512 (pair (red q 6) (red q 7)) →
      z.get512 .mm1 = BitVec.zeroExtend 512 (pair (red q 9) (red q 10)) →
      z.get512 .mm2 = BitVec.zeroExtend 512 (pair (red q 8) (red q 11)) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc) { s with zmms := z }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk rProg (List.ofFn n)) s pc ret).All post := by
  simp only [rProg, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons, List.zipWith_nil_left]
  iterate 95
    field_step [hl4, hh4, hl3, hh3, hl6, hh6, hl8, hh8, hl7, hh7, hl9, hh9, hl10, hh10, hl5, hh5, hl2, hh2, hl11, hh11, hl1, hh1, hl0, hh0, ht, htal, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, take_zeroExtend_128, take_1_8, toNat_1_8, xor_pair, mapLanes_pair, unpack_lo_pair, unpack_hi_pair, packedBinOp_pair, shuffleDwords_238_pair, lane_pair_zero, lane_pair_one, imm_238, take_238_8]
  rw [Directives.interp]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  refine hpost _ rfl ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [RegZmms.get512, take_gSpillTable, shuffleBytes_gSpill_60, lane_pair_zero, red, xor_pair,
      ← reduce_body] <;>
    simp only [add_self_eq_shiftLeft_one, BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add,
      BitVec.ushiftRight_xor_distrib, Nat.reduceAdd] <;>
    congr 2 <;> ac_rfl

end

end ProverAsm.Bus.X64.Flush
