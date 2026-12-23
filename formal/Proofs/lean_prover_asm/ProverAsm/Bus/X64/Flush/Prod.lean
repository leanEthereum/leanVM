module

public import ProverAsm.Bus.X64.Flush.Quad
import Mathlib.Tactic.IntervalCases

/-!
# `vertical::Message::flush`: the products and the total

After the reductions (`Flush.Reduce`), `flush` scales the four reduced sums by the block's high `eq` factor
`hi[block]` (`mul4([hi; 4], sums)`: two `mul_vec2`, the factor in both blocks of each operand register) and adds the
products to the total, its 96 bytes moved as three `ymm` values. `h_spec` runs the 106 instructions on Kraken's
semantics with every `ymm` value a `quad` of qwords (`Flush.Quad`), the factor loaded from `hi`'s buffer, the total
read and written by aligned moves; the stored values are `hRes`, `mul2`'s products (`FieldE.Batch`) added to the
total qword by qword.
-/

namespace ProverAsm.Bus.X64.Flush

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes
  ProverAsm.FieldE ProverAsm.FieldLanes64.Seq ProverAsm.FieldLanes64.SeqX4
  ProverAsm.FieldLanes64.SeqEBase ProverAsm.FieldLanes64.SeqX4Mul ProverAsm.FieldLanes64
  ProverAsm.FieldLanes64.SeqE ProverAsm.FieldLanes64.Tactic

@[expose] public section

/-- Lines 127 to 232 of `flush`'s body (directives 128 to 233 of `MessageFlush.code`): `hi[block]`'s limbs loaded and
broadcast, the reduced sums packed (`karatsuba_vec2`'s `pack`), two `mul_vec2`s, and the products added to the
total at `384`, `416`, `448(%rdi)`. -/
def hProg : Program := ⸨prog|
  vmovq (%rcx,%rax,8), %xmm3
  vinserti128 $1, %xmm3, %ymm3, %ymm3
  vmovq 8(%rcx,%rax,8), %xmm4
  vinserti128 $1, %xmm4, %ymm4, %ymm4
  vmovq 16(%rcx,%rax,8), %xmm6
  vinserti128 $1, %xmm6, %ymm6, %ymm6
  vmovq %xmm9, %xmm10
  vpbroadcastq %xmm7, %ymm11
  vpblendd $48, %ymm11, %ymm10, %ymm10
  vpsrldq $8, %ymm9, %ymm9
  vpermq $85, %ymm7, %ymm7
  vpblendd $48, %ymm7, %ymm9, %ymm7
  vpermq $212, %ymm8, %ymm8
  vpclmulqdq $0, %ymm10, %ymm3, %ymm11
  vpclmulqdq $0, %ymm7, %ymm4, %ymm12
  vpclmulqdq $0, %ymm8, %ymm6, %ymm13
  vpxor %ymm3, %ymm4, %ymm9
  vpxor %ymm7, %ymm10, %ymm14
  vpclmulqdq $0, %ymm14, %ymm9, %ymm14
  vpxor %ymm8, %ymm10, %ymm15
  vpxor %ymm7, %ymm8, %ymm7
  vpxor %ymm4, %ymm6, %ymm10
  vpclmulqdq $0, %ymm7, %ymm10, %ymm7
  vpxor %ymm7, %ymm11, %ymm7
  vpxor %ymm12, %ymm13, %ymm8
  vpxor %ymm7, %ymm8, %ymm8
  vpxor %ymm7, %ymm14, %ymm7
  vpxor %ymm12, %ymm11, %ymm12
  vpxor %ymm3, %ymm6, %ymm11
  vpclmulqdq $0, %ymm15, %ymm11, %ymm13
  vpxor %ymm13, %ymm12, %ymm12
  vpunpcklqdq %ymm7, %ymm8, %ymm13
  vpunpckhqdq %ymm7, %ymm8, %ymm7
  vpsrlq $60, %ymm7, %ymm8
  vpshufb %ymm8, %ymm0, %ymm8
  vpxor %ymm8, %ymm13, %ymm8
  vpaddq %ymm7, %ymm7, %ymm13
  vpxor %ymm7, %ymm13, %ymm7
  vpsllq $3, %ymm7, %ymm13
  vpxor %ymm13, %ymm8, %ymm8
  vpxor %ymm7, %ymm8, %ymm7
  vpshufd $238, %ymm12, %ymm8
  vpaddq %ymm8, %ymm8, %ymm13
  vpxor %ymm8, %ymm13, %ymm13
  vpsrlq $60, %ymm8, %ymm8
  vpshufb %ymm8, %ymm0, %ymm8
  vpxor %ymm12, %ymm8, %ymm8
  vpsllq $3, %ymm13, %ymm12
  vpxor %ymm8, %ymm12, %ymm8
  vpxor %ymm13, %ymm8, %ymm8
  vmovq %xmm5, %xmm12
  vpbroadcastq %xmm1, %ymm13
  vpblendd $48, %ymm13, %ymm12, %ymm12
  vpsrldq $8, %ymm5, %ymm5
  vpermq $85, %ymm1, %ymm1
  vpblendd $48, %ymm1, %ymm5, %ymm1
  vpxor %ymm1, %ymm12, %ymm5
  vpclmulqdq $0, %ymm5, %ymm9, %ymm5
  vpermq $212, %ymm2, %ymm2
  vpclmulqdq $0, %ymm12, %ymm3, %ymm3
  vpxor %ymm2, %ymm12, %ymm9
  vpclmulqdq $0, %ymm9, %ymm11, %ymm9
  vpclmulqdq $0, %ymm1, %ymm4, %ymm4
  vpclmulqdq $0, %ymm2, %ymm6, %ymm6
  vpxor %ymm2, %ymm1, %ymm1
  vpclmulqdq $0, %ymm1, %ymm10, %ymm1
  vpxor %ymm3, %ymm1, %ymm1
  vpxor %ymm4, %ymm6, %ymm2
  vpxor %ymm1, %ymm2, %ymm2
  vpxor %ymm5, %ymm1, %ymm1
  vpxor %ymm4, %ymm3, %ymm3
  vpxor %ymm3, %ymm9, %ymm3
  vpunpcklqdq %ymm1, %ymm2, %ymm4
  vpunpckhqdq %ymm1, %ymm2, %ymm1
  vpsrlq $60, %ymm1, %ymm2
  vpshufb %ymm2, %ymm0, %ymm2
  vpxor %ymm2, %ymm4, %ymm2
  vpaddq %ymm1, %ymm1, %ymm4
  vpxor %ymm1, %ymm4, %ymm1
  vpsllq $3, %ymm1, %ymm4
  vpxor %ymm4, %ymm2, %ymm2
  vpxor %ymm1, %ymm2, %ymm1
  vpshufd $238, %ymm3, %ymm2
  vpsrlq $60, %ymm2, %ymm4
  vpshufb %ymm4, %ymm0, %ymm0
  vpaddq %ymm2, %ymm2, %ymm4
  vpxor %ymm2, %ymm4, %ymm2
  vpsllq $3, %ymm2, %ymm4
  vpxor %ymm3, %ymm0, %ymm0
  vpxor %ymm0, %ymm4, %ymm0
  vpermq $164, %ymm7, %ymm3
  vinserti128 $1, %xmm8, %ymm0, %ymm4
  vpblendd $48, %ymm4, %ymm3, %ymm3
  vpxor 384(%rdi), %ymm3, %ymm3
  vmovdqa %ymm3, 384(%rdi)
  vpblendd $240, %ymm7, %ymm1, %ymm3
  vpblendd $48, %ymm8, %ymm3, %ymm3
  vpermq $75, %ymm3, %ymm3
  vpxor 416(%rdi), %ymm3, %ymm3
  vpxor %ymm2, %ymm0, %ymm0
  vmovdqa %ymm3, 416(%rdi)
  vpermq $248, %ymm1, %ymm1
  vpshufd $68, %ymm0, %ymm0
  vpblendd $60, %ymm1, %ymm0, %ymm0
  vpxor 448(%rdi), %ymm0, %ymm0
  vmovdqa %ymm0, 448(%rdi)⸩

/-- The factor `hi[block]` as an `F192`. -/
def hF (x : Fin 3 → BitVec 64) : F192 := ⟨x 0, x 1, x 2⟩
/-- The four reduced sums as `F192`s: sum `i`'s coefficients `r (3 i)`, `r (3 i + 1)`, `r (3 i + 2)`. -/
def rF (r : Fin 12 → BitVec 64) : Fin 4 → F192 :=
  ![⟨r 0, r 1, r 2⟩, ⟨r 3, r 4, r 5⟩, ⟨r 6, r 7, r 8⟩, ⟨r 9, r 10, r 11⟩]

/-- The three registers the products end by storing: the total `t` (four `F192`s, twelve qwords) plus
`mul4([hi; 4], sums)`, the scaled sums, as `mul2` of the halves (`mul4` without `avx512f`). -/
def hRes (x : Fin 3 → BitVec 64) (r : Fin 12 → BitVec 64) (t : Fin 12 → BitVec 64) : Fin 3 → BitVec 256 :=
  let p := mul2 (fun _ ↦ hF x) ![rF r 0, rF r 1]
  let q := mul2 (fun _ ↦ hF x) ![rF r 2, rF r 3]
  ![quad (t 0 ^^^ (p 0).c0) (t 1 ^^^ (p 0).c1) (t 2 ^^^ (p 0).c2) (t 3 ^^^ (p 1).c0),
    quad (t 4 ^^^ (p 1).c1) (t 5 ^^^ (p 1).c2) (t 6 ^^^ (q 0).c0) (t 7 ^^^ (q 0).c1),
    quad (t 8 ^^^ (q 0).c2) (t 9 ^^^ (q 1).c0) (t 10 ^^^ (q 1).c1) (t 11 ^^^ (q 1).c2)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **The products and the stores.** With the reduced sums `r` in the registers `r_spec` leaves them in, the table in
YMM0, `hi[block]`'s limbs `x` at RCX + 8 RAX and the total's qwords `t` at RDI + 384, the 106 instructions end with
`hRes x r t` stored at `384`, `416`, `448(%rdi)`, the rest of memory and the general registers unchanged. -/
theorem h_spec [Kraken.Labels] (n : Fin 106 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (r : Fin 12 → BitVec 64)
    (h0 : s.zmms.zmm0 = BitVec.zeroExtend 512 (gSpillTable .W256))
    (h9 : s.zmms.zmm9 = BitVec.zeroExtend 512 (pair (r 0) (r 1)))
    (h7 : s.zmms.zmm7 = BitVec.zeroExtend 512 (pair (r 3) (r 4)))
    (h8 : s.zmms.zmm8 = BitVec.zeroExtend 512 (pair (r 2) (r 5)))
    (h5 : s.zmms.zmm5 = BitVec.zeroExtend 512 (pair (r 6) (r 7)))
    (h1 : s.zmms.zmm1 = BitVec.zeroExtend 512 (pair (r 9) (r 10)))
    (h2 : s.zmms.zmm2 = BitVec.zeroExtend 512 (pair (r 8) (r 11)))
    (x : Fin 3 → BitVec 64)
    (hx0 : Mem.loadInt s.dmem (addrIdx s.regs.rcx.toBitVec s.regs.rax.toBitVec 8 0) 8 = some ((x 0).toNat : Int))
    (hx1 : Mem.loadInt s.dmem (addrIdx s.regs.rcx.toBitVec s.regs.rax.toBitVec 8 8) 8 = some ((x 1).toNat : Int))
    (hx2 : Mem.loadInt s.dmem (addrIdx s.regs.rcx.toBitVec s.regs.rax.toBitVec 8 16) 8 = some ((x 2).toNat : Int))
    (t : Fin 12 → BitVec 64)
    (ht0 : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 384) 32 = some ((quad (t 0) (t 1) (t 2) (t 3)).toNat : Int))
    (ht1 : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 416) 32 = some ((quad (t 4) (t 5) (t 6) (t 7)).toNat : Int))
    (ht2 : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 448) 32 = some ((quad (t 8) (t 9) (t 10) (t 11)).toNat : Int))
    (hal : s.regs.rdi.toBitVec.toNat % 32 = 0)
    (hpost : ∀ (z : RegZmms) (V : Fin 3 → BitVec 256), V = hRes x r t →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with zmms := z,
                 dmem := Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem (s.regs.rdi.toBitVec + 384) 32 (V 0).toInt)
                   (s.regs.rdi.toBitVec + 416) 32 (V 1).toInt) (s.regs.rdi.toBitVec + 448) 32 (V 2).toInt }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk hProg (List.ofFn n)) s pc ret).All post := by
  simp only [addrIdx] at hx0 hx1 hx2
  simp only [hProg, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons, List.zipWith_nil_left]
  have hA : ∀ k : BitVec 64, isAligned 32 (s.regs.rdi.toBitVec + k) = isAligned 32 k := isAligned_add_of hal
  have e1 : ∀ v, Mem.loadInt (Mem.storeInt s.dmem (s.regs.rdi.toBitVec + 384) 32 v) (s.regs.rdi.toBitVec + 416) 32 =
      some ((quad (t 4) (t 5) (t 6) (t 7)).toNat : Int) := fun v ↦ by
    rw [loadInt_storeInt_apart _ _ _ _ _ _ (by rw [add_sub_add]; decide), ht1]
  have e2 : ∀ v w, Mem.loadInt (Mem.storeInt (Mem.storeInt s.dmem (s.regs.rdi.toBitVec + 384) 32 v)
      (s.regs.rdi.toBitVec + 416) 32 w) (s.regs.rdi.toBitVec + 448) 32 = some ((quad (t 8) (t 9) (t 10) (t 11)).toNat : Int) := fun v w ↦ by
    rw [loadInt_storeInt_apart _ _ _ _ _ _ (by rw [add_sub_add]; decide),
      loadInt_storeInt_apart _ _ _ _ _ _ (by rw [add_sub_add]; decide), ht2]
  field_loop
    (refine All_storeAvx' (by rw [hA]; decide)
      (by first | (rw [ht0]; rfl) | (rw [e1]; rfl) | (rw [e2]; rfl)) ?_)
    (field_step [h0, h1, h2, h5, h7, h8, h9, hx0, hx1, hx2, MachineData.load, Width.bytes, Nat.cast_ofNat, BitVec.ofInt_natCast, BitVec.ofNat_toNat, RegOrMem.interp, AvxRegOrMem.interpLow, BitVec.cast_eq, take_1_8, toNat_1_8, zeroExtend_128_eq_pair, take_zeroExtend_128, insert_quad, ofLanes_bcast, blend_48_quad, blend_240_quad, blend_60_quad, alignBytes_8_quad, permuteQwords_quad, take_imm_8, take_238_8, BitVec.setWidth_eq, shuffleDwords_68_quad, take_imm_48, take_imm_60, take_imm_68, take_imm_75, take_imm_85, take_imm_164, take_imm_212, take_imm_240, take_imm_248, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reduceShiftRight, Nat.reducePow, lane_quad_0, lane_quad_1, lane_quad_2, lane_quad_3, xor_quad, clmulQwords_quad, unpack_lo_quad, unpack_hi_quad, mapLanes_quad, packedBinOp_quad, shuffleDwords_238_quad, shuffleBytes_gSpill_quad, take_zeroExtend_256, take_256_pair, take_128_quad, lane_pair_zero, take_64_pair, ht0, e1, e2])
  rw [Directives.interp]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  refine hpost _ ![_, _, _] ?_
  clear hpost e1 e2 hA ht0 ht1 ht2 hx0 hx1 hx2 h0 h1 h2 h5 h7 h8 h9
  funext k
  fin_cases k <;>
    simp only [hRes, mul2, mulVec2, karatsubaVec2, ProverAsm.FieldLanes.fold, pack2_quad, Fin.reduceFinMk,
      ProverAsm.FieldLanes64.reduceHalves, ProverAsm.FieldLanes64.reduceLanes, hF, rF, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.zero_eta, Fin.mk_one, xor_quad, clmulQwords_quad, unpack_lo_quad, unpack_hi_quad,
      mapLanes_quad, shuffleBytes_gSpill_quad, lane_quad_0, lane_quad_1, lane_quad_2, lane_quad_3, Nat.reduceMul,
      Nat.reduceAdd] <;>
    apply eq_of_lane_eq 64 4 <;> intro j hj <;> interval_cases j <;>
    simp only [append_pair, lane_quad_0, lane_quad_1, lane_quad_2, lane_quad_3, add_self_eq_shiftLeft_one] <;>
    simp only [gSpillOf, BitVec.shiftLeft_xor_distrib, BitVec.ushiftRight_xor_distrib, ← BitVec.shiftLeft_add,
      ← BitVec.shiftRight_add, Nat.reduceAdd] <;>
    ac_rfl

end

end ProverAsm.Bus.X64.Flush
