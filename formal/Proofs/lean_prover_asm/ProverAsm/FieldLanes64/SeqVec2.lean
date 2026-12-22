module

public import ProverAsm.FieldLanes64.SeqX4Add
public import ProverAsm.FieldE.Batch
import Mathlib.Tactic.IntervalCases

/-!
# An inlined `mul_vec2` of the pinned assembly, on Kraken's semantics

`mulVec2Prog`, `x86_64::mul_vec2` (`gf2_64x3.rs`: two `E` products in the two 128-bit blocks of
`ymm` registers) inlined in `lean_vm_core::gkr::prove_products_with`, run by Kraken's
`Directives.interp` from any state: `karatsuba_vec2`'s six `vpclmulqdq $0` on the packed
coefficient registers, folded, then `reduce_halves256` for the coefficients of `y^0` and `y^1` and
`reduce_lanes256` (through `vpshufd $238`) for that of `y^2`, with `G_SPILL_256` in `ymm15`
(`mulVec2_spec`). Element `i` is `E`'s product of the factors' elements `i`
(`FieldE.toE_mul2`).
-/

namespace ProverAsm.FieldLanes64.SeqVec2

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes
  ProverAsm.FieldE ProverAsm.FieldLanes64.Seq ProverAsm.FieldLanes64.SeqX4
  ProverAsm.FieldLanes64.SeqEBase ProverAsm.FieldLanes64.SeqX4Mul

@[expose] public section

/-- `lean_vm_core::gkr::prove_products_with`, lines 135885 to 135921 of the pinned
`prover-x86v3clmul.s`: `mul_vec2` of `a` (packed coefficients in `ymm5`, `ymm7`, `ymm8`) and `b`
(in `ymm9`, `ymm1`, `ymm2`), the coefficients of `y^0` and `y^1` to `ymm1`, that of `y^2` to
`ymm2`. -/
def mulVec2Prog : Program := ⸨prog|
  vpclmulqdq $0, %ymm9, %ymm5, %ymm10
  vpclmulqdq $0, %ymm1, %ymm7, %ymm11
  vpclmulqdq $0, %ymm2, %ymm8, %ymm12
  vpxor %ymm5, %ymm7, %ymm6
  vpxor %ymm1, %ymm9, %ymm13
  vpclmulqdq $0, %ymm13, %ymm6, %ymm13
  vpxor %ymm2, %ymm9, %ymm14
  vpxor %ymm1, %ymm2, %ymm1
  vpxor %ymm7, %ymm8, %ymm9
  vpclmulqdq $0, %ymm1, %ymm9, %ymm1
  vpxor %ymm1, %ymm10, %ymm1
  vpxor %ymm11, %ymm12, %ymm2
  vpxor %ymm1, %ymm2, %ymm2
  vpxor %ymm1, %ymm13, %ymm1
  vpxor %ymm11, %ymm10, %ymm11
  vpxor %ymm5, %ymm8, %ymm10
  vpclmulqdq $0, %ymm14, %ymm10, %ymm12
  vpxor %ymm12, %ymm11, %ymm11
  vpunpcklqdq %ymm1, %ymm2, %ymm12
  vpunpckhqdq %ymm1, %ymm2, %ymm1
  vpsrlq $60, %ymm1, %ymm2
  vpshufb %ymm2, %ymm15, %ymm2
  vpxor %ymm2, %ymm12, %ymm2
  vpaddq %ymm1, %ymm1, %ymm12
  vpxor %ymm1, %ymm12, %ymm1
  vpsllq $3, %ymm1, %ymm12
  vpxor %ymm2, %ymm12, %ymm2
  vpxor %ymm1, %ymm2, %ymm1
  vpshufd $238, %ymm11, %ymm2
  vpaddq %ymm2, %ymm2, %ymm12
  vpxor %ymm2, %ymm12, %ymm12
  vpsrlq $60, %ymm2, %ymm2
  vpshufb %ymm2, %ymm15, %ymm2
  vpxor %ymm2, %ymm11, %ymm2
  vpsllq $3, %ymm12, %ymm11
  vpxor %ymm2, %ymm11, %ymm2
  vpxor %ymm2, %ymm12, %ymm2⸩

/-- `pshufd x, 238` on both blocks: each block's high qword twice, `punpckhqdq x, x`. -/
theorem shuffleDwords_238_unpack (d : BitVec 256) (h : 64 ≤ AvxWidth.W256.bits) :
    BitVec.shuffleDwords (w := .W256) d 238#8 = BitVec.unpack (w := .W256) .W64 true d d h := by
  apply eq_of_lane_eq 32 8
  intro i hi
  have hl : ∀ x : BitVec 256, x.lane 32 i = (x.lane (32 * 2) (i / 2)).lane 32 (i % 2) := fun x ↦ by
    rw [lane_lane _ 32 2 _ _ (Nat.mod_lt _ (by omega)), Nat.div_add_mod]
  rw [lane_shuffleDwords d _ i (by simp only [AvxWidth.bits]; omega), hl (BitVec.unpack _ _ _ _ _),
    show 32 * 2 = 64 from rfl,
    lane_unpack (w := .W256) true d d h (i / 2) (by simp only [AvxWidth.bits]; omega), ite_self,
    show 64 = 32 * 2 from rfl, lane_lane _ 32 2 _ _ (Nat.mod_lt _ (by omega))]
  congr 1
  interval_cases i <;> rfl

/-- The `xor` shapes of `reduceLanes256` (`P = H << 1`) in the order this site schedules
`reduce_halves256`'s and `reduce_lanes256`'s. -/
theorem reduce_shape01 (L G H P : BitVec 256) (h : LaneWidth.W64.bits < AvxWidth.W256.bits) :
    (BitVec.mapLanes (simdW := .W256) .W64 (· <<< 3) (P ^^^ H) h ^^^ (L ^^^ G)) ^^^ (P ^^^ H) =
      (L ^^^ (H ^^^ P)) ^^^
        (G ^^^ BitVec.mapLanes (simdW := .W256) .W64 (· <<< 3) (H ^^^ P) h) := by
  rw [BitVec.xor_comm P H]
  ac_rfl

theorem reduce_shape2 (L G H P : BitVec 256) (h : LaneWidth.W64.bits < AvxWidth.W256.bits) :
    (P ^^^ H) ^^^ (BitVec.mapLanes (simdW := .W256) .W64 (· <<< 3) (P ^^^ H) h ^^^ (L ^^^ G)) =
      (L ^^^ (H ^^^ P)) ^^^
        (G ^^^ BitVec.mapLanes (simdW := .W256) .W64 (· <<< 3) (H ^^^ P) h) := by
  rw [BitVec.xor_comm P H]
  ac_rfl

/-- `reduce_halves256` as this site schedules it. -/
theorem reduceHalves256_vec2 (e o : BitVec 256) (h1 h2 h3 h4) :
    (BitVec.mapLanes (simdW := .W256) .W64 (· <<< 3)
          (BitVec.packedBinOp (simdW := .W256) .W64 (fun x1 x2 ↦ x1 + x2)
              (BitVec.unpack (w := .W256) .W64 true e o h1)
              (BitVec.unpack (w := .W256) .W64 true e o h1) h3 ^^^
            BitVec.unpack (w := .W256) .W64 true e o h1) h4 ^^^
        (BitVec.unpack (w := .W256) .W64 false e o h1 ^^^
          BitVec.shuffleBytes (w := .W256) (gSpillTable .W256)
            (BitVec.mapLanes (simdW := .W256) .W64 (fun x ↦ x >>> 60)
              (BitVec.unpack (w := .W256) .W64 true e o h1) h2))) ^^^
      (BitVec.packedBinOp (simdW := .W256) .W64 (fun x1 x2 ↦ x1 + x2)
          (BitVec.unpack (w := .W256) .W64 true e o h1)
          (BitVec.unpack (w := .W256) .W64 true e o h1) h3 ^^^
        BitVec.unpack (w := .W256) .W64 true e o h1) =
      reduceHalves (w := .W256) e o := by
  rw [packedBinOp_add_self, reduceHalves, reduceLanes]
  exact reduce_shape01 _ _ _ _ h4

/-- `reduce_lanes256(d, hi)` with `hi` from `pshufd d, 238`, as this site schedules it. -/
theorem reduceLanes256_vec2 (d : BitVec 256) (h1 h2 h3 h4) :
    (BitVec.packedBinOp (simdW := .W256) .W64 (fun x1 x2 ↦ x1 + x2)
          (BitVec.shuffleDwords (w := .W256) d 238#8)
          (BitVec.shuffleDwords (w := .W256) d 238#8) h3 ^^^
        BitVec.shuffleDwords (w := .W256) d 238#8) ^^^
      (BitVec.mapLanes (simdW := .W256) .W64 (· <<< 3)
          (BitVec.packedBinOp (simdW := .W256) .W64 (fun x1 x2 ↦ x1 + x2)
            (BitVec.shuffleDwords (w := .W256) d 238#8)
            (BitVec.shuffleDwords (w := .W256) d 238#8) h3 ^^^
          BitVec.shuffleDwords (w := .W256) d 238#8) h4 ^^^
        (d ^^^ BitVec.shuffleBytes (w := .W256) (gSpillTable .W256)
          (BitVec.mapLanes (simdW := .W256) .W64 (fun x ↦ x >>> 60)
            (BitVec.shuffleDwords (w := .W256) d 238#8) h2))) =
      reduceLanes (w := .W256) d (BitVec.unpack (w := .W256) .W64 true d d h1) := by
  rw [packedBinOp_add_self, reduceLanes, shuffleDwords_238_unpack d h1]
  exact reduce_shape2 _ _ _ _ h4

/-- **The two products**: element `i` of `ymm1` (qwords `2 i`, `2 i + 1`) and `ymm2` (qword
`2 i`) is `E`'s product of the factors' elements `i`. -/
theorem mulVec2_spec [Kraken.Labels] (n : Fin 37 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : Fin 2 → F192)
    (h5 : s.zmms.get (⸨reg| %ymm5 ⸩) = pack2 fun i ↦ (a i).c0)
    (h7 : s.zmms.get (⸨reg| %ymm7 ⸩) = pack2 fun i ↦ (a i).c1)
    (h8 : s.zmms.get (⸨reg| %ymm8 ⸩) = pack2 fun i ↦ (a i).c2)
    (h9 : s.zmms.get (⸨reg| %ymm9 ⸩) = pack2 fun i ↦ (b i).c0)
    (h1 : s.zmms.get (⸨reg| %ymm1 ⸩) = pack2 fun i ↦ (b i).c1)
    (h2 : s.zmms.get (⸨reg| %ymm2 ⸩) = pack2 fun i ↦ (b i).c2)
    (h15 : s.zmms.get (⸨reg| %ymm15 ⸩) = (gSpillTable .W256))
    (hpost : ∀ z : RegZmms,
      (∀ r : RegMm, r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm6 → r ≠ .mm9 → r ≠ .mm10 → r ≠ .mm11 →
        r ≠ .mm12 → r ≠ .mm13 → r ≠ .mm14 → z.get512 r = s.zmms.get512 r) →
      (∀ i : Fin 2, F192.toE ⟨(z.get (⸨reg| %ymm1 ⸩)).lane 64 (2 * i),
        (z.get (⸨reg| %ymm1 ⸩)).lane 64 (2 * i + 1), (z.get (⸨reg| %ymm2 ⸩)).lane 64 (2 * i)⟩ =
          (a i).toE * (b i).toE) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc) { s with zmms := z }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk mulVec2Prog (List.ofFn n)) s pc ret).All
      post := by
  simp only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits] at h1 h2 h5 h7 h8 h9 h15
  simp only [mulVec2Prog, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
    List.zipWith_nil_left]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  iterate 37
    rw [Directives.interp]
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, AvxOperation.interp,
      AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg, AvxShiftCount.interp,
      RegZmms.get, RegZmms.set, RegZmms.get512, RegZmms.set512, AvxReg.base, ConstExpr.interp!,
      AvxWidth.bits, Width.bits, Width.toLaneWidth, take_zeroExtend_256, Int64.toBitVec_ofNat,
      imm_0_take, take_238_8, take_3_8, take_60_8, show 60 < 64 from by decide,
      show 3 < 64 from by decide, ite_true, h1, h2, h5, h7, h8, h9, h15]
  rw [Directives.interp]
  refine hpost _ ?_ fun i ↦ ?_
  · intro r h1 h2 h6 h9 h10 h11 h12 h13 h14
    cases r <;> first | exact absurd rfl ‹_› | (simp only [RegZmms.get512]; exact rfl)
  rw [← toE_mul2]
  congr 1
  simp only [mul2, mulVec2, F192.mk.injEq, RegZmms.get, RegZmms.get512, AvxReg.base,
    AvxWidth.bits, take_zeroExtend_256]
  refine ⟨congrArg (BitVec.lane 64 _) ((reduceHalves256_vec2 _ _ _ _ _ _).trans
      (congrArg₂ (reduceHalves (w := .W256)) ?_ ?_)),
    congrArg (BitVec.lane 64 _) ((reduceHalves256_vec2 _ _ _ _ _ _).trans
      (congrArg₂ (reduceHalves (w := .W256)) ?_ ?_)),
    congrArg (BitVec.lane 64 _) ((reduceLanes256_vec2 _ _ _ _ _).trans
      (congrArg (fun d : BitVec 256 ↦ reduceLanes (w := .W256) d
        (BitVec.unpack (w := .W256) .W64 true d d (by decide))) ?_))⟩
  all_goals
    simp only [karatsubaVec2, FieldLanes.fold, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      BitVec.xor_comm (pack2 fun i ↦ (a i).c1) (pack2 fun i ↦ (a i).c0),
      BitVec.xor_comm (pack2 fun i ↦ (a i).c2) (pack2 fun i ↦ (a i).c0),
      BitVec.xor_comm (pack2 fun i ↦ (a i).c2) (pack2 fun i ↦ (a i).c1),
      BitVec.xor_comm (pack2 fun i ↦ (b i).c2) (pack2 fun i ↦ (b i).c1)]
  all_goals ac_rfl


end

end ProverAsm.FieldLanes64.SeqVec2
