module

public import ProverAsm.FieldLanes64.Tactic
public import ProverAsm.FieldLanes64.SeqEBase

/-!
# `mle_eval`'s two inlined field sites, on Kraken's semantics

`mle_eval` (`primitives::multilinear`) inlines two pieces of `F192` arithmetic that the symbolic
executor does not follow (`vpshufb` by a mask that is not a literal, `vpextrq`):

- `kProg`, directives 199 to 223 (pinned lines 312508 to 312532), `fold_low_k`'s
  `t.mul_base(lo + hi)`: `F192::mul_base` (`x86_64::mul_base_unreduced`, then `x86_64::reduce`) of
  the coordinate `t` (XMM6 its low two words, XMM0 its third) by the `F64` in XMM2's low word, the
  table `G_SPILL_256` in XMM1; the product's words end in R9, XMM3's high word and R13
  (`k_spec`, the shape of `SeqEBase.mulBase_spec` with other registers and the operands in
  registers).
- `rowTailProg`, directives 139 to 156, the reduction of a row's `dot_base` sums: from the
  coefficients' low words `l` in XMM4 and high words `h` in XMM2 (their top nibbles in XMM3), that of
  `y^2`, `e`, in XMM1, the table in XMM0, XMM2 holds the reductions of `l_j, h_j` and R11 that of `e`
  (`rowTail_spec`). It is `MleEvalPar.tailProg` up to the registers but for the order of its tenth
  and eleventh instructions (`vpshufb` before `vpextrq`) and the destination of its fifteenth
  (`vpxor` into XMM1, not XMM3), so it is a variant of its own, proved by the same steps.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Tactic ProverAsm.FieldLanes64.Seq ProverAsm.FieldLanes64.SeqE
  ProverAsm.FieldLanes64.SeqX4 ProverAsm.FieldLanes64.SeqEBase

@[expose] public section

/-- Directives 199 to 223 of `mle_eval`: `t.mul_base(k)`, `t` in XMM6 and XMM0, `k` in XMM2. -/
def kProg : Program := ⸨prog|
  vpclmulqdq $0, %xmm2, %xmm6, %xmm3
  vpclmulqdq $1, %xmm2, %xmm6, %xmm4
  vpclmulqdq $0, %xmm2, %xmm0, %xmm2
  vpunpcklqdq %xmm4, %xmm3, %xmm5
  vpunpckhqdq %xmm4, %xmm3, %xmm3
  vpsrlq $60, %xmm3, %xmm4
  vpshufb %xmm4, %xmm1, %xmm4
  vpxor %xmm4, %xmm5, %xmm4
  vpaddq %xmm3, %xmm3, %xmm5
  vpxor %xmm3, %xmm5, %xmm3
  vpsllq $3, %xmm3, %xmm5
  vpxor %xmm5, %xmm4, %xmm4
  vpxor %xmm3, %xmm4, %xmm3
  vpsrlq $60, %xmm2, %xmm4
  vpshufd $238, %xmm4, %xmm4
  vpshufb %xmm4, %xmm1, %xmm4
  vmovq %xmm3, %r9
  vpextrq $1, %xmm2, %r10
  leaq (%r10,%r10), %r11
  xorq %r10, %r11
  leaq (,%r11,8), %r10
  vpxor %xmm4, %xmm2, %xmm2
  vmovq %xmm2, %r13
  xorq %r10, %r13
  xorq %r11, %r13⸩

/-- Directives 139 to 156 of `mle_eval`: the reductions of a row's sums. -/
def rowTailProg : Program := ⸨prog|
  vpshufb %xmm3, %xmm0, %xmm3
  vpxor %xmm3, %xmm4, %xmm3
  vpaddq %xmm2, %xmm2, %xmm4
  vpxor %xmm2, %xmm4, %xmm2
  vpsllq $3, %xmm2, %xmm4
  vpxor %xmm4, %xmm3, %xmm3
  vpxor %xmm2, %xmm3, %xmm2
  vpsrlq $60, %xmm1, %xmm3
  vpshufd $238, %xmm3, %xmm3
  vpshufb %xmm3, %xmm0, %xmm3
  vpextrq $1, %xmm1, %r9
  leaq (%r9,%r9), %r10
  xorq %r9, %r10
  leaq (,%r10,8), %r9
  vpxor %xmm3, %xmm1, %xmm1
  vmovq %xmm1, %r11
  xorq %r9, %r11
  xorq %r10, %r11⸩

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- **`fold_low_k`'s `mul_base`**: with the coordinate `a` in XMM6 (`c0`, `c1`) and XMM0's low
word (`c2`), the `F64` `k` in XMM2's low word and `G_SPILL_256` in XMM1, the twenty-five
instructions end with the `E` word of R9, XMM3's high word and R13 equal to `a`'s times `ofK k`;
the general registers other than R9, R10, R11, R13 and the vector registers other than XMM2 to
XMM5 kept. -/
theorem k_spec [Kraken.Labels] (n : Fin 25 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a : F192) (k : BitVec 64)
    (h6 : s.zmms.get (⸨reg| %xmm6 ⸩) = pair a.c0 a.c1)
    (h0 : s.zmms.get (⸨reg| %xmm0 ⸩) = pair a.c2 0)
    (h2 : s.zmms.get (⸨reg| %xmm2 ⸩) = pair k 0)
    (h1 : s.zmms.get (⸨reg| %xmm1 ⸩) = gSpill)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r13 → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → r ≠ .mm5 → z.get512 r = s.zmms.get512 r) →
      F192.toE ⟨regs.get (⸨reg| %r9 ⸩), (z.get (⸨reg| %xmm3 ⸩)).lane 64 1,
        regs.get (⸨reg| %r13 ⸩)⟩ = a.toE * ofK (kOf k) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk kProg (List.ofFn n)) s pc ret).All post := by
  simp -failIfUnchanged only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits,
    Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits, take_drop_zero] at h6 h0 h2 h1
  simp only [kProg, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons, List.zipWith_nil_left]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  field_loop (fail) (field_step_e [h6, h0, h2, h1])
  rw [Directives.interp]
  refine hpost _ _ _ ?_ ?_ ?_
  · intro r; intros; cases r <;> first | exact absurd rfl ‹_› | rfl
  · field_frame
  simp only [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits, UInt64.toBitVec_ofBitVec,
    drop_zero_64, take_64_self, RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits,
    take_zeroExtend_128, lane_pair_zero, lane_pair_one]
  rw [← toE_mulBase_eq_mul]
  congr 1
  clear hpost h6 h0 h2 h1
  simp only [ProverAsm.FieldE.mulBase, F192Unreduced.reduce_eq, mulBaseUnreduced_eq, reduce_eq_lanes,
    take_64_eq_lane, add_self_eq_shiftLeft_one, reduce_body', F192.mk.injEq, true_and]
  rw [← pair_lanes (a.c2.clmul k)]
  simp only [mapLanes_pair, shuffleDwords_238_pair, shuffleBytes_gSpill_60, xor_pair, lane_pair_zero,
    lane_pair_one]
  exact reduce_body' _ _

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- **A row's reductions**: XMM2 the reductions of the low and high words `l_j, h_j`, R11 that of
`e0, e1`; R9, R10, R11 and XMM1 to XMM4 changed. -/
theorem rowTail_spec [Kraken.Labels] (n : Fin 18 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (l0 l1 h0 h1 e0 e1 : BitVec 64)
    (h0' : s.zmms.get (⸨reg| %xmm0 ⸩) = gSpill)
    (h2 : s.zmms.get (⸨reg| %xmm2 ⸩) = pair h0 h1)
    (h3 : s.zmms.get (⸨reg| %xmm3 ⸩) = pair (h0 >>> 60) (h1 >>> 60))
    (h1' : s.zmms.get (⸨reg| %xmm1 ⸩) = pair e0 e1)
    (h4 : s.zmms.get (⸨reg| %xmm4 ⸩) = pair l0 l1)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → z.get512 r = s.zmms.get512 r) →
      z.get (⸨reg| %xmm2 ⸩) = pair (ProverAsm.Field.reduceHalves l0 h0) (ProverAsm.Field.reduceHalves l1 h1) →
      regs.get (⸨reg| %r11 ⸩) = ProverAsm.Field.reduceHalves e0 e1 →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk rowTailProg (List.ofFn n)) s pc ret).All post := by
  simp -failIfUnchanged only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits,
    Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits, take_drop_zero] at h0' h2 h3 h1' h4
  simp only [rowTailProg, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons, List.zipWith_nil_left]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  field_loop (fail) (field_step_e [h0', h2, h3, h1', h4])
  rw [Directives.interp]
  refine hpost _ _ _ ?_ ?_ ?_ ?_
  · intro r; intros; cases r <;> first | exact absurd rfl ‹_› | rfl
  · field_frame
  · simp only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits, take_zeroExtend_128,
      shuffleDwords_238_pair, shuffleBytes_gSpill_60, xor_pair, take_64_pair]
    rw [reduce_body, reduce_body]
  · simp only [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits, UInt64.toBitVec_ofBitVec,
      drop_zero_64, take_64_self, shuffleDwords_238_pair, shuffleBytes_gSpill_60, xor_pair, take_64_pair]
    rw [← reduce_body']

end

end ProverX64V3Clmul.Mle.MleEval
