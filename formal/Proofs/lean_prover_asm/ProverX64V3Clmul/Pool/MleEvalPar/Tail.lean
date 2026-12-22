module

public import ProverAsm.FieldLanes64.Tactic

/-!
# The reduction of `dot_base`'s sums (x86-64)

`mle_eval_par::{closure#0}` reduces `dot_base`'s unreduced sum (`x86_64::reduce`) in eighteen
instructions of `b9` that the symbolic executor does not follow (`vpshufb` by a mask that is not a
literal, `vpextrq`): from the coefficients of `y^0` and `y^1`, their low words `l` in XMM5 and high
words `h` in XMM2 (their top nibbles in XMM3), and that of `y^2`, `e`, in XMM4, with the constant
`G_SPILL_256` in XMM1, `tail_spec` runs them by `field_step_e` to XMM2 the reductions of `l_j, h_j`
and RSI that of `e`.
-/

namespace ProverX64V3Clmul.Pool.MleEvalPar

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Tactic ProverAsm.FieldLanes64.Seq ProverAsm.FieldLanes64.SeqE

@[expose] public section

/-- `b9`'s eighteen instructions from its twelfth: the reductions. -/
def tailProg : Program := ⸨prog|
  vpshufb %xmm3, %xmm1, %xmm3
  vpxor %xmm3, %xmm5, %xmm3
  vpaddq %xmm2, %xmm2, %xmm5
  vpxor %xmm2, %xmm5, %xmm2
  vpsllq $3, %xmm2, %xmm5
  vpxor %xmm5, %xmm3, %xmm3
  vpxor %xmm2, %xmm3, %xmm2
  vpsrlq $60, %xmm4, %xmm3
  vpshufd $238, %xmm3, %xmm3
  vpextrq $1, %xmm4, %rax
  vpshufb %xmm3, %xmm1, %xmm3
  leaq (%rax,%rax), %rdx
  xorq %rax, %rdx
  leaq (,%rdx,8), %rax
  vpxor %xmm3, %xmm4, %xmm3
  vmovq %xmm3, %rsi
  xorq %rax, %rsi
  xorq %rdx, %rsi⸩

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- **The reductions**: XMM2 the reductions of the low and high words `l_j, h_j`, RSI that of
`e0, e1`; RAX, RDX, RSI and XMM2 to XMM5 changed. -/
theorem tail_spec [Kraken.Labels] (n : Fin 18 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (l0 l1 h0 h1 e0 e1 : BitVec 64)
    (h1' : s.zmms.get (⸨reg| %xmm1 ⸩) = gSpill)
    (h2 : s.zmms.get (⸨reg| %xmm2 ⸩) = pair h0 h1)
    (h3 : s.zmms.get (⸨reg| %xmm3 ⸩) = pair (h0 >>> 60) (h1 >>> 60))
    (h4 : s.zmms.get (⸨reg| %xmm4 ⸩) = pair e0 e1)
    (h5 : s.zmms.get (⸨reg| %xmm5 ⸩) = pair l0 l1)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .rax → r ≠ .rdx → r ≠ .rsi → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → r ≠ .mm5 → z.get512 r = s.zmms.get512 r) →
      z.get (⸨reg| %xmm2 ⸩) = pair (ProverAsm.Field.reduceHalves l0 h0) (ProverAsm.Field.reduceHalves l1 h1) →
      regs.get (⸨reg| %rsi ⸩) = ProverAsm.Field.reduceHalves e0 e1 →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk tailProg (List.ofFn n)) s pc ret).All post := by
  simp -failIfUnchanged only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits,
    Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits, take_drop_zero] at h1' h2 h3 h4 h5
  simp only [tailProg, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons, List.zipWith_nil_left]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  field_loop (fail) (field_step_e [h1', h2, h3, h4, h5])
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

end ProverX64V3Clmul.Pool.MleEvalPar
