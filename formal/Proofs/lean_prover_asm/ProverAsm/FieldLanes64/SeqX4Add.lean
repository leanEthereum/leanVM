module

public import ProverAsm.FieldLanes64.SeqX4Mul

/-!
# An inlined `Mixed4::add` of the pinned assembly, on Kraken's semantics

`addProg`, `Mixed4::add` (`x4.rs`: `F192x4 * F64x4`, unreduced, into an accumulator) inlined in
`lean_vm_core::leaf::LeafBlock::fill`, run by Kraken's `Directives.interp` from any state: the
three coefficient registers times the `F64x4`, `vpclmulqdq $0x00` into the even accumulators and
`$0x11` into the odd ones (`add_spec`). Lane `i` of the accumulator gains `c[i] · k[i]`
(`FieldLanes.Mixed4.get_add`).
-/

namespace ProverAsm.FieldLanes64.SeqX4Add

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes
  ProverAsm.FieldLanes64.Seq ProverAsm.FieldLanes64.SeqX4

@[expose] public section

/-- `lean_vm_core::leaf::LeafBlock::fill`, lines 139147 to 139158 of the pinned
`prover-x86v3clmul.s` (block `.LBB382_71`): `Mixed4::add` of `c` (`ymm14`, `ymm13`, `ymm12`) times
`k` (`ymm15`) into the even accumulators `ymm11`, `ymm9`, `ymm7` and the odd ones `ymm10`, `ymm8`,
`ymm6`. -/
def addProg : Program := ⸨prog|
  vpclmulqdq $0, %ymm15, %ymm14, %ymm1
  vpxor %ymm1, %ymm11, %ymm11
  vpclmulqdq $17, %ymm15, %ymm14, %ymm1
  vpxor %ymm1, %ymm10, %ymm10
  vpclmulqdq $0, %ymm15, %ymm13, %ymm1
  vpxor %ymm1, %ymm9, %ymm9
  vpclmulqdq $17, %ymm15, %ymm13, %ymm1
  vpxor %ymm1, %ymm8, %ymm8
  vpclmulqdq $0, %ymm15, %ymm12, %ymm1
  vpxor %ymm7, %ymm1, %ymm7
  vpclmulqdq $17, %ymm15, %ymm12, %ymm1
  vpxor %ymm6, %ymm1, %ymm6⸩

/-- The accumulators of `addProg` in a register file. -/
def mixedAt (z : RegZmms) : Mixed4 :=
  ⟨![z.get (⸨reg| %ymm11 ⸩), z.get (⸨reg| %ymm9 ⸩), z.get (⸨reg| %ymm7 ⸩)],
    ![z.get (⸨reg| %ymm10 ⸩), z.get (⸨reg| %ymm8 ⸩), z.get (⸨reg| %ymm6 ⸩)]⟩

/-- **The accumulators gain `c · k`**: `Mixed4.add`, lane `i` of which is the accumulator's plus
`c[i] · k[i]` (`Mixed4.get_add`). -/
theorem add_spec [Kraken.Labels] (n : Fin 12 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (c : F192x4) (k : F64x4)
    (hc0 : s.zmms.get (⸨reg| %ymm14 ⸩) = c.regs 0) (hc1 : s.zmms.get (⸨reg| %ymm13 ⸩) = c.regs 1)
    (hc2 : s.zmms.get (⸨reg| %ymm12 ⸩) = c.regs 2) (hk : s.zmms.get (⸨reg| %ymm15 ⸩) = k.reg)
    (hpost : ∀ z : RegZmms,
      (∀ r : RegMm, r ≠ .mm1 → r ≠ .mm6 → r ≠ .mm7 → r ≠ .mm8 → r ≠ .mm9 → r ≠ .mm10 →
        r ≠ .mm11 → z.get512 r = s.zmms.get512 r) →
      mixedAt z = (mixedAt s.zmms).add c k →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc) { s with zmms := z }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk addProg (List.ofFn n)) s pc ret).All post := by
  simp only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits] at hc0 hc1 hc2 hk
  simp only [addProg, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
    List.zipWith_nil_left]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  iterate 12
    rw [Directives.interp]
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, AvxOperation.interp,
      AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg, RegZmms.get, RegZmms.set,
      RegZmms.get512, RegZmms.set512, AvxReg.base, ConstExpr.interp!, AvxWidth.bits,
      take_zeroExtend_256, Int64.toBitVec_ofNat, imm_0_take, imm_17_take, hc0, hc1, hc2, hk]
  rw [Directives.interp]
  refine hpost _ ?_ ?_
  · intro r h1 h6 h7 h8 h9 h10 h11
    cases r <;> first | exact absurd rfl ‹_› | (simp only [RegZmms.get512]; exact rfl)
  simp only [mixedAt, Mixed4.add, RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits,
    take_zeroExtend_256, Mixed4.mk.injEq, clmul]
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;> first | rfl | exact BitVec.xor_comm _ _

end

end ProverAsm.FieldLanes64.SeqX4Add
