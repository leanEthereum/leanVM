module

public import ProverAsm.FieldLanes64.SeqX4

open Kraken.X64 (Operation)

/-!
# An inlined `F192::mul_base` of the pinned assembly, on Kraken's semantics

`mulBaseProg`, `F192::mul_base` (`x86_64::mul_base_unreduced`, then `x86_64::reduce`) inlined in
`lean_vm_core::leaf::push_terms`, block `.LBB383_3`, run by Kraken's `Directives.interp` from any
state: the `F192` factor loaded from `(%r15)` (`[c0, c1]`) and `16(%r15)` (`c2`), the `F64`
factor from `24(%rdi)`, `G_SPILL_256`'s first 16 bytes from `.LCPI383_0`; the product's limbs end in
`xmm1` (`c0`, `c1`) and `rsi` (`c2`), and their `E` word is the factor's times `ofK k`
(`mulBase_spec`, through `ProverAsm.FieldE.toE_mulBase_eq_mul`).
-/

namespace ProverAsm.FieldLanes64.SeqEBase

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Seq ProverAsm.FieldLanes64.SeqE ProverAsm.FieldLanes64.SeqX4

@[expose] public section

/-- `lean_vm_core::leaf::push_terms`, block `.LBB383_3`, lines 139785 to 139813 of the pinned
`prover-x86v3clmul.s`: `F192::mul_base` of the `F192` at `(%r15)` by the `F64` at `24(%rdi)`, the
limbs to `xmm1` and `rsi`. -/
def mulBaseProg : Program := ⸨prog|
  vmovq 24(%rdi), %xmm0
  vmovdqu (%r15), %xmm1
  vmovq 16(%r15), %xmm2
  vpclmulqdq $0, %xmm0, %xmm1, %xmm3
  vpclmulqdq $1, %xmm0, %xmm1, %xmm1
  vpclmulqdq $0, %xmm0, %xmm2, %xmm0
  vpunpcklqdq %xmm1, %xmm3, %xmm2
  vpunpckhqdq %xmm1, %xmm3, %xmm1
  vpsrlq $60, %xmm1, %xmm3
  vmovdqa .LCPI383_0(%rip), %xmm4
  vpshufb %xmm3, %xmm4, %xmm3
  vpxor %xmm3, %xmm2, %xmm2
  vpaddq %xmm1, %xmm1, %xmm3
  vpxor %xmm1, %xmm3, %xmm1
  vpsllq $3, %xmm1, %xmm3
  vpxor %xmm3, %xmm2, %xmm2
  vpxor %xmm1, %xmm2, %xmm1
  vpsrlq $60, %xmm0, %xmm2
  vpshufd $238, %xmm2, %xmm2
  vpshufb %xmm2, %xmm4, %xmm2
  vpextrq $1, %xmm0, %rax
  leaq (%rax,%rax), %rcx
  xorq %rax, %rcx
  leaq (,%rcx,8), %rax
  vmovq %xmm2, %rdx
  vmovq %xmm0, %rsi
  xorq %rdx, %rsi
  xorq %rax, %rsi
  xorq %rcx, %rsi⸩

/-- A `sym(%rip)` address as Kraken computes it: the symbol's. -/
theorem addr_rip (X Y : Int64) : BitVec.ofInt 64 (X.toInt + 0 + (Y - X).toInt) = Y.toBitVec := by
  rw [Int.add_zero, BitVec.ofInt_add, ← Int64.toInt_toBitVec, ← Int64.toInt_toBitVec,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt, Int64.toBitVec_sub]
  bv_omega

/-- An address `d(%r)` of a general-register load, as Kraken computes it. -/
theorem addr_disp' (x : BitVec 64) (d : Int64) :
    BitVec.ofInt 64 (x.toInt + 0 + d.toInt) = x + d.toBitVec := by
  rw [Int.add_zero, BitVec.ofInt_add, BitVec.ofInt_toInt, ← Int64.toInt_toBitVec,
    BitVec.ofInt_toInt]

theorem take_0_8 : BitVec.take (0 : BitVec 64) 8 = 0#8 := rfl
theorem take_1_8 : BitVec.take (1 : BitVec 64) 8 = 1#8 := rfl
theorem take_238_8 : BitVec.take (238 : BitVec 64) 8 = 238#8 := rfl
theorem take_3_8 : (BitVec.take (3 : BitVec 64) 8).toNat = 3 := rfl
theorem take_60_8 : (BitVec.take (60 : BitVec 64) 8).toNat = 60 := rfl
theorem toNat_1_8 : (1#8).toNat = 1 := rfl

theorem getLsbD_1_0 : (1#8).getLsbD 0 = true := rfl
theorem getLsbD_1_4 : (1#8).getLsbD 4 = false := rfl

/-- **`F192::mul_base` in `leaf::push_terms`, on Kraken's semantics.** With the `F192` factor `a` at
`(%r15)` (`[c0, c1]`, 16 bytes) and `16(%r15)` (`c2`), the `F64` factor `k` at `24(%rdi)`, and
`G_SPILL_256`'s first 16 bytes at the 16-byte aligned `.LCPI383_0`, the twenty-nine instructions (of
any sizes `n i`, from any position `pc`) end in the continuation with the `E` word of `xmm1`'s
qwords and `rsi` equal to `a`'s times `ofK k`; the general registers other than `rax`, `rcx`,
`rdx`, `rsi`, the vector registers other than `xmm0` to `xmm4`, and the memory unchanged, the
flags arbitrary. -/
theorem mulBase_spec [Kraken.Labels] (n : Fin 29 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a : F192) (k : BitVec 64)
    (ha01 : Mem.loadInt s.dmem s.regs.r15.toBitVec 16 = some ((pair a.c0 a.c1).toNat : Int))
    (ha2 : Mem.loadInt s.dmem (s.regs.r15.toBitVec + 16) 8 = some (a.c2.toNat : Int))
    (hk : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 24) 8 = some (k.toNat : Int))
    (ht : Mem.loadInt s.dmem (Kraken.label! ".LCPI383_0").toBitVec 16 = some (FieldE.gSpill.toNat : Int))
    (htal : isAligned 16 (Kraken.label! ".LCPI383_0").toBitVec = true)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm0 → r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 →
        z.get512 r = s.zmms.get512 r) →
      F192.toE ⟨(z.get (⸨reg| %xmm1 ⸩)).lane 64 0, (z.get (⸨reg| %xmm1 ⸩)).lane 64 1,
        regs.get (⸨reg| %rsi ⸩)⟩ = a.toE * ofK (kOf k) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk mulBaseProg (List.ofFn n)) s pc ret).All
      post := by
  simp only [mulBaseProg, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
    List.zipWith_nil_left]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  iterate 29
    intros
    rw [Directives.interp]
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, AvxOperation.interp,
      AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg, AvxShiftCount.interp,
      Operation.interp, RegOrMem.interp, Operand.interp, MachineData.set, MachineData.setReg,
      MachineData.load, MachineData.loadAvx, Kraken.Effects.All_require_read_access, RegZmms.get,
      RegZmms.set, RegZmms.get512, RegZmms.set512, AvxReg.base, ConstExpr.interp!, AvxWidth.bits,
      AvxWidth.bytes, Width.bits, Width.bytes, AddrExpr.interp, Reg64s.get, Reg64s.set,
      Reg64s.get64, Reg64s.set64, Reg.base, Reg.offset, BitVec.toAddressSize, BitVec.signed,
      take_64_self, addr_disp', add_zero_64, addr_rip, Int64.toBitVec_ofNat, ha01, ha2, hk, ht,
      htal, Bool.false_and, Bool.false_eq_true, ite_false, Bool.not_true, Bool.and_false,
      ofInt_toNat, take_zeroExtend_128, setWidth_eq_pair, clmulQwords_pair, getLsbD_0_0,
      getLsbD_0_4, getLsbD_1_0, getLsbD_1_4, ite_true, unpack_lo_pair, unpack_hi_pair,
      show 60 < 64 from by decide, show 3 < 64 from by decide, mapLanes_pair, packedBinOp_pair,
      shuffleBytes_gSpill_60, xor_pair, Width.toLaneWidth, UInt64.toBitVec_ofBitVec,
      BitVec.setWidth_eq, lea_double, lea_times8, Nat.reduceDiv, Nat.cast_one, Nat.cast_ofNat,
      Int.zero_add, drop_zero_64, spill_high, take_0_8, take_1_8, take_238_8, take_3_8, take_60_8,
      toNat_1_8, Nat.one_mod]
  intros
  rw [Directives.interp]
  refine hpost _ _ _ ?_ ?_ ?_
  · intro r h1 h2 h3 h4
    cases r <;> first | contradiction | rfl
  · intro r h0 h1 h2 h3 h4
    cases r <;> first | exact absurd rfl ‹_› | (simp only [RegZmms.get512]; exact rfl)
  simp only [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits, UInt64.toBitVec_ofBitVec,
    drop_zero_64, take_64_self, RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits,
    take_zeroExtend_128, lane_pair_zero, lane_pair_one]
  rw [← toE_mulBase_eq_mul]
  congr 1
  clear hpost ha01 ha2 hk ht htal
  simp only [FieldE.mulBase, F192Unreduced.reduce_eq, mulBaseUnreduced_eq, reduce_eq_lanes,
    take_64_eq_lane, add_self_eq_shiftLeft_one, reduce_body']


end

end ProverAsm.FieldLanes64.SeqEBase
