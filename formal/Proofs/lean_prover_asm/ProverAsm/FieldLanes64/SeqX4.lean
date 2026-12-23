module

public import ProverAsm.FieldLanes64.SeqE
public import ProverAsm.FieldLanes.X4
public import Kraken.Stack

/-!
# An inlined four-lane `F192` product of the pinned assembly, on Kraken's semantics

`mulSumProg`, `F192x4::mul_sum` (`x4.rs`) inlined in `lean_vm_core::gkr::vertical::message`,
run by Kraken's `Directives.interp` from any state: the six coefficient registers of the factors
loaded from the stack, Karatsuba's six products, each the sum of `vpclmulqdq $0x00` and `$0x11`,
folded, and the three `Sum4` registers stored back to the stack (`mulSum_spec`). Their reduction is
the sum over the lanes of `E`'s products (`FieldLanes.Sum4.reduce_mulSum`).
-/

namespace ProverAsm.FieldLanes64.SeqX4

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes
  ProverAsm.FieldLanes64.Seq ProverAsm.FieldLanes64.SeqE Kraken.Stack

@[expose] public section

/-- `lean_vm_core::gkr::vertical::message`, lines 154630 to 154668 of the pinned
`prover-x86v3clmul.s`: `F192x4::mul_sum` of `a` (coefficients at `320`, `64`, `128(%rsp)`) and `b`
(at `32`, `0`, `96(%rsp)`), the `Sum4` registers stored at `800`, `352`, `384(%rsp)`. -/
def mulSumProg : Program := ⸨prog|
  vmovdqa 320(%rsp), %ymm13
  vmovdqa 32(%rsp), %ymm8
  vpclmulqdq $0, %ymm8, %ymm13, %ymm0
  vpclmulqdq $17, %ymm8, %ymm13, %ymm1
  vpxor %ymm0, %ymm1, %ymm10
  vmovdqa 64(%rsp), %ymm0
  vmovdqa (%rsp), %ymm12
  vpclmulqdq $0, %ymm12, %ymm0, %ymm1
  vpclmulqdq $17, %ymm12, %ymm0, %ymm2
  vpxor %ymm1, %ymm2, %ymm1
  vmovdqa 128(%rsp), %ymm7
  vmovdqa 96(%rsp), %ymm9
  vpclmulqdq $0, %ymm9, %ymm7, %ymm2
  vpclmulqdq $17, %ymm9, %ymm7, %ymm3
  vpxor %ymm3, %ymm2, %ymm2
  vpxor %ymm0, %ymm13, %ymm3
  vpxor %ymm12, %ymm8, %ymm4
  vpclmulqdq $0, %ymm4, %ymm3, %ymm5
  vpclmulqdq $17, %ymm4, %ymm3, %ymm3
  vpxor %ymm5, %ymm3, %ymm3
  vpxor %ymm7, %ymm13, %ymm4
  vpxor %ymm9, %ymm8, %ymm5
  vpclmulqdq $0, %ymm5, %ymm4, %ymm11
  vpclmulqdq $17, %ymm5, %ymm4, %ymm4
  vpxor %ymm4, %ymm11, %ymm4
  vpxor %ymm7, %ymm0, %ymm5
  vpxor %ymm9, %ymm12, %ymm11
  vpclmulqdq $0, %ymm11, %ymm5, %ymm12
  vpclmulqdq $17, %ymm11, %ymm5, %ymm5
  vpxor %ymm5, %ymm12, %ymm5
  vpxor %ymm5, %ymm10, %ymm5
  vpxor %ymm1, %ymm2, %ymm2
  vpxor %ymm5, %ymm2, %ymm2
  vmovdqa %ymm2, 800(%rsp)
  vpxor %ymm5, %ymm3, %ymm2
  vmovdqa %ymm2, 352(%rsp)
  vpxor %ymm1, %ymm10, %ymm0
  vpxor %ymm0, %ymm4, %ymm0
  vmovdqa %ymm0, 384(%rsp)⸩

/-! ## Memory lemmas -/

/-- An address `d(%r)` as Kraken computes it. -/
theorem addr_disp (x : BitVec 64) (d : Int64) :
    BitVec.zeroExtend 64 (BitVec.ofInt 64 (x.toInt + 0 + d.toInt)) = x + d.toBitVec := by
  rw [Int.add_zero, BitVec.ofInt_add, BitVec.ofInt_toInt, ← Int64.toInt_toBitVec,
    BitVec.ofInt_toInt]
  exact BitVec.setWidth_eq _

theorem imm_0_take : BitVec.take (0 : BitVec 64) 8 = 0#8 := rfl
theorem imm_17_take : BitVec.take (17 : BitVec 64) 8 = 17#8 := rfl

theorem add_zero_64 (x : BitVec 64) : x + (0 : BitVec 64) = x := BitVec.add_zero x

/-- An offset `k ≡ 0 (mod 32)` from a 32-byte aligned address is aligned. -/
theorem isAligned_add (x : BitVec 64) (k : Nat) (hx : x.toNat % 32 = 0) (hk : k % 32 = 0) :
    isAligned 32 (x + BitVec.ofNat 64 k) = true := by
  simp only [isAligned, beq_iff_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Owned bytes can be loaded. -/
theorem isSome_loadInt_of_owned {a : BitVec 64} {R : Mem 64 → Prop} {m : DataMem}
    (h : m =⋆ Kraken.Stack.Owned 32 a ⋆ R) : (Mem.loadInt m a 32).isSome := by
  obtain ⟨bs, hl, hs⟩ := Kraken.Stack.Owned.elim h
  rw [Mem.loadInt_sep bs a 32 R m hs hl (by norm_num)]
  rfl

/-- A store to owned bytes keeps them owned and the rest as it was. -/
theorem owned_storeInt {a : BitVec 64} {R : Mem 64 → Prop} {m : DataMem}
    (h : m =⋆ Kraken.Stack.Owned 32 a ⋆ R) (v : Int) :
    Mem.storeInt m a 32 v =⋆ Kraken.Stack.Owned 32 a ⋆ R := by
  obtain ⟨bs, hl, hs⟩ := Kraken.Stack.Owned.elim h
  exact Kraken.Stack.Owned.intro (Mem.storeInt_sep a 32 bs R m ⟨hs, hl⟩ v) (Int.toBytes_length _ _)

/-- `vmovdqa` of a `ymm` register to owned, aligned memory. -/
theorem All_storeAvx' {s : MachineData} {addr : BitVec 64} {v : BitVec 256}
    {ret : MachineData → Effects} {post : MachineState → Prop}
    (ha : isAligned 32 addr = true) (h : (Mem.loadInt s.dmem addr 32).isSome)
    (hk : (ret { s with dmem := Mem.storeInt s.dmem addr 32 v.toInt }).All post) :
    (s.storeAvx (w := .W256) addr v ret true).All post := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
  exact Effects.All_storeAvx (fun _ ↦ ha) hi hk

/-- **`F192x4::mul_sum` in `gkr::vertical::message`, on Kraken's semantics.** With `rsp` 32-byte
aligned, the coefficient registers of `a` at `320`, `64`, `128(%rsp)` and of `b` at `32`, `0`,
`96(%rsp)`, and the three result slots at `800`, `352`, `384(%rsp)` owned apart from the rest of the
memory `R`, the thirty-nine instructions (of any sizes `n i`, from any position `pc`) end in the
continuation with the three registers of `F192x4.mulSum ⟨a⟩ ⟨b⟩` stored in the slots, the general
registers, the flags and the vector registers other than `ymm0` to `ymm5` and `ymm7` to `ymm13`
unchanged. The stored `Sum4` reduces to `∑ i, a_i · b_i` in `E` (`Sum4.reduce_mulSum`). -/
theorem mulSum_spec [Kraken.Labels] (n : Fin 39 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : Fin 3 → BitVec 256)
    (R : Mem 64 → Prop)
    (hal : s.regs.rsp.toBitVec.toNat % 32 = 0)
    (ha0 : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 320) 32 = some ((a 0).toNat : Int))
    (ha1 : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 64) 32 = some ((a 1).toNat : Int))
    (ha2 : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 128) 32 = some ((a 2).toNat : Int))
    (hb0 : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 32) 32 = some ((b 0).toNat : Int))
    (hb1 : Mem.loadInt s.dmem s.regs.rsp.toBitVec 32 = some ((b 1).toNat : Int))
    (hb2 : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 96) 32 = some ((b 2).toNat : Int))
    (hmem : s.dmem =⋆ Kraken.Stack.Owned 32 (s.regs.rsp.toBitVec + 800) ⋆
      (Kraken.Stack.Owned 32 (s.regs.rsp.toBitVec + 352) ⋆
        (Kraken.Stack.Owned 32 (s.regs.rsp.toBitVec + 384) ⋆ R)))
    (hpost : ∀ (z : RegZmms) (v : Fin 3 → BitVec 256), v = (F192x4.mulSum ⟨a⟩ ⟨b⟩).regs →
      (∀ r : RegMm, r ≠ .mm0 → r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → r ≠ .mm5 →
        r ≠ .mm7 → r ≠ .mm8 → r ≠ .mm9 → r ≠ .mm10 → r ≠ .mm11 → r ≠ .mm12 → r ≠ .mm13 →
        z.get512 r = s.zmms.get512 r) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with
          zmms := z
          dmem := Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem (s.regs.rsp.toBitVec + 800) 32
            (v 0).toInt) (s.regs.rsp.toBitVec + 352) 32 (v 1).toInt) (s.regs.rsp.toBitVec + 384) 32
            (v 2).toInt }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk mulSumProg (List.ofFn n)) s pc ret).All post := by
  have hal0 : isAligned 32 s.regs.rsp.toBitVec = true := by
    simpa using isAligned_add _ 0 hal rfl
  have hal32 : isAligned 32 (s.regs.rsp.toBitVec + 32) = true := isAligned_add _ 32 hal rfl
  have hal64 : isAligned 32 (s.regs.rsp.toBitVec + 64) = true := isAligned_add _ 64 hal rfl
  have hal96 : isAligned 32 (s.regs.rsp.toBitVec + 96) = true := isAligned_add _ 96 hal rfl
  have hal128 : isAligned 32 (s.regs.rsp.toBitVec + 128) = true := isAligned_add _ 128 hal rfl
  have hal320 : isAligned 32 (s.regs.rsp.toBitVec + 320) = true := isAligned_add _ 320 hal rfl
  have hal352 : isAligned 32 (s.regs.rsp.toBitVec + 352) = true := isAligned_add _ 352 hal rfl
  have hal384 : isAligned 32 (s.regs.rsp.toBitVec + 384) = true := isAligned_add _ 384 hal rfl
  have hal800 : isAligned 32 (s.regs.rsp.toBitVec + 800) = true := isAligned_add _ 800 hal rfl
  -- The result slots stay owned through the stores, each brought to the front in turn.
  have hm1 : ∀ v, Mem.storeInt s.dmem (s.regs.rsp.toBitVec + 800) 32 v =⋆
      Kraken.Stack.Owned 32 (s.regs.rsp.toBitVec + 352) ⋆
        (Kraken.Stack.Owned 32 (s.regs.rsp.toBitVec + 800) ⋆
          (Kraken.Stack.Owned 32 (s.regs.rsp.toBitVec + 384) ⋆ R)) := fun v ↦ by
    rw [Std.ExtHashMap.sep_comm_l]
    exact owned_storeInt hmem v
  have hm2 : ∀ v v', Mem.storeInt (Mem.storeInt s.dmem (s.regs.rsp.toBitVec + 800) 32 v)
      (s.regs.rsp.toBitVec + 352) 32 v' =⋆
      Kraken.Stack.Owned 32 (s.regs.rsp.toBitVec + 384) ⋆
        (Kraken.Stack.Owned 32 (s.regs.rsp.toBitVec + 352) ⋆
          (Kraken.Stack.Owned 32 (s.regs.rsp.toBitVec + 800) ⋆ R)) := fun v v' ↦ by
    rw [Std.ExtHashMap.sep_comm_l, Std.ExtHashMap.sep_comm_l (Kraken.Stack.Owned 32 (s.regs.rsp.toBitVec + 384))]
    exact owned_storeInt (hm1 v) v'
  simp only [mulSumProg, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons, List.zipWith_nil_left]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  iterate 34
    rw [Directives.interp]
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, AvxOperation.interp,
      AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg, MachineData.loadAvx,
      Kraken.Effects.All_require_read_access, RegZmms.get, RegZmms.set, RegZmms.get512,
      RegZmms.set512, AvxReg.base, ConstExpr.interp!, AvxWidth.bits, AvxWidth.bytes, Width.bits,
      AddrExpr.interp, Reg64s.get64, BitVec.toAddressSize, BitVec.signed, take_64_self, addr_disp,
      Int64.toBitVec_ofNat, add_zero_64, hal320, hal64, hal128, hal32, hal96, hal0, Bool.not_true,
      Bool.and_false, Bool.false_eq_true, ite_false, ha0, ha1, ha2, hb0, hb1, hb2,
      ofInt_toNat, take_zeroExtend_256, imm_0_take, imm_17_take]
  refine All_storeAvx' ?_ ?_ ?_
  · exact hal800
  · exact isSome_loadInt_of_owned hmem
  iterate 2
    rw [Directives.interp]
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, AvxOperation.interp,
      AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg, RegZmms.get, RegZmms.set,
      RegZmms.get512, RegZmms.set512, AvxReg.base, ConstExpr.interp!, AvxWidth.bits,
      AddrExpr.interp, Reg64s.get64, BitVec.toAddressSize, BitVec.signed, take_64_self, addr_disp,
      Int64.toBitVec_ofNat, take_zeroExtend_256]
  refine All_storeAvx' ?_ ?_ ?_
  · exact hal352
  · exact isSome_loadInt_of_owned (hm1 _)
  iterate 3
    rw [Directives.interp]
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, AvxOperation.interp,
      AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg, RegZmms.get, RegZmms.set,
      RegZmms.get512, RegZmms.set512, AvxReg.base, ConstExpr.interp!, AvxWidth.bits,
      AddrExpr.interp, Reg64s.get64, BitVec.toAddressSize, BitVec.signed, take_64_self, addr_disp,
      Int64.toBitVec_ofNat, take_zeroExtend_256]
  refine All_storeAvx' ?_ ?_ ?_
  · exact hal384
  · exact isSome_loadInt_of_owned (hm2 _ _)
  rw [Directives.interp]
  refine hpost _ ![_, _, _] ?_ ?_
  · funext k
    fin_cases k <;>
      simp only [F192x4.mulSum, karatsuba, fold, clmul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;>
      ac_rfl
  · intro r h0 h1 h2 h3 h4 h5 h7 h8 h9 h10 h11 h12 h13
    cases r <;> first | exact absurd rfl ‹_› | (simp only [RegZmms.get512]; exact rfl)

end

end ProverAsm.FieldLanes64.SeqX4
