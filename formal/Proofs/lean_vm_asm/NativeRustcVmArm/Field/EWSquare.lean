module

public import Bridge.NativeRustcVmArm.Code.Vm.EWSquare.Names
public import Bridge.NativeRustcVmArm.Code.Vm.FieldKsquare.Names
public import NativeRustcVmArm.Field.EWSquare.Exec
public import NativeRustcVmArm.Field.EWMem
public import NativeRustcVmArm.Field.Norm
public meta import NativeRustcVmArm.Field.Call
public meta import NativeRustcVmArm.Spec.Field

/-!
# `EW::square` on AArch64

The first three blocks load and square the three limbs, keeping the return pointer and earlier
squares in callee-saved registers. The epilogue folds `y⁴ = y² + y` and writes the result.
-/

namespace NativeRustcVmArm.Field.EWSquare

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Field NativeRustcVmArm.Vm.EWSquare
open NativeVm.Model (EW ksquare)
open NativeRustcVm (EWAt ewOf)

@[expose] public section

/-- The saved registers' slots. -/
def slots : List (XReg × Nat) := [(.X30, 0), (.X21, 8), (.X20, 16), (.X19, 24)]

/-- The callee-saved registers it uses. -/
def used : List XReg := [.X19, .X20, .X21]

end

public section

/-- An arithmetic shift right by `63`: the sign bit everywhere. -/
theorem asr63_apply (a : BitVec 64) :
    UnOp.apply (.shift .ASR 63) .W64 a = if a.msb then BitVec.allOnes 64 else 0 := by
  simp only [UnOp.apply, low_W64, ext_W64, shiftW]
  by_cases h : a.msb
  · rw [BitVec.sshiftRight_eq_of_msb_true h, h]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_not, BitVec.toNat_ushiftRight, BitVec.toNat_not, Nat.shiftRight_eq_div_pow]
    have := a.isLt
    have : 2 ^ 63 ≤ a.toNat := by rw [BitVec.msb_eq_decide] at h; simpa using h
    show (2 ^ 64 - 1 - (2 ^ 64 - 1 - a.toNat) / 2 ^ 63) = 2 ^ 64 - 1
    omega
  · rw [Bool.not_eq_true] at h
    rw [BitVec.sshiftRight_eq_of_msb_false h, h]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have : a.toNat < 2 ^ 63 := by
      rw [BitVec.msb_eq_decide] at h; simpa using h
    show a.toNat / 2 ^ 63 = 0
    omega

/-- `a >> 63`: the sign bit. -/
theorem shr63 (a : BitVec 64) : a >>> 63 = if a.msb then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide,
    show 64 - 1 = 63 from rfl]
  have := a.isLt
  by_cases h : 2 ^ 63 ≤ a.toNat
  · rw [decide_eq_true h]
    show a.toNat / 2 ^ 63 = 1
    omega
  · rw [decide_eq_false h]
    show a.toNat / 2 ^ 63 = 0
    omega

/-- **`times_x` as rustc computes it**: `0x1B` masked by the sign, `xor` the doubling. -/
theorem timesX_apply (a : BitVec 64) :
    BinOp.apply .eor .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 27)
        (UnOp.apply (.shift .ASR 63) .W64 a)) (UnOp.apply (.shift .LSL 1) .W64 a) =
      NativeRustcVm.Field.timesX a := by
  rw [eor_apply, and_apply, lsl_apply, asr63_apply, NativeRustcVm.Field.timesX, shr63,
    BitVec.xor_comm]
  by_cases h : a.msb
  · simp only [h, ite_true]
    rfl
  · simp only [h, ite_false, Bool.false_eq_true]
    rfl

variable [Host] {k : Nat}

private theorem hb (hp : Placed code k) {b : List Directive} {i : Nat}
    (h : b.IsInfixAt code i) (hne : b ≠ []) : b.IsInfixAt Host.prog (k + i) :=
  h.trans hp.1 hne

omit [Host] in
private theorem word_keep {m0 m m1 : MachineData} {a : BitVec 64}
    (g : Geo m0 32 ewSquareStack) (hF : Fr m0 m1 32 ewSquareStack used m)
    {x : EW} (h : EWAt m0.dmem a x) (hr : Readable m0 a 24) (ho : OffStack m0 a 24 ewSquareStack) :
    EWAt m.dmem a x :=
  ewAt_keep h hF.same (fun _ hp => data_offStack g.ok hr.2 ho hp)

/-- **`EW::square` returns the model's square.** -/
theorem ewSquare_spec (hp : Placed code k)
    (hksq : Spec (Labels.label NativeRustcVmArm.Vm.FieldKsquare.entryLabel) KsquarePre KsquarePost) :
    Spec (Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost := by
  intro m0 hpre
  obtain ⟨hok, hrOut, hoOut, hrIn, hoIn⟩ := hpre
  have g : Geo m0 32 ewSquareStack := ⟨hok, rfl, by decide⟩
  let a := ewOf m0.dmem m0.regs.X1.toBitVec
  have ha : EWAt m0.dmem m0.regs.X1.toBitVec a := ewAt_readable hrIn
  have hin := frameApart g hoIn
  rw [show Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel =
    Host.addrOf (k + NativeRustcVmArm.Vm.EWSquare.b0Offset) from
    hp.label (j := NativeRustcVmArm.Vm.EWSquare.entryOffset) entry_at]
  refine prologue_data (used := used) (slots := slots) (r := .X1) g hrIn hin rfl
    (hb hp b0_in_code (by native_decide)) run_b0 rfl (by native_decide) (by native_decide)
    (by native_decide) fun st1 hm1 hpc1 hF1 hsl => ?_
  have harg0 : st1.data.regs.X0 = a.c0 := by
    apply UInt64.toBitVec_inj.mp
    exact (hm1.regs .X0 (.load 1 0 8) rfl).trans (load_word (by simpa using ha.limb0))
  have hptr1 : st1.data.regs.X19 = m0.regs.X1 := by
    change (st1.data.regs.getXReg .X19) = _
    exact UInt64.toBitVec_inj.mp (by simpa [Sym.eval, dataEnv] using hm1.regs .X19 _ rfl)
  have hout1 : st1.data.regs.X20 = m0.regs.X0 := UInt64.toBitVec_inj.mp (hm1.regs .X20 _ rfl)
  refine call g hF1 hpc1 (S := ksquareStack) (by native_decide) hksq id (fun _ _ h => h.2)
    fun st2 hpc2 hq2 hF2 => ?_
  have hres0 : st2.data.regs.X0 = ksquare a.c0 := by rw [hq2.1, harg0]
  have hptr2 := (hq2.2.2.1 .X19 rfl).trans hptr1
  have hout2 := (hq2.2.2.1 .X20 rfl).trans hout1
  obtain ⟨m2, pc2⟩ := st2
  simp only [Nat.add_assoc, NativeRustcVmArm.Vm.EWSquare.b0_next] at hpc2
  subst pc2
  refine block_data (r := .X19) g hF2 (Readable.keep hrIn hF2.kept) hin (congrArg UInt64.toBitVec hptr2)
    (hb hp b1_in_code (by native_decide)) run_b1 rfl (by native_decide) rfl fun st3 hm3 hpc3 hF3 => ?_
  have harg1 : st3.data.regs.X0 = a.c1 := by
    apply UInt64.toBitVec_inj.mp
    exact (hm3.regs .X0 (.load 1 8 8) rfl).trans (load_word (word_keep g hF2 ha hrIn hoIn).limb1)
  have hptr3 : st3.data.regs.X19 = m0.regs.X1 := by
    change (st3.data.regs.getXReg .X19) = _
    exact UInt64.toBitVec_inj.mp (by simpa [Sym.eval, dataEnv] using hm3.regs .X19 _ rfl)
  have hout3 : st3.data.regs.X20 = m0.regs.X0 :=
    (UInt64.toBitVec_inj.mp (hm3.regs .X20 (.reg .X20) rfl)).trans hout2
  have hsq0 : st3.data.regs.X21 = ksquare a.c0 :=
    (UInt64.toBitVec_inj.mp (hm3.regs .X21 (.reg .X0) rfl)).trans hres0
  refine call g hF3 hpc3 (S := ksquareStack) (by native_decide) hksq id (fun _ _ h => h.2)
    fun st4 hpc4 hq4 hF4 => ?_
  have hres1 : st4.data.regs.X0 = ksquare a.c1 := by rw [hq4.1, harg1]
  have hptr4 := (hq4.2.2.1 .X19 rfl).trans hptr3
  have hout4 := (hq4.2.2.1 .X20 rfl).trans hout3
  have hsq04 := (hq4.2.2.1 .X21 rfl).trans hsq0
  obtain ⟨m4, pc4⟩ := st4
  simp only [Nat.add_assoc, NativeRustcVmArm.Vm.EWSquare.b1_next] at hpc4
  subst pc4
  refine block_data (r := .X19) g hF4 (Readable.keep hrIn hF4.kept) hin (congrArg UInt64.toBitVec hptr4)
    (hb hp b2_in_code (by native_decide)) run_b2 rfl (by native_decide) rfl fun st5 hm5 hpc5 hF5 => ?_
  have harg2 : st5.data.regs.X0 = a.c2 := by
    apply UInt64.toBitVec_inj.mp
    exact (hm5.regs .X0 (.load 1 16 8) rfl).trans (load_word (word_keep g hF4 ha hrIn hoIn).limb2)
  have hout5 : st5.data.regs.X20 = m0.regs.X0 :=
    (UInt64.toBitVec_inj.mp (hm5.regs .X20 (.reg .X20) rfl)).trans hout4
  have hsq05 : st5.data.regs.X21 = ksquare a.c0 :=
    (UInt64.toBitVec_inj.mp (hm5.regs .X21 (.reg .X21) rfl)).trans hsq04
  have hsq15 : st5.data.regs.X19 = ksquare a.c1 :=
    (UInt64.toBitVec_inj.mp (hm5.regs .X19 (.reg .X0) rfl)).trans hres1
  refine call g hF5 hpc5 (S := ksquareStack) (by native_decide) hksq id (fun _ _ h => h.2)
    fun st6 hpc6 hq6 hF6 => ?_
  have hsq2 : st6.data.regs.X0 = ksquare a.c2 := by rw [hq6.1, harg2]
  have hsq06 := (hq6.2.2.1 .X21 rfl).trans hsq05
  have hsq16 := (hq6.2.2.1 .X19 rfl).trans hsq15
  have hout6 := (hq6.2.2.1 .X20 rfl).trans hout5
  obtain ⟨m6, pc6⟩ := st6
  simp only [Nat.add_assoc, NativeRustcVmArm.Vm.EWSquare.b2_next] at hpc6
  subst pc6
  refine Eventually.mono (epilogue_data (r := .X20) g hF6 hsl (Readable.keep hrOut hF6.kept)
    (frameApart g hoOut) (congrArg UInt64.toBitVec hout6) (hb hp b3_in_code (by native_decide))
    run_b3 rfl (by native_decide) (by native_decide)) fun st ⟨hret, hso, hsv, hm⟩ =>
    ⟨hret, ?_, hso, hsv⟩
  intro x hx
  rw [← NativeRustcVm.ewOf_of_ewAt hx]
  change EWAt st.data.dmem m0.regs.X0.toBitVec a.square
  apply NativeRustcVm.ewAt_iff.mpr
  have w0 := wordAt_write hm (r := 1) (o := 0) (v := .reg .X21) rfl (by native_decide) (by native_decide)
  have w1 := wordAt_write hm (r := 1) (o := 8) (v := .reg .X0) rfl (by native_decide) (by native_decide)
  have w2 := wordAt_write hm (r := 1) (o := 16)
    (v := .bin .eor .W64 (.reg .X0) (.reg .X19)) rfl (by native_decide) (by native_decide)
  simp only [Sym.eval, Env.ofMachine_regs, UInt64.ofBitVec_toBitVec, eor_apply, BitVec.add_zero] at w0 w1 w2
  change m6.regs.getXReg .X21 = ksquare a.c0 at hsq06
  change m6.regs.getXReg .X0 = ksquare a.c2 at hsq2
  change m6.regs.getXReg .X19 = ksquare a.c1 at hsq16
  rw [hsq06] at w0
  rw [hsq2] at w1
  rw [← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec, hsq2, hsq16, UInt64.xor_comm] at w2
  exact ⟨w0, w1, w2⟩

end

end NativeRustcVmArm.Field.EWSquare
