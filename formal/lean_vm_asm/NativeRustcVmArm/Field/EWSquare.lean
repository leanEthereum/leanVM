module

public import NativeRustcVmArm.Code.Vm.EWSquare.Names
public import NativeRustcVmArm.Code.Vm.FieldKsquare.Names
public import NativeRustcVmArm.Field.EWSquare.Exec
public import NativeRustcVmArm.Field.Prologue
public import NativeRustcVmArm.Field.Norm
public import NativeRustcVm.Field.Square

/-!
# `EW::square` on AArch64

`ewSquare_spec`: rustc's `EW::square(x)`, placed anywhere in the program, given `ksquare`'s
contract, returns the model's `EW.square x` in X0, X1. It saves X30, X20, X19, squares limb `0`
(limb `1` kept in X19), then limb `1` (limb `0`'s square kept in X20), and returns their `xor` and
limb `1`'s square times `x` (`times_x`: a doubling and the modulus's low terms where `x^63` spills,
`timesX_apply`).
-/

namespace NativeRustcVmArm.Field.EWSquare

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Field NativeRustcVmArm.Vm.EWSquare
open NativeVm.Model (ksquare)

@[expose] public section

/-- The saved registers' slots. -/
def slots : List (XReg × Nat) := [(.X30, 0), (.X20, 16), (.X19, 24)]

/-- The callee-saved registers it uses. -/
def used : List XReg := [.X19, .X20]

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

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EWSquare.b0Offset) :=
  b0_in_code.trans hp.1 (by rw [b0]; exact List.cons_ne_nil _ _)
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EWSquare.b1Offset) :=
  b1_in_code.trans hp.1 (by rw [b1]; exact List.cons_ne_nil _ _)
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EWSquare.b2Offset) :=
  b2_in_code.trans hp.1 (by rw [b2]; exact List.cons_ne_nil _ _)

omit [Host] in
theorem keep [Labels] {d : MachineData} {S : SState} {st : MachineData}
    (hm : Match (Env.ofMachine d []) S st) {r r' : XReg} (h : S.reg r = some (.reg r')) :
    st.regs.getXReg r = d.regs.getXReg r' :=
  UInt64.toBitVec_inj.mp (hm.regs r _ h)

/-- **`EW::square` returns the model's square.** -/
theorem ewSquare_spec (hp : Placed code k)
    (hksq : Spec (Labels.label NativeRustcVmArm.Vm.FieldKsquare.entryLabel) KsquarePre KsquarePost) :
    Spec (Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost := by
  intro m0 hpre
  have g : Geo m0 32 ewSquareStack := ⟨hpre, rfl, by decide⟩
  rw [show Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel =
    Host.addrOf (k + NativeRustcVmArm.Vm.EWSquare.b0Offset) from
    hp.label (j := NativeRustcVmArm.Vm.EWSquare.entryOffset) NativeRustcVmArm.Vm.EWSquare.entry_at]
  refine prologue (used := used) (slots := slots) g (hb0 hp) run_b0 rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) fun st1 hm1 hpc1 hF1 hsl ↦ ?_
  have h10 : st1.data.regs.X0 = m0.regs.X0 := UInt64.toBitVec_inj.mp (hm1.regs .X0 (.reg .X0) rfl)
  have h119 : st1.data.regs.X19 = m0.regs.X1 :=
    UInt64.toBitVec_inj.mp (hm1.regs .X19 (.reg .X1) rfl)
  refine call g hF1 hpc1 (S := ksquareStack) (by decide) hksq id (fun _ _ h ↦ h.2)
    fun st2 hpc2 hq2 hF2 ↦ ?_
  have h20 : st2.data.regs.X0 = ksquare m0.regs.X0 := by rw [hq2.1, h10]
  have h219 : st2.data.regs.X19 = m0.regs.X1 := (hq2.2.2.1 .X19 rfl).trans h119
  obtain ⟨d2, pc2⟩ := st2
  simp only [show k + NativeRustcVmArm.Vm.EWSquare.b0Offset + b0.length =
    k + NativeRustcVmArm.Vm.EWSquare.b1Offset from by
      rw [Nat.add_assoc, NativeRustcVmArm.Vm.EWSquare.b0_next]] at hpc2
  subst hpc2
  simp only at hF2 h20 h219
  refine block hF2 (hb1 hp) run_b1 rfl rfl (by decide +kernel) fun st3 hm3 hpc3 hF3 ↦ ?_
  have h30 : st3.data.regs.X0 = m0.regs.X1 := (keep hm3 (r := .X0) (r' := .X19) rfl).trans h219
  have h320 : st3.data.regs.X20 = ksquare m0.regs.X0 :=
    (keep hm3 (r := .X20) (r' := .X0) rfl).trans h20
  refine call g hF3 hpc3 (S := ksquareStack) (by decide) hksq id (fun _ _ h ↦ h.2)
    fun st4 hpc4 hq4 hF4 ↦ ?_
  have h40 : st4.data.regs.X0 = ksquare m0.regs.X1 := by rw [hq4.1, h30]
  have h420 : st4.data.regs.X20 = ksquare m0.regs.X0 := (hq4.2.2.1 .X20 rfl).trans h320
  obtain ⟨d4, pc4⟩ := st4
  simp only [show k + NativeRustcVmArm.Vm.EWSquare.b1Offset + b1.length =
    k + NativeRustcVmArm.Vm.EWSquare.b2Offset from by
      rw [Nat.add_assoc, NativeRustcVmArm.Vm.EWSquare.b1_next]] at hpc4
  subst hpc4
  simp only at hF4 h40 h420
  refine Eventually.mono (epilogue g hF4 hsl (hb2 hp) run_b2 (by decide +kernel) rfl rfl)
    fun st ⟨hret, hso, hsv, hm⟩ ↦ ⟨hret, ?_, ?_, hso, hsv⟩
  · apply UInt64.toBitVec_inj.mp
    show (st.data.regs.getXReg .X0).toBitVec = _
    rw [hm.regs .X0 _ rfl]
    show BinOp.apply .eor .W64 (d4.regs.getXReg .X0).toBitVec (d4.regs.getXReg .X20).toBitVec = _
    rw [eor_apply]
    show d4.regs.X0.toBitVec ^^^ d4.regs.X20.toBitVec = _
    rw [h40, h420]
    show _ = (ksquare m0.regs.X0 ^^^ ksquare m0.regs.X1).toBitVec
    rw [UInt64.toBitVec_xor, BitVec.xor_comm]
  · apply UInt64.toBitVec_inj.mp
    show (st.data.regs.getXReg .X1).toBitVec = _
    rw [hm.regs .X1 _ rfl]
    show BinOp.apply .eor .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 27)
        (UnOp.apply (.shift .ASR 63) .W64 (d4.regs.getXReg .X0).toBitVec))
      (UnOp.apply (.shift .LSL 1) .W64 (d4.regs.getXReg .X0).toBitVec) = _
    rw [timesX_apply]
    show NativeRustcVm.Field.timesX d4.regs.X0.toBitVec = _
    rw [h40, NativeRustcVm.Field.timesX_eq, UInt64.ofBitVec_toBitVec]
    rfl

end

end NativeRustcVmArm.Field.EWSquare
