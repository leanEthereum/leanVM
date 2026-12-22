module

public import Bridge.NativeRustcVmArm.Code.Vm.FieldKsquare.Names
public import NativeRustcVmArm.Field.Ksquare.Exec
public import NativeRustcVmArm.Field.Leaf
public import NativeRustcVmArm.Field.LinNorm
public import NativeRustcVmArm.Field.RustSym
public import NativeRustcVm.Field.Square
public meta import NativeRustcVmArm.Field.LinNorm

/-!
# `ksquare` on AArch64

`ksquare_spec`: rustc's `ksquare(a)`, placed anywhere in the program, returns the model's
`ksquare a` in X0, a leaf that writes no memory and keeps the callee-saved registers. rustc starts
`spread` with a bit-field insert (`bfi x0, x0, #16, #48`), merges its last mask into the
reduction, and computes the reduction's spill with an `orr` of shifts; its result is checked bit
for bit against the transcription's `reduce (spread a) (spread (a >> 32))` (`check_x0`,
`Lin.checkN`: its `orr`s overlap until masked), which is the model's
(`NativeRustcVm.Field.ksquare_eq`).
-/

namespace NativeRustcVmArm.Field.Ksquare

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Field NativeRustcVmArm.Vm.FieldKsquare

public section

/-- The transcription's square of X0, as a symbolic value. -/
@[expose] def rustS : Sym := reduceS (spreadS (.reg .X0)) (spreadS (shrS (.reg .X0) 32))

/-- The block's X0 is the transcription's square, by `Lin.checkN`. -/
theorem check_x0 : (match exec b0 (frameS 0) with
    | some (S, _) => (S.reg .X0).map fun v ↦ Lin.checkN 64 v rustS
    | none => none) = some true := by
  native_decide

/-- The block's result in X0. -/
theorem ksquare_val [Labels] {env : Env} {m : MachineData} {S' : SState} {x : Exit}
    (hrun : exec b0 (frameS 0) = some (S', x)) (hm : Match env S' m) :
    (m.regs.getXReg .X0).toBitVec = NativeRustcVm.Field.ksquare (env.regs .X0) := by
  have hc := check_x0
  rw [hrun] at hc
  obtain ⟨v, hv, hcv⟩ := Option.map_eq_some_iff.mp hc
  rw [hm.regs .X0 v hv, Lin.eval_eq_of_checkN env hcv]
  simp only [rustS, eval_reduceS, eval_spreadS, shrS, Sym.eval, lsr_apply]
  rfl

/-- **`ksquare` returns the model's square.** -/
theorem ksquare_spec [Host] {k : Nat} (hp : Placed code k) :
    Spec (Labels.label NativeRustcVmArm.Vm.FieldKsquare.entryLabel) KsquarePre KsquarePost := by
  have hk : b0.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.FieldKsquare.b0Offset) :=
    b0_in_code.trans hp.1 (by rw [b0]; exact List.cons_ne_nil _ _)
  have hl : Labels.label NativeRustcVmArm.Vm.FieldKsquare.entryLabel =
      Host.addrOf (k + NativeRustcVmArm.Vm.FieldKsquare.b0Offset) :=
    hp.label (j := NativeRustcVmArm.Vm.FieldKsquare.entryOffset)
      NativeRustcVmArm.Vm.FieldKsquare.entry_at
  refine leaf_spec (Q := fun m m' ↦ m'.regs.X0 = NativeVm.Model.ksquare m.regs.X0) hk hl
    (by native_decide) run_b0 ?_ ?_ ?_ ?_
  · native_decide
  · native_decide
  · native_decide
  · intro m m' _ hm'
    have h := ksquare_val run_b0 hm'
    rw [Env.ofMachine_regs, NativeRustcVm.Field.ksquare_eq, UInt64.ofBitVec_toBitVec] at h
    exact UInt64.toBitVec_inj.mp h

end

end NativeRustcVmArm.Field.Ksquare
