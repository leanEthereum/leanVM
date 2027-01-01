module

public import NativeRustcVm.Layout.RepLemmas
public import NativeRustcVm.Top.Walk
public import NativeRustcVm.Top.Work
public import NativeRustcVm.Transcript.Frame

/-!
# The bytecode's claim, `verify_execution`'s last check

`BytecodeClaimAt`: the two fields of `BusW` that the check reads, which the bus writes (`of_bus`) and the later phases
keep (`of_same`). `walkBytecode_run`: the check compares the program's evaluation with the claimed value.
-/

namespace NativeRustcVm.Top

open NativeVm.Model NativeVm.Transcript NativeRustcVm.Layout
open NativeRustcVm.Transcript (off off_off)

public section

/-- The bus's bytecode point and value in the working area at `w`. -/
@[expose] def BytecodeClaimAt (d : Mem 64) (w : BitVec 64) (bus : BusResultW) : Prop :=
  BufEWAt d (off w workBytecodePointOff) lit% Bus.bytecodePointCap bus.bytecodePoint.toList ∧
    EWAt d (off w workBytecodeValueOff) bus.bytecodeValue

variable {d d' : Mem 64} {w : BitVec 64} {bus : BusResultW}

theorem BytecodeClaimAt.of_bus (h : Bus.BusWAt d (off w workBusOff) bus) : BytecodeClaimAt d w bus := by
  have hp := h.bytecode_point
  have hv := h.bytecode_value
  rw [Bus.busBytecodePointOff_eq, off_off] at hp
  rw [Bus.busBytecodeValueOff_eq, off_off] at hv
  exact ⟨hp, hv⟩

theorem BytecodeClaimAt.of_same (h : BytecodeClaimAt d w bus) (hs : Same d d' (off w workBytecodePointOff) 1640) :
    BytecodeClaimAt d' w bus := by
  have hv := hs.sub (o := 1616) (k := 24) (by decide)
  rw [show off w lit% workBytecodePointOff + 1616#64 = off w lit% workBytecodeValueOff from
    off_off w lit% workBytecodePointOff 1616] at hv
  exact ⟨BufEWAt.of_same h.1 hs (by decide), EWAt.of_same h.2 hv le_rfl⟩

theorem walkBytecode_run (p : Program) (bus : BusResultW) (s : TState) :
    (walkBytecode p bus).run s = (p.evaluate bus.bytecodePoint).bind
      fun c ↦ if c == bus.bytecodeValue then some ((), s) else none := by
  unfold walkBytecode
  cases p.evaluate bus.bytecodePoint with
  | none => rfl
  | some c =>
    cases hc : c == bus.bytecodeValue <;>
      simp only [liftOpt, pure_bind, require, hc, Bool.false_eq_true, ↓reduceIte, Option.bind_some] <;> rfl

end

end NativeRustcVm.Top
