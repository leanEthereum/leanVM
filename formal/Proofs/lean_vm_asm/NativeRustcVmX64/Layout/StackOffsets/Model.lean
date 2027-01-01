module

public import NativeRustcVmX64.Spec.Layout
public import NativeRustcVm.Layout.StackOffsets
public import NativeRustcVm.Arrays.ReadLemmas
public import NativeRustcVm.Transcript.Frame

/-!
# `stack_offsets` on x86-64: the sizes, the order array, the offsets

- The model: `NativeRustcVm.Layout.StackOffsets`' order `ord` and layouts `P`, for the `n`
  log-sizes the code reads (`sizes`).
- Memory: the order array's address (`ob`) and `offsets`' (`out`, of `cap` words), the arguments
  of the model's `Ords` and `OutAt`.
-/

namespace NativeRustcVmX64.Layout.StackOffsets

open NativeRustcX64
open NativeRustcVm (wordOf)

@[expose] public section

/-! ## The sizes -/

/-- The number of blocks. -/
abbrev n (m : MachineData) : Nat := (reg m .rsi).toNat
/-- The sizes. -/
abbrev sizes (m : MachineData) : Array Nat := natsOf m (reg m .rdi) (reg m .rsi).toNat

theorem toNat_toUInt64 {x : Nat} (h : x < 2 ^ 64) : x.toUInt64.toNat = x := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem size_sizes (m : MachineData) : (sizes m).size = n m := by
  simp [sizes, natsOf, NativeRustcVm.wordsOf]

/-! ## Memory -/

/-- The order array: byte `8` of the frame. -/
def ob (m : MachineData) : BitVec 64 := stackBelow m 832 + BitVec.ofNat 64 16
/-- `offsets`. -/
abbrev out (m : MachineData) : BitVec 64 := reg m .rdx
/-- `offsets`' length. -/
abbrev cap (m : MachineData) : Nat := (reg m .rcx).toNat

/-- Entry `t` of `natsOf`. -/
theorem natsOf_getD (m : MachineData) (a : BitVec 64) {n t : Nat} (ht : t < n) :
    (natsOf m a n).getD t 0 = (wordOf m.dmem (a + BitVec.ofNat 64 (8 * t))).toNat := by
  simp [natsOf, NativeRustcVm.wordsOf, Array.getD, ht]

end

end NativeRustcVmX64.Layout.StackOffsets
