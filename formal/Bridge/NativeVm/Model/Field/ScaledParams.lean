module

/-! # The table dimensions for multiplication by a fixed scalar -/

@[expose] public section

namespace NativeVm.Model

/-- `WINDOW`: the bits of the other operand one lookup consumes. -/
def scaledWindow : Nat := 6

/-- `WINDOWS`: the windows of a limb. -/
def scaledWindows : Nat := 11

end NativeVm.Model
