module

public import NativeRustcVm.Mem.Basic
public import NativeVm.Model.Field

/-! # The memory representation of two-word extension-field elements -/

namespace NativeRustcVm

open NativeVm.Model

@[expose] public section

/-- An `E` element's sixteen bytes: limb `0`'s word, then limb `1`'s. -/
def ewBytes (x : EW) : List UInt8 := wordBytes x.c0 ++ wordBytes x.c1

/-- The `E` element at `a` is `x`. -/
def EWAt (d : Mem 64) (a : BitVec 64) (x : EW) : Prop := BytesAt d a (ewBytes x)

/-- The `E` elements from `a` are `xs`, sixteen bytes each. -/
def EWsAt (d : Mem 64) (a : BitVec 64) (xs : List EW) : Prop :=
  BytesAt d a (xs.flatMap ewBytes)

end

end NativeRustcVm
