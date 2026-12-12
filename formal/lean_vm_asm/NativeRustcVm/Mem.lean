module

public import NativeRustcVm.Mem.Basic
public import NativeVm.Model.Field

/-! # The memory representation of two-word extension-field elements -/

namespace NativeRustcVm

open NativeVm.Model

@[expose] public section

/-- The two low bytes of `w`, as in Rust's `u16` fields. -/
def shortBytes (w : Nat) : List UInt8 := (wordBytes w.toUInt64).take 2

/-- An `E` element's sixteen bytes: limb `0`'s word, then limb `1`'s. -/
def ewBytes (x : EW) : List UInt8 := wordBytes x.c0 ++ wordBytes x.c1

/-- The `E` element at `a` is `x`. -/
def EWAt (d : Mem 64) (a : BitVec 64) (x : EW) : Prop := BytesAt d a (ewBytes x)

/-- The `E` elements from `a` are `xs`, sixteen bytes each. -/
def EWsAt (d : Mem 64) (a : BitVec 64) (xs : List EW) : Prop :=
  BytesAt d a (xs.flatMap ewBytes)

end

end NativeRustcVm
