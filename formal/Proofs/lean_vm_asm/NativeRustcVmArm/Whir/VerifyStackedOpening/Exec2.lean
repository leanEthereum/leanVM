module

public import NativeRustcVmArm.Whir.VerifyStackedOpening.Exec
public meta import Bridge.NativeRustcVmArm.Code.Vm.VerifyStackedOpening
public meta import NativeRustcVmArm.Whir.Common

/-!
# `b35` in two parts

`b35` loads the `WhirW`'s address from the stack argument, then writes the `WhirW`'s head: the
argument's word and the `WhirW` need not be apart, so the load (`b35a`, from `argS`: the frame,
the argument above it) and the rest (`b35b`, from `whir2S`: the frame, the `WhirW`'s head at X6)
run in environments of their own.
-/

namespace NativeRustcVmArm.Whir.VerifyStackedOpening

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyStackedOpening

@[expose] public section

/-- `b35`'s load of the stack argument. -/
def b35a : List Directive := b35.take 3
/-- The rest of `b35`. -/
def b35b : List Directive := b35.drop 3
/-- `b35a`: the frame, the stack argument above it. -/
def argS : SState := init [(560, true), (8, false)] (.ptr 0 0) [] [] [] [(.ptr 0 560, 1, 0)]
/-- `b35b`: the frame, the `WhirW`'s head at X6. -/
def whir2S : SState := init [(560, true), (760, false)] (.ptr 0 0) [(.X6, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b35a := exec b35a argS
sym_block run_b35b := exec b35b whir2S

public section

theorem b35_split : b35 = b35a ++ b35b := (List.take_append_drop 3 b35).symm

end

end NativeRustcVmArm.Whir.VerifyStackedOpening
