module

public import SphincsAsm.BytesArm

/-!
# The layout of a static AArch64 link of `sphincs_verify`

Written by `run/bytes_arm_witness.py`.
-/

@[expose] public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm SphincsAsm.Statement.BytesArm

/-- The layout that `run-bytes-arm` finds in the static AArch64 ELF. -/
def lay : ArmElfLayout where
  codeAddrs := [2164548, 2164396, 2164472, 2174816, 2175964, 2176324, 2175728, 2176728, 2180232]
  rodataAddrs := [2097736, 2098019, 2097977, 2174720, 2174732, 2097928, 2246136, 2246160, 2246184]

/-- The layout passes the structural checks. -/
theorem lay_structuralOk : lay.structuralOk closedSpec = true := by decide +kernel

/-- The label table of the layout. -/
abbrev lk : Label → Option Nat := tableLookup (lay.labelTable closedSpec)

end SphincsAsm.Witness.BytesArm

end
