module

namespace NativeRustcArm

/-- The label of the Keccak round constants in rustc's assembly. `Common.rc_data` checks that the table at it holds them. -/
@[expose] public def roundConstantsLabel : String := ".Lanon.a3eab490d7bb79746d86208fa5d3786c.6"

end NativeRustcArm
