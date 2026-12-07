module

namespace NativeRustcX64

/-- The label of the Keccak round constants in rustc's assembly. `Common.rc_data` checks that the table at it holds them. -/
@[expose] public def roundConstantsLabel : String := ".Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5"

end NativeRustcX64
