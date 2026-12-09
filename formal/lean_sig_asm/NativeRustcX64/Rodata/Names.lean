module

namespace NativeRustcX64

/-- The label of the Keccak round constants in rustc's assembly. `Common.rc_data` checks that the table at it holds them. -/
@[expose] public def roundConstantsLabel : String := ".Lanon.3b04250b660391f6affdcf56a074616f.5"

end NativeRustcX64
