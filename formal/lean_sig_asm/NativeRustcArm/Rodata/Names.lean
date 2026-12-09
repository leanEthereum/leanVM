module

/-!
# The Keccak round constants' label

Written by `rustc/ingest/wrappers.sh` from committed rustc assembly. `wrappers.sh --check` fails
when this file is stale.
-/

namespace NativeRustcArm

/-- The label of the Keccak round constants in rustc's assembly. `Common.rc_data` checks that the table at it holds them. -/
@[expose] public def roundConstantsLabel : String := ".Lanon.2190dccf4214dd3e3ff43c087598e7f1.5"

end NativeRustcArm
