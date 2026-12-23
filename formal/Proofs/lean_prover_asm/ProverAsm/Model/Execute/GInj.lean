module

public import ProverAsm.Model.Execute.Dlog
import Common.Generator.Generator

/-!
# `g`'s powers below its order are distinct

`GInj`, which the logarithm tables need (`Dlog.log_fst`), is `gpow_injOn`
(`Common.Generator.Generator`): `g` has order `2^64 - 1`, by a Pohlig–Hellman certificate the
kernel checks on words in `ℕ`.
-/

namespace ProverAsm.Model.Execute

@[expose] public section

/-- `g`'s powers below `2^64 - 1` are distinct. -/
theorem gInj : GInj := LeanVM.Parameters.gpow_injOn

end

end ProverAsm.Model.Execute
