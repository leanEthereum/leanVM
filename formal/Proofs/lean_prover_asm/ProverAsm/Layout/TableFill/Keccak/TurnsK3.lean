module

public import ProverAsm.Layout.TableFill.Keccak.Loops

/-!
# `KeccakTable::fill`: the windows' checks' turns 102 to 135

`kOk` for turns `102` to `135` (`Keccak.Loops`), by the kernel. Split so that each check stays small.
-/

namespace ProverAsm.Layout.TableFill.Keccak

@[expose] public section

theorem kOk_3 : ∀ i < 34, kOk (102 + i) = true := by decide +kernel

end

end ProverAsm.Layout.TableFill.Keccak
