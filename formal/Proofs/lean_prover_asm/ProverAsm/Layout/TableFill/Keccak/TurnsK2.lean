module

public import ProverAsm.Layout.TableFill.Keccak.Loops

/-!
# `KeccakTable::fill`: the windows' checks' turns 68 to 101

`kOk` for turns `68` to `101` (`Keccak.Loops`), by the kernel. Split so that each check stays small.
-/

namespace ProverAsm.Layout.TableFill.Keccak

@[expose] public section

theorem kOk_2 : ∀ i < 34, kOk (68 + i) = true := by decide +kernel

end

end ProverAsm.Layout.TableFill.Keccak
