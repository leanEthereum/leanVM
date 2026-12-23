module

public import ProverAsm.Layout.TableFill.Keccak.Loops

/-!
# `KeccakTable::fill`: the windows' checks' turns 0 to 33

`kOk` for turns `0` to `33` (`Keccak.Loops`), by the kernel. Split so that each check stays small.
-/

namespace ProverAsm.Layout.TableFill.Keccak

@[expose] public section

theorem kOk_0 : ∀ i < 34, kOk (0 + i) = true := by decide +kernel

end

end ProverAsm.Layout.TableFill.Keccak
