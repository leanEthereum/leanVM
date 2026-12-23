module

public import ProverAsm.Layout.TableFill.Keccak.Loops

/-!
# `KeccakTable::fill`: the windows' checks' turns 34 to 67

`kOk` for turns `34` to `67` (`Keccak.Loops`), by the kernel. Split so that each check stays small.
-/

namespace ProverAsm.Layout.TableFill.Keccak

@[expose] public section

theorem kOk_1 : ∀ i < 34, kOk (34 + i) = true := by decide +kernel

end

end ProverAsm.Layout.TableFill.Keccak
