module

public import ProverAsm.Layout.TableFill.Keccak.Loops

/-!
# `KeccakTable::fill`: the padding block's turns 119 to 135

`pOk` for turns `119` to `135` (`Keccak.Loops`), by the kernel. Split so that each check stays small.
-/

namespace ProverAsm.Layout.TableFill.Keccak

@[expose] public section

theorem pOk_7 : ∀ i < 17, pOk (119 + i) = true := by decide +kernel

end

end ProverAsm.Layout.TableFill.Keccak
