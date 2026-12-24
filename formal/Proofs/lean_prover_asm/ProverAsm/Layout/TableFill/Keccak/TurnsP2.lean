module

public import ProverAsm.Layout.TableFill.Keccak.Loops

/-!
# `KeccakTable::fill`: the padding block's turns 34 to 50

`pOk` for turns `34` to `50` (`Keccak.Loops`), by the kernel. Split so that each check stays small.
-/

namespace ProverAsm.Layout.TableFill.Keccak

@[expose] public section

theorem pOk_2 : ∀ i < 17, pOk (34 + i) = true := by decide +kernel

end

end ProverAsm.Layout.TableFill.Keccak
