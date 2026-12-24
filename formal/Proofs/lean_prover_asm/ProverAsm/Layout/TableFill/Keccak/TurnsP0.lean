module

public import ProverAsm.Layout.TableFill.Keccak.Loops

/-!
# `KeccakTable::fill`: the padding block's turns 0 to 16

`pOk` for turns `0` to `16` (`Keccak.Loops`), by the kernel. Split so that each check stays small.
-/

namespace ProverAsm.Layout.TableFill.Keccak

@[expose] public section

theorem pOk_0 : ∀ i < 17, pOk (0 + i) = true := by decide +kernel

end

end ProverAsm.Layout.TableFill.Keccak
