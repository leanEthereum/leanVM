module

public import ProverAsm.Layout.TableFill.Keccak.Loops

/-!
# `KeccakTable::fill`: the padding block's turns 17 to 33

`pOk` for turns `17` to `33` (`Keccak.Loops`), by the kernel. Split so that each check stays small.
-/

namespace ProverAsm.Layout.TableFill.Keccak

@[expose] public section

theorem pOk_1 : ∀ i < 17, pOk (17 + i) = true := by decide +kernel

end

end ProverAsm.Layout.TableFill.Keccak
