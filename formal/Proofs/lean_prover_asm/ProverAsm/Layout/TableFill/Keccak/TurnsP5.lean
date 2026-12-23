module

public import ProverAsm.Layout.TableFill.Keccak.Loops

/-!
# `KeccakTable::fill`: the padding block's turns 85 to 101

`pOk` for turns `85` to `101` (`Keccak.Loops`), by the kernel. Split so that each check stays small.
-/

namespace ProverAsm.Layout.TableFill.Keccak

@[expose] public section

theorem pOk_5 : ∀ i < 17, pOk (85 + i) = true := by decide +kernel

end

end ProverAsm.Layout.TableFill.Keccak
