module

public import ProverAsm.Layout.TableFill.Keccak.Loops

/-!
# `KeccakTable::fill`: the padding block's turns 51 to 67

`pOk` for turns `51` to `67` (`Keccak.Loops`), by the kernel. Split so that each check stays small.
-/

namespace ProverAsm.Layout.TableFill.Keccak

@[expose] public section

theorem pOk_3 : ∀ i < 17, pOk (51 + i) = true := by decide +kernel

end

end ProverAsm.Layout.TableFill.Keccak
