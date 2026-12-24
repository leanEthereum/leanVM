module

public import ProverAsm.Layout.TableFill.Keccak.Loops

/-!
# `KeccakTable::fill`: the padding block's turns 102 to 118

`pOk` for turns `102` to `118` (`Keccak.Loops`), by the kernel. Split so that each check stays small.
-/

namespace ProverAsm.Layout.TableFill.Keccak

@[expose] public section

theorem pOk_6 : ∀ i < 17, pOk (102 + i) = true := by decide +kernel

end

end ProverAsm.Layout.TableFill.Keccak
