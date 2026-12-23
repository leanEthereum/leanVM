module

public import ProverAsm.Layout.TableFill.Keccak.Loops

/-!
# `KeccakTable::fill`: the padding block's turns 68 to 84

`pOk` for turns `68` to `84` (`Keccak.Loops`), by the kernel. Split so that each check stays small.
-/

namespace ProverAsm.Layout.TableFill.Keccak

@[expose] public section

theorem pOk_4 : ∀ i < 17, pOk (68 + i) = true := by decide +kernel

end

end ProverAsm.Layout.TableFill.Keccak
