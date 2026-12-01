/-
  Zkvm.PcsBridge.ReadOod

  The verifier's out-of-domain sample of the stack's root is the polynomial IOP compiler's.
-/

module

public import Pcs.Statement.Whir
public import Snark.Statement.Compiler.Iop

/-!
# The root's out-of-domain sample

`readOod_eq_oodSample`: the verifier's `readOod` (pcs) is the compiler's `oodSample` (snark) at WHIR's out-of-domain grind, so leanVM's verifier is the compiled IOP of stacked WHIR (`Zkvm/EndToEnd/Sound/Assemble.lean`, `Zkvm/EndToEnd/Instance.lean`). It is stated here because neither pcs nor snark sees the other.
-/

namespace LeanVM.Protocol.Pcs

open LeanVM.Parameters Pcs.Parameters LeanVM.Protocol.Verifier Pcs.Verifier

@[expose] public section

/-- The verifier's OOD sample is the compiler's at the WHIR grind. -/
theorem readOod_eq_oodSample (μ : ℕ) : readOod μ = Snark.oodSample Whir.oodGrindingBits μ := rfl

end
end LeanVM.Protocol.Pcs
