/-
  LeanVM.Guest.B1.Sumcheck.BatchKeccak

  `batch_sumcheck__L23`'s `KECCAK`s are exact.
-/

module

public import LeanVM.Guest.B1.KeccakExact.Batch
import LeanVM.Guest.B1.Common.Find

/-!
# The batched sumcheck's transcript

`batch_sumcheck__L23` runs 23 rounds from its token parameter, each absorbing its two words and permuting once
(`bsL23Chains`): `batch_sumcheck_keccakExact` is `keccakExactAt_chains` at that chain.

The chains and their kernel checks are generated from the core IR (`KeccakExact/Batch.lean`, by
`scripts/keccak-exact/gen.py`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **`batch_sumcheck__L23`'s `KECCAK`s are exact**: on a node whose path holds on a reader `rdm` of the memory, whose
token parameter names `S 0` and whose permutations write their carried sponges' cells and tokens. -/
theorem batch_sumcheck_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «batch_sumcheck__L23»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {S : ℕ → KeccakState} (hS : ChainsOut rd σ S bsL23Chains) :
    KeccakExactAt coreProgram rd fn_idx% «batch_sumcheck__L23» σ :=
  keccakExactAt_chains (coreProgram_find?_at (j := idx% «batch_sumcheck__L23») rfl) hw hes bsL23Chains_ok
    (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) hS

end
end LeanVM.Guest.B1
