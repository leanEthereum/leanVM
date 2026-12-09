/-
  LeanVM.Guest.B1.Shift.ShiftKeccak

  `verify_shift`'s `KECCAK`s are exact.
-/

module

public import LeanVM.Guest.B1.KeccakExact.Shift
import LeanVM.Guest.B1.Common.Find

/-!
# The shift reduction's transcript

`verify_shift` squeezes seven times from its token parameter (`vshChains`), nothing waiting; its rounds permute in
`shift_round`, its callee. `verify_shift_keccakExact` is `keccakExactAt_chains` at that chain.

The chains and their kernel checks are generated from the core IR (`KeccakExact/Shift.lean`, by
`scripts/keccak-exact/gen.py`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **`verify_shift`'s `KECCAK`s are exact**: on a node whose path holds on a reader `rdm` of the memory, whose token
parameter names `S 0` and whose squeezes write their carried sponges' cells and tokens. -/
theorem verify_shift_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «verify_shift»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {S : ℕ → KeccakState} (hS : ChainsOut rd σ S vshChains) :
    KeccakExactAt coreProgram rd fn_idx% «verify_shift» σ :=
  keccakExactAt_chains (coreProgram_find?_at (j := idx% «verify_shift») rfl) hw hes vshChains_ok
    (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) hS

end
end LeanVM.Guest.B1
