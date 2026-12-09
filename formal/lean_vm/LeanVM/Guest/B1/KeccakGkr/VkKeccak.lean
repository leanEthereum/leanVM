/-
  LeanVM.Guest.B1.KeccakGkr.VkKeccak

  `verify_keccak`'s and `verify_keccak_loop0`'s `KECCAK`s are exact.
-/

module

public import LeanVM.Guest.B1.KeccakExact.Vk
import LeanVM.Guest.B1.Common.Find

/-!
# The Keccak reduction's transcript

`verify_keccak` permutes in three chains (`vkChains`): the input value waiting, from its token parameter; a squeeze,
from the token the last `keccak_layer` returns; the slices, from the token the slot's `keccak_plain_rounds` returns.
Its loop `verify_keccak_loop0` permutes once an iteration, from the token of its round record. Each lemma is
`keccakExactAt_chains` at its chains.

The chains and their kernel checks are generated from the core IR (`KeccakExact/Vk.lean`, by
`scripts/keccak-exact/gen.py`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **`verify_keccak`'s `KECCAK`s are exact**: on a node whose path holds on a reader `rdm` of the memory, whose chains'
first tokens name `S k` and whose permutations write their carried sponges' cells and tokens. -/
theorem verify_keccak_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «verify_keccak»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {S : ℕ → KeccakState} (hS : ChainsOut rd σ S vkChains) :
    KeccakExactAt coreProgram rd fn_idx% «verify_keccak» σ :=
  keccakExactAt_chains (coreProgram_find?_at (j := idx% «verify_keccak») rfl) hw hes vkChains_ok
    (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) hS

/-- **`verify_keccak_loop0`'s `KECCAK` is exact**: on a node whose path holds on a reader `rdm` of the memory, whose
round record's token names `S 0` and whose permutation writes its carried sponge's cells and token. -/
theorem verify_keccak_loop0_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «verify_keccak_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {S : ℕ → KeccakState} (hS : ChainsOut rd σ S vkLoop0Chains) :
    KeccakExactAt coreProgram rd fn_idx% «verify_keccak_loop0» σ :=
  keccakExactAt_chains (coreProgram_find?_at (j := idx% «verify_keccak_loop0») rfl) hw hes vkLoop0Chains_ok
    (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) hS

end
end LeanVM.Guest.B1.VerifySub
