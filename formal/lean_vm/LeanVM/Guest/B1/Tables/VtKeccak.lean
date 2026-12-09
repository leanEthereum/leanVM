/-
  LeanVM.Guest.B1.Tables.VtKeccak

  `verify_tables`' and `verify_tables_loop0`'s `KECCAK`s are exact.
-/

module

public import LeanVM.Guest.B1.KeccakExact.Vt
import LeanVM.Guest.B1.Common.Find

/-!
# The table sumcheck's transcript

`verify_tables_loop0_keccakExact`: an iteration of the table sumcheck (`verify_tables_loop0`) absorbs the round's
three words and permutes once (`vtLoop0Chains`), continuing the token it loads from its round record. Its node is
exact when that token names `S 0` and the permutation writes its carried sponge's cells and token.

`verify_tables_keccakExact`: `verify_tables` permutes in three chains (`vtChains`): two from its token parameter,
one from the token the tail round returns (its scalar and the grind's nonce), and the rest from the token it loads from
the last round record of the table sumcheck.

The chains and their kernel checks are generated from the core IR (`KeccakExact/Vt.lean`, by
`scripts/keccak-exact/gen.py`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **`verify_tables_loop0`'s `KECCAK` is exact**: on a node whose path holds on a reader `rdm` of the memory, whose
loaded token names `S 0` and whose permutation writes its carried sponge's cells and token. -/
theorem verify_tables_loop0_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «verify_tables_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {S : ℕ → KeccakState} (hS : ChainsOut rd σ S vtLoop0Chains) :
    KeccakExactAt coreProgram rd fn_idx% «verify_tables_loop0» σ :=
  keccakExactAt_chains (coreProgram_find?_at (j := idx% «verify_tables_loop0») rfl) hw hes vtLoop0Chains_ok
    (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) hS

/-- **`verify_tables`' `KECCAK`s are exact**: on a node whose path holds on a reader `rdm` of the memory, whose chains'
first tokens name `S 0`, `S 1`, `S 2` and whose permutations write their carried sponges' cells and tokens. -/
theorem verify_tables_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «verify_tables»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {S : ℕ → KeccakState} (hS : ChainsOut rd σ S vtChains) :
    KeccakExactAt coreProgram rd fn_idx% «verify_tables» σ :=
  keccakExactAt_chains (coreProgram_find?_at (j := idx% «verify_tables») rfl) hw hes vtChains_ok
    (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) hS

end
end LeanVM.Guest.B1.Tables
