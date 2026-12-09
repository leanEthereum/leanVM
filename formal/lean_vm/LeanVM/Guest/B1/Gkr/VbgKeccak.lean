/-
  LeanVM.Guest.B1.Gkr.VbgKeccak

  `verify_bus_gkr`'s `KECCAK`s are exact.
-/

module

public import LeanVM.Guest.B1.KeccakExact.Vbg
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_bus_gkr»

/-!
# The bus GKR's transcript

`verify_bus_gkr` permutes once from its token parameter (`vbgChains`), then branches on the depth's parity
(its top-level branch, `vbg_ite`): the `then` arm (`vbgThenChains`) and the `else` arm (`vbgElseChains`) each continue
the root's token. The arms' permutations are the node's other atoms, each exact when the path runs its arm
(`arm_keccakExact`): the arm's chains are asked of the states only under the arm's condition.

The chains and their kernel checks are generated from the core IR (`KeccakExact/Vbg.lean`, by
`scripts/keccak-exact/gen.py`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **`verify_bus_gkr`'s `KECCAK`s are exact**: on a node whose path holds on a reader `rdm` of the memory, whose
root permutation's token names `S 0` and writes its sponge's, and whose branch's arm on the depth's parity
(its condition zero: the four-way first layer) writes its sponges' from the states `ST k` or `SE k` its chains' first
tokens name. -/
theorem verify_bus_gkr_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «verify_bus_gkr»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {S ST SE : ℕ → KeccakState} (hS : ChainsOut rd σ S vbgChains)
    (hT : σ (.n (val% «verify_bus_gkr» "s28#1")) = 0 → ChainsOut rd σ ST vbgThenChains)
    (hE : σ (.n (val% «verify_bus_gkr» "s28#1")) ≠ 0 → ChainsOut rd σ SE vbgElseChains) :
    KeccakExactAt coreProgram rd fn_idx% «verify_bus_gkr» σ := by
  refine keccakExactAt_chains (coreProgram_find?_at (j := idx% «verify_bus_gkr») rfl) hw hes vbgChains_ok
    (fun _ h => absurd h List.not_mem_nil) (fun a ha hae => ?_) hS
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_append.mp hp with hp | hp
  · exact arm_keccakExact (c := .n (val% «verify_bus_gkr» "s28#1"))
      (Q := σ (.n (val% «verify_bus_gkr» "s28#1")) = 0) vbg_ite (fun hq => by simp [walk1, hq])
      (fun hq => by simp [walk1, hq]) vbgThenChains_ok hw hes (fun _ h => absurd h List.not_mem_nil) hT p hp hae
  · exact arm_keccakExact (c := .n (val% «verify_bus_gkr» "s28#1"))
      (Q := σ (.n (val% «verify_bus_gkr» "s28#1")) ≠ 0) vbg_ite (fun hq => by simp [walk1, not_not.mp hq])
      (fun hq => by simp [walk1, hq]) vbgElseChains_ok hw hes (fun _ h => absurd h List.not_mem_nil) hE p hp hae

end
end LeanVM.Guest.B1.Tables
