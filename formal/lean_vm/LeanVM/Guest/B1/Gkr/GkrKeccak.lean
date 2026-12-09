/-
  LeanVM.Guest.B1.Gkr.GkrKeccak

  `gkr_layer`'s specializations' and their loops' `KECCAK`s are exact.
-/

module

public import LeanVM.Guest.B1.KeccakExact.Gkr
import LeanVM.Guest.B1.Common.Find

/-!
# The bus GKR's layers

A layer of the bus GKR (`gkr_layer__L*`) squeezes once from the token of its slot, runs its rounds in a loop
(`gkr_layer__L*_loop0`, eight permutations an iteration, each absorbing a round's four words), then the last
level's rounds and a squeeze from the token the loop leaves in its round record. Every `KECCAK` is a Fiat-Shamir
permutation (`PermChainKeccak.lean`): `gkr_layer_keccakExact` and `gkr_layer_loop0_keccakExact` are
`ChainFn.keccakExactAt` on the families `gkrLayerFam` and `gkrLayerLoopFam`, whose chains the kernel checks against
the bodies.

The chains and their kernel checks are generated from the core IR (`KeccakExact/Gkr.lean`, by
`scripts/keccak-exact/gen.py`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **`gkr_layer`'s `KECCAK`s are exact**: on a node of a specialization whose path holds on a reader `rdm` of the
memory, whose chains' first tokens name `S k` and whose permutations write their carried sponges' cells and tokens. -/
theorem gkr_layer_keccakExact {rdm rd : Reader} {σ : Val} {q : ChainFn} (hq : q ∈ gkrLayerFam)
    {es : List Ev} {vs : List V} (hw : walk σ q.fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hext : ∀ a ∈ q.ext, a.Holds rdm σ) {S : ℕ → KeccakState} (hS : ChainsOut rd σ S q.cs) :
    KeccakExactAt coreProgram rd q.f σ :=
  ChainFn.keccakExactAt gkrLayerFam_find gkrLayerFam_ok hq hw hes hext hS

/-- **An iteration of `gkr_layer`'s loop is exact**: on a node whose path holds on a reader `rdm` of the memory, whose
round record's token names `S 0` and whose permutations write their carried sponges' cells and tokens. -/
theorem gkr_layer_loop0_keccakExact {rdm rd : Reader} {σ : Val} {q : ChainFn} (hq : q ∈ gkrLayerLoopFam)
    {es : List Ev} {vs : List V} (hw : walk σ q.fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hext : ∀ a ∈ q.ext, a.Holds rdm σ) {S : ℕ → KeccakState} (hS : ChainsOut rd σ S q.cs) :
    KeccakExactAt coreProgram rd q.f σ :=
  ChainFn.keccakExactAt gkrLayerLoopFam_find gkrLayerLoopFam_ok hq hw hes hext hS

end
end LeanVM.Guest.B1.Tables
