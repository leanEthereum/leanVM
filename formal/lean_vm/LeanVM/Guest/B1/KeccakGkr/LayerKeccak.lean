/-
  LeanVM.Guest.B1.KeccakGkr.LayerKeccak

  `keccak_plain_rounds`', `keccak_layer`'s and its loops' `KECCAK`s are exact.
-/

module

public import LeanVM.Guest.B1.KeccakExact.Layer
import LeanVM.Guest.B1.Common.Find

/-!
# The Keccak GKR's layers

`keccak_plain_rounds__L*` runs its rounds from its token parameter; a layer (`keccak_layer__L*`) runs its first
rounds from its token parameter, its pack rounds in two loops (`keccak_layer__L*_loop0`, eight rounds an
iteration, then `keccak_layer__L*_loop1`, one), each continuing the token of its round record, and its last rounds
from the token the loops leave. Every `KECCAK` is a Fiat-Shamir permutation (`PermChainKeccak.lean`); each lemma is
`ChainFn.keccakExactAt` on its family.

The chains and their kernel checks are generated from the core IR (`KeccakExact/Layer.lean`, by
`scripts/keccak-exact/gen.py`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **`keccak_plain_rounds`' `KECCAK`s are exact**: on a node of a specialization whose path holds on a reader `rdm` of
the memory, whose token parameter names `S 0` and whose permutations write their carried sponges' cells and tokens. -/
theorem keccak_plain_rounds_keccakExact {rdm rd : Reader} {σ : Val} {q : ChainFn} (hq : q ∈ plainFam)
    {es : List Ev} {vs : List V} (hw : walk σ q.fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hext : ∀ a ∈ q.ext, a.Holds rdm σ) {S : ℕ → KeccakState} (hS : ChainsOut rd σ S q.cs) :
    KeccakExactAt coreProgram rd q.f σ :=
  ChainFn.keccakExactAt plainFam_find plainFam_ok hq hw hes hext hS

/-- **`keccak_layer`'s `KECCAK`s are exact**: on a node of a specialization whose path holds on a reader `rdm` of the
memory, the caller's waiting tag cell holding `DS_OBSERVE` (`ext`), whose chains' first tokens name `S k` and whose
permutations write their carried sponges' cells and tokens. -/
theorem keccak_layer_keccakExact {rdm rd : Reader} {σ : Val} {q : ChainFn} (hq : q ∈ layerFam)
    {es : List Ev} {vs : List V} (hw : walk σ q.fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hext : ∀ a ∈ q.ext, a.Holds rdm σ) {S : ℕ → KeccakState} (hS : ChainsOut rd σ S q.cs) :
    KeccakExactAt coreProgram rd q.f σ :=
  ChainFn.keccakExactAt layerFam_find layerFam_ok hq hw hes hext hS

/-- **An iteration of `keccak_layer`'s eight-round loop is exact**: on a node whose path holds on a reader `rdm` of the
memory, whose round record's token names `S 0` and whose permutations write their carried sponges' cells and tokens. -/
theorem keccak_layer_loop0_keccakExact {rdm rd : Reader} {σ : Val} {q : ChainFn} (hq : q ∈ layerLoop0Fam)
    {es : List Ev} {vs : List V} (hw : walk σ q.fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hext : ∀ a ∈ q.ext, a.Holds rdm σ) {S : ℕ → KeccakState} (hS : ChainsOut rd σ S q.cs) :
    KeccakExactAt coreProgram rd q.f σ :=
  ChainFn.keccakExactAt layerLoop0Fam_find layerLoop0Fam_ok hq hw hes hext hS

/-- **An iteration of `keccak_layer`'s one-round loop is exact**: on a node whose path holds on a reader `rdm` of the
memory, whose round record's token names `S 0` and whose permutation writes its carried sponge's cells and token. -/
theorem keccak_layer_loop1_keccakExact {rdm rd : Reader} {σ : Val} {q : ChainFn} (hq : q ∈ layerLoop1Fam)
    {es : List Ev} {vs : List V} (hw : walk σ q.fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hext : ∀ a ∈ q.ext, a.Holds rdm σ) {S : ℕ → KeccakState} (hS : ChainsOut rd σ S q.cs) :
    KeccakExactAt coreProgram rd q.f σ :=
  ChainFn.keccakExactAt layerLoop1Fam_find layerLoop1Fam_ok hq hw hes hext hS

end
end LeanVM.Guest.B1.VerifySub
