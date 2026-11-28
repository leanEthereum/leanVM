/-
  Rv64mc.Spec.Transcript.MerkleAl

  `Transcript::merkle`'s contract with its paths' leaves aligned (`specAl`). `Merkle.specR` reaches the paths through
  `TranscriptAt` and `PathAt`, which read a leaf's words by `WordsAt` and ask no alignment of its buffer, while
  `merkle` hashes each leaf (through `MerklePath::root`, template step 86, and `hash_leaf`) from its bytes, which the
  machine reads from their aligned doublewords. In checked mode the result depends on the roots, so at an unaligned
  nonempty leaf `Post` (fixed by the words `WordsAt` names) is not determined by the bytes the code hashes, and
  `specR` cannot hold for every such leaf (the argument of `Spec.Merkle.MerkleAligned` for `hash_leaf` and
  `MerklePath::root`). `PreAl` adds the leaves' alignment as `Spec.Transcript.LeafAligned` states it once, of the
  transcript's proof (`TranscriptAl`). It is implied by `specR`.

  ## Main definitions

  * `PreAl`, `specAl`

  ## Main results

  * `specAl_of_specR`
-/

import Rv64mc.Spec.Transcript.MerkleR
import Rv64mc.Spec.Transcript.LeafAligned

namespace Rv64mc.Spec.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- `PreR`, the leaves of the transcript's proof aligned. -/
def PreAl (env : Env) (t : Model.TState) (root : List (BitVec 8)) (qs : List Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreR env t root qs regs m ∧ TranscriptAl m (regs .x11) t

/-- **`Transcript::merkle`'s contract, the root apart from the transcript and the leaves aligned.** -/
def specAl (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t root qs, Holds env p i need (PreAl env t root qs) (Post env t root qs) Out

theorem specAl_of_specR {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specR env p i need) :
    specAl env p i need :=
  fun t root qs G n Q ret top rest regs m ⟨he, hs, hst, hn, hP, hal⟩ hk =>
    h t root qs G n Q ret top rest regs m ⟨he, hs, hst, hn, hP.1, hal⟩ hk

end Rv64mc.Spec.Transcript.Merkle
