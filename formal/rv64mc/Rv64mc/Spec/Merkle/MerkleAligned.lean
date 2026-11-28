/-
  Rv64mc.Spec.Merkle.MerkleAligned

  `hash_leaf`'s contract with its leaf aligned (`HashLeaf.specAl`). `HashLeaf.Pre` reads the leaf's words by
  `WordsAt` at `a1 + 8 k` and asks no alignment of `a1`. The machine's memory is a map from every address to a
  doubleword, and a byte is read from its aligned doubleword (`MachineState.getByte`), so at an unaligned `a1` the
  words `WordsAt` names are not the bytes there. `hash_leaf` copies the leaf's bytes (`memcpy`, template step 37)
  and hashes those, so on a nonempty unaligned leaf its digest is not determined by the words `Pre` names, and
  `HashLeaf.specA` cannot hold for every such leaf (as `ring_weight`'s first contract, track P3b). `PreAl` adds the
  alignment of a nonempty leaf. `MerklePath::root` hashes its path's leaf with `hash_leaf` (template step 13), and
  `PathAt` asks no alignment of the leaf's buffer either, so `Root.PreAl` adds it. Each is implied by its `specA`.

  ## Main definitions

  * `HashLeaf.PreAl`, `HashLeaf.specAl`, `Root.PreAl`, `Root.specAl`

  ## Main results

  * `HashLeaf.specAl_of_specA`, `Root.specAl_of_specA`
-/

import Rv64mc.Spec.Merkle.MerkleAlloc

namespace Rv64mc.Spec.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Protocol.Compile Rv64mc.Spec.Hash Rv64mc.Spec.Runtime

variable {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}

namespace HashLeaf

/-- `Pre`, a nonempty leaf aligned. -/
def PreAl (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  Pre env ws regs m ∧ (ws = [] ∨ (regs .x11).toNat % 8 = 0)

/-- **The contract of `hash_leaf`, its leaf aligned**, its frame apart from its stack and its allocation. -/
def specAl (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, Holds env p i need (PreAl env ws)
    (fun regs m _ m' => DigestPostA env (regs .x2) m (regs .x10) m' (Model.hashLeafRust ws))
    fun regs _ => DigestOut (regs .x10)

theorem specAl_of_specA (h : specA env p i need) : specAl env p i need :=
  fun ws G n Q ret top rest regs m ⟨he, hs, hst, hn, hP, hal⟩ hk =>
    h ws G n Q ret top rest regs m ⟨he, hs, hst, hn, hP.1, hal⟩ hk

end HashLeaf

namespace Root

/-- `Pre`, the buffer of a nonempty leaf aligned. -/
def PreAl (env : Env) (o : Opening) (regs : Reg → Word) (m : MachineState) : Prop :=
  Pre env o regs m ∧ ((Model.MerklePathRust.ofOpening o).leaf = [] ∨
    (vecPtr m (regs .x11 + BitVec.ofNat 64 Layouts.MerklePath.leaf)).toNat % 8 = 0)

/-- **The contract of `MerklePath::root`, its leaf aligned**, its frame apart from its stack and its allocation. -/
def specAl (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ o, Holds env p i need (PreAl env o)
    (fun regs m _ m' => DigestPostA env (regs .x2) m (regs .x10) m' (Model.MerklePathRust.ofOpening o).root)
    fun regs _ => DigestOut (regs .x10)

theorem specAl_of_specA (h : specA env p i need) : specAl env p i need :=
  fun o G n Q ret top rest regs m ⟨he, hs, hst, hn, hP, hal⟩ hk =>
    h o G n Q ret top rest regs m ⟨he, hs, hst, hn, hP.1, hal⟩ hk

end Root

end Rv64mc.Spec.Merkle
