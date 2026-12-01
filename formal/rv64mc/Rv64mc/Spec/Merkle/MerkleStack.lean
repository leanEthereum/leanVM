/-
  Rv64mc.Spec.Merkle.MerkleStack

  `merkle.rs`'s contracts with their frames corrected as `keccak_hash`'s is (`Spec/Hash/DigestStack.lean`): each of
  `hash_pair`, `hash_leaf` and `MerklePath::root` has a frame and calls `keccak_hash`, so it writes below its entry's
  stack pointer, and `DigestPost` (every byte outside the digest kept) is false of it as of `keccak_hash`
  (`Table/DigestScratch.lean`). `DigestPostS` keeps the bytes apart from that stack. Preconditions unchanged; each
  contract as it was implies the corrected one.

  ## Main definitions

  * `HashPair.specS`, `HashLeaf.specS`, `Root.specS`

  ## Main results

  * `HashPair.specS_of_spec`, `HashLeaf.specS_of_spec`, `Root.specS_of_spec`
-/

import Rv64mc.Spec.Merkle.Merkle
import Rv64mc.Spec.Hash.DigestStack

namespace Rv64mc.Spec.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Protocol.Compile Rv64mc.Spec.Hash

variable {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}

namespace HashPair

/-- **The contract of `hash_pair`, its frame apart from its stack.** -/
def specS (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ l r, Holds env p i need (Pre env l r)
    (fun regs m _ m' => DigestPostS env (regs .x2) m (regs .x10) m' (Model.hashPairRust l r))
    fun regs _ => DigestOut (regs .x10)

theorem specS_of_spec (h : spec env p i need) : specS env p i need :=
  fun l r G n Q ret top rest regs m hpre hk =>
    h l r G n Q ret top rest regs m hpre fun r' m' ⟨ha, hf, hs, hq⟩ => hk r' m' ⟨ha, hf, hs, .of_digestPost hq⟩

end HashPair

namespace HashLeaf

/-- **The contract of `hash_leaf`, its frame apart from its stack.** -/
def specS (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, Holds env p i need (Pre env ws)
    (fun regs m _ m' => DigestPostS env (regs .x2) m (regs .x10) m' (Model.hashLeafRust ws))
    fun regs _ => DigestOut (regs .x10)

theorem specS_of_spec (h : spec env p i need) : specS env p i need :=
  fun ws G n Q ret top rest regs m hpre hk =>
    h ws G n Q ret top rest regs m hpre fun r' m' ⟨ha, hf, hs, hq⟩ => hk r' m' ⟨ha, hf, hs, .of_digestPost hq⟩

end HashLeaf

namespace Root

/-- **The contract of `MerklePath::root`, its frame apart from its stack.** -/
def specS (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ o, Holds env p i need (Pre env o)
    (fun regs m _ m' => DigestPostS env (regs .x2) m (regs .x10) m' (Model.MerklePathRust.ofOpening o).root)
    fun regs _ => DigestOut (regs .x10)

theorem specS_of_spec (h : spec env p i need) : specS env p i need :=
  fun o G n Q ret top rest regs m hpre hk =>
    h o G n Q ret top rest regs m hpre fun r' m' ⟨ha, hf, hs, hq⟩ => hk r' m' ⟨ha, hf, hs, .of_digestPost hq⟩

end Root

end Rv64mc.Spec.Merkle
