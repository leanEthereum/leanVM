/-
  Rv64mcFaithful.ProofF.Hash.KeccakF.Defs

  **The contract of `verifier::hash::keccak_f(state: &mut [u64; 25])` at the faithful image** (`KeccakFC`), frozen by
  wave T1: from the state's `25` lanes `ws` at `a0`, 8-aligned, in the heap or the caller's stack (`DstOk`, as
  `MemcpyGH`'s destination), it leaves there `Model.keccakFRust ws` (the legacy `Spec/Hash/KeccakF.lean`'s `Post`,
  Env-free, reused), writes its stack and the state, and never stops. It reaches no allocator call.

  `keccak_f` reads three constant tables in the image's static data: the round constants (copied to its frame by
  `memcpy`), the `π` lane order and the `ρ` rotations. That they hold their values is an environment fact
  (`KeccakFData`), as the tag's two words are for `Bytecode::new` (`newContractT_image`'s `htag0`, `htag1`); the
  image theorem takes it as a hypothesis, never the contract.

  This belongs in `ProofF/Shared/Contracts/Hash.lean` once batch I's shared modules land.

  ## Main definitions

  * `stateW`, `KeccakFC`, `DataWords`, `KeccakFData`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Cut
import Rv64mc.Spec.Hash.KeccakF
import Rv64mc.GenF.Link.Verifier.Hash

namespace Rv64mc.ProofF.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.ProofF.BytecodeNew (DstOk)

namespace T
export _root_.Rv64mc.GenF.Verifier.Hash.KeccakF (link d_c192_f8e6964a_words d_c200_f4afdee4_words
  d_c100_179d68cc_words)
end T

/-- The state's `200` bytes from `a0`, as a write set. -/
def stateW (regs : Reg → Word) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 200

/-- **`keccak_f(state)`**: for every state `ws` of `25` lanes at `a0`, 8-aligned, in the heap or the caller's stack,
on return the lanes `Model.keccakFRust ws` are there; it writes its stack and the state's `200` bytes, and never
stops. -/
def KeccakFC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws : List Word, HoldsTH env p i need
    (fun regs m => ws.length = 25 ∧ (regs .x10).toNat % 8 = 0 ∧ DstOk env (regs .x2) (regs .x10) 200 ∧
      WordsAt m (regs .x10) ws)
    (Spec.Hash.KeccakF.Post ws)
    (fun regs _ a => StackW env (regs .x2) (stateW regs) a)

/-- The words `ws` from `a` in the static data: word `k` at `a + 8k` in `env.data`. -/
def DataWords (env : EnvH) (a : Word) (ws : List Word) : Prop :=
  ∀ k (h : k < ws.length), (a + BitVec.ofNat 64 (8 * k), ws[k]) ∈ env.data

/-- **`keccak_f`'s tables in the image's static data**: the round constants, the `π` lane order and the `ρ`
rotations at the addresses the image's link gives them, with the words the image holds there. An environment fact. -/
def KeccakFData (env : EnvH) : Prop :=
  DataWords env T.link.d_c192_f8e6964a.addr T.d_c192_f8e6964a_words ∧
    DataWords env T.link.d_c200_f4afdee4.addr T.d_c200_f4afdee4_words ∧
    DataWords env T.link.d_c100_179d68cc.addr T.d_c100_179d68cc_words

end Rv64mc.ProofF.Hash.KeccakF
