/-
  Rv64mc.Spec.Hash.DigestEmpty

  `keccak_hash`'s corrected contract with the data's placement asked only of nonempty data (`KeccakHash.specE`).
  `KeccakHash.Pre` asks `Owned` of the data even when it is empty: its pointer at or below `NEXT` or in a caller's
  frame. `hash_leaf` hashes an empty leaf as an empty `Vec<u8>`, whose dangling pointer is `1` (template steps 12 and
  22), so at its tail call `Owned` holds only when `NEXT` is not `0`, which nothing in `hash_leaf`'s contract gives.
  `keccak_hash` reads no byte of empty data, so `PreE` asks `Owned` only of nonempty data. It implies `specS`.

  ## Main definitions

  * `KeccakHash.PreE`, `KeccakHash.specE`

  ## Main results

  * `KeccakHash.specS_of_specE`
-/

import Rv64mc.Spec.Hash.DigestStack

namespace Rv64mc.Spec.Hash

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

namespace KeccakHash

/-- `Pre`, the data `Owned` only when nonempty. -/
def PreE (env : Env) (bs : List (BitVec 8)) (regs : Reg → Word) (m : MachineState) : Prop :=
  DigestSlot env m (regs .x2) (regs .x10) ∧ SliceArgs BytesAt m (regs .x11) (regs .x12) bs ∧
    (bs = [] ∨ env.Owned m (regs .x2) (regs .x11) bs.length)

/-- **The contract of `keccak_hash`, its frame apart from its stack, empty data anywhere.** -/
def specE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ bs, Holds env p i need (PreE env bs) (PostS env bs) fun regs _ => DigestOut (regs .x10)

theorem specS_of_specE {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specE env p i need) :
    specS env p i need :=
  fun bs G n Q ret top rest regs m ⟨he, hs, hst, hn, hP, hal⟩ hk =>
    h bs G n Q ret top rest regs m ⟨he, hs, hst, hn, ⟨hP.1, hP.2.1, Or.inr hP.2.2⟩, hal⟩ hk

end KeccakHash

end Rv64mc.Spec.Hash
