/-
  Rv64mc.Spec.Hash.DigestStack

  `keccak_hash`'s contract with its frame corrected (`KeccakHash.specS`): `DigestPost` keeps every byte outside the
  digest, the function's own stack included, which is false of the image (`Table/DigestScratch.lean`: it saves `ra`
  below its entry's stack pointer and leaves it there). `DigestPostS` keeps only the bytes apart from that stack
  (`OffStack`), as `CopyPost` does for `memcpy`. The precondition is unchanged: `DigestSlot` and the data's `Owned`
  already put both apart from the callee's stack. The contract as it was implies the corrected one
  (`KeccakHash.specS_of_spec`).

  ## Main definitions

  * `DigestPostS`, `KeccakHash.PostS`, `KeccakHash.specS`

  ## Main results

  * `DigestPostS.of_digestPost`, `KeccakHash.specS_of_spec`
-/

import Rv64mc.Spec.Hash.Keccak

namespace Rv64mc.Spec.Hash

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

/-- The digest `d` at `a`, every other byte apart from the stack below `top` as in `m`. -/
def DigestPostS (env : Env) (top : Word) (m : MachineState) (a : Word) (m' : MachineState) (d : List (BitVec 8)) :
    Prop :=
  BytesAt m' a d ∧ ∀ b, ¬ InRange a Layouts.Digest.byteSize b → OffStack env top b 1 → m'.getByte b = m.getByte b

theorem DigestPostS.of_digestPost {env : Env} {top a : Word} {m m' : MachineState} {d : List (BitVec 8)}
    (h : DigestPost m a m' d) : DigestPostS env top m a m' d :=
  ⟨h.1, fun b hb _ => h.2 b hb⟩

namespace KeccakHash

def PostS (env : Env) (bs : List (BitVec 8)) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  DigestPostS env (regs .x2) m (regs .x10) m' (Model.keccakHashRust bs)

/-- **The contract of `keccak_hash`, its frame apart from its stack**, function `i` of `p` with `need` bytes of
    stack, for every byte string. -/
def specS (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ bs, Holds env p i need (Pre env bs) (PostS env bs) fun regs _ => DigestOut (regs .x10)

theorem specS_of_spec {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : spec env p i need) :
    specS env p i need :=
  fun bs G n Q ret top rest regs m hpre hk =>
    h bs G n Q ret top rest regs m hpre fun r' m' ⟨ha, hf, hs, hq⟩ => hk r' m' ⟨ha, hf, hs, .of_digestPost hq⟩

end KeccakHash

end Rv64mc.Spec.Hash
