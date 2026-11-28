/-
  Rv64mc.Spec.Merkle.MerkleAlloc

  `hash_leaf`'s and `MerklePath::root`'s contracts with their frames corrected for allocation (`HashLeaf.specA`,
  `Root.specA`). `DigestPostS` keeps every byte outside the digest and apart from the stack, `NEXT`'s own bytes
  and those from `NEXT` up included. `hash_leaf` collects the leaf's bytes into a `Vec<u8>` before it tail-calls
  `keccak_hash`: on a nonempty leaf (template steps 12 to 15: `a2 ≠ 0`) it calls `alloc` with `8 * a2` bytes, whose
  contract moves `NEXT` to the block's end (`Spec.Runtime.AllocPost`), then `reserve` and `memcpy` write the block.
  So `NEXT` at return is past `NEXT` at entry and the block's bytes changed: `HashLeaf.specS` is false of the
  binary on every nonempty leaf, and `Root.specS` with it (`root` calls `hash_leaf` on the path's leaf, step 13).
  `DigestPostA` leaves out exactly what `Env.MayWrite` allows a call to allocate: `NEXT`'s bytes and the bytes
  from `NEXT` at entry to `NEXT` at return. The corrected contracts are implied by the first ones.

  ## Main definitions

  * `DigestPostA`, `HashLeaf.specA`, `Root.specA`

  ## Main results

  * `DigestPostA.of_digestPostS`, `HashLeaf.specA_of_specS`, `Root.specA_of_specS`
-/

import Rv64mc.Spec.Merkle.MerkleStack

namespace Rv64mc.Spec.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Protocol.Compile Rv64mc.Spec.Hash Rv64mc.Spec.Runtime

/-- The digest `d` at `a`, every other byte apart from the stack below `top`, from `NEXT`'s bytes and from what
    the call allocated, as in `m`. -/
def DigestPostA (env : Env) (top : Word) (m : MachineState) (a : Word) (m' : MachineState) (d : List (BitVec 8)) :
    Prop :=
  BytesAt m' a d ∧ ∀ b, ¬ InRange a Layouts.Digest.byteSize b → OffStack env top b 1 → ¬ InRange env.nextAddr 8 b →
    ¬ ((env.next m).toNat ≤ b.toNat ∧ b.toNat < (env.next m').toNat) → m'.getByte b = m.getByte b

theorem DigestPostA.of_digestPostS {env : Env} {top a : Word} {m m' : MachineState} {d : List (BitVec 8)}
    (h : DigestPostS env top m a m' d) : DigestPostA env top m a m' d :=
  ⟨h.1, fun b hb ho _ _ => h.2 b hb ho⟩

variable {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}

namespace HashLeaf

/-- **The contract of `hash_leaf`, its frame apart from its stack and its allocation.** -/
def specA (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, Holds env p i need (Pre env ws)
    (fun regs m _ m' => DigestPostA env (regs .x2) m (regs .x10) m' (Model.hashLeafRust ws))
    fun regs _ => DigestOut (regs .x10)

theorem specA_of_specS (h : specS env p i need) : specA env p i need :=
  fun ws G n Q ret top rest regs m hpre hk =>
    h ws G n Q ret top rest regs m hpre fun r' m' ⟨ha, hf, hs, hq⟩ => hk r' m' ⟨ha, hf, hs, .of_digestPostS hq⟩

end HashLeaf

namespace Root

/-- **The contract of `MerklePath::root`, its frame apart from its stack and its allocation.** -/
def specA (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ o, Holds env p i need (Pre env o)
    (fun regs m _ m' => DigestPostA env (regs .x2) m (regs .x10) m' (Model.MerklePathRust.ofOpening o).root)
    fun regs _ => DigestOut (regs .x10)

theorem specA_of_specS (h : specS env p i need) : specA env p i need :=
  fun o G n Q ret top rest regs m hpre hk =>
    h o G n Q ret top rest regs m hpre fun r' m' ⟨ha, hf, hs, hq⟩ => hk r' m' ⟨ha, hf, hs, .of_digestPostS hq⟩

end Root

end Rv64mc.Spec.Merkle
