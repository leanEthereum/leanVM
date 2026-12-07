/-
  Rv64mc.Proof.Hash.KeccakFT

  The total contract of `verifier::hash::keccak_f(state)` (`KeccakFSafeT`): from a state of `25` lanes at `a0`
  (`KeccakPreT`: 8-byte aligned, in the heap window up to the heap's end or in the stack window, apart from the
  stack below the stack pointer), it returns, writing at most the state (`Spec.Hash.KeccakF.Out`). It does not
  state the lanes it leaves. With the `π` loop's table index (`off_succ`) and exit test (`idx_last`).

  ## Main definitions

  * `KeccakPreT`, `KeccakFSafeT`

  ## Main results

  * `off_succ`, `idx_last`
-/

import Rv64mc.Spec.Hash.KeccakF
import Rv64mc.Tactic.SymT
import Rv64mc.Proof.Runtime.CopyT
import Rv64mc.Spec.Runtime.Mem
import Rv64mc.Proof.Runtime.Alloc

namespace Rv64mc.Proof.Hash.KeccakFT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash.KeccakF

/-- `keccak_f`'s total precondition: the state's `200` bytes 8-byte aligned, in the heap window up to the heap's end
    or the stack window, apart from the stack below the stack pointer. -/
def KeccakPreT (env : Env) (regs : Reg → Word) (_m : MachineState) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧
    ((0x10000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + stateBytes ≤ env.heapEnd.toNat) ∨
      (env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + stateBytes ≤ 0xc0000000)) ∧
    OffStack env (regs .x2) (regs .x10) stateBytes

/-- **The total contract of `keccak_f`**: it returns, writing at most the state. It does not say what it writes. -/
def KeccakFSafeT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (KeccakPreT env) (fun _ _ _ _ => True) Out

/-- A table index's step. -/
theorem off_succ (d : Word) (c j : Nat) :
    d + BitVec.ofNat 64 (c * j) + BitVec.ofNat 64 c = d + BitVec.ofNat 64 (c * (j + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

/-- The `π` loop's exit test: the next destination index past the table's `25` entries. -/
theorem idx_last {d : Word} {j : Nat} (hd : d.toNat + 200 < 2 ^ 64) (hj : j ≤ 24) :
    d + BitVec.ofNat 64 (8 * j) + 8#64 = d + 200#64 ↔ j = 24 := by
  rw [off_succ]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [toNat_add_ofNat (by omega), BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  · rintro rfl; rfl

end Rv64mc.Proof.Hash.KeccakFT
