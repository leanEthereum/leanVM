/-
  Rv64mcFaithful.ProofF.Bus.Shifted.Defs

  **The contract of `from_iter` with `verify_bus_balance`'s closure 5** (wave B1),
  `framework_fingerprints.iter().map(|&f| side_beta + f).collect::<Vec<E>>()`: the Model's
  `fs.map (beta + ·)` (`sideRust`'s shifted fingerprints). Its arguments: the result's `Vec` header (`a0`, 24 bytes
  on the caller's stack) and the iterator (`a1`, on the caller's stack): the slice's start and end, then `&beta`.
  The slice is empty (any pointer: the count side's `vec![]`) or inside a block in use or on the caller's stack;
  `beta` on the caller's stack or inside a block in use. It allocates the result's buffer (none when empty), so it
  halts only without `Room`; its `capacity_overflow` arm is unreachable under `Pre`.

  ## Main definitions

  * `shiftedP`, `ShiftedPre`, `ShiftedPost`, `ShiftedOut`, `ShiftedC`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Bus
import Rv64mc.CoreH.Contract

namespace Rv64mc.ProofF.Bus.Shifted

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- The slice's byte length, `end - start`. -/
def sliceBytes (regs : Reg → Word) (m : MachineState) : Nat :=
  (m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat

/-- **The peak and drift**: the result's buffer, none when the slice is empty. -/
def shiftedP (regs : Reg → Word) (m : MachineState) : Nat :=
  if sliceBytes regs m = 0 then 0 else alignSize (sliceBytes regs m)

/-- **The precondition**: nothing owned; the header's slot and the iterator 8-aligned on the caller's stack, apart;
the slice `fs` (`16 |fs|` bytes from its start, empty or `ReadAtH`); `beta` at `&beta` (`ReadAtH`). -/
def ShiftedPre (fs : List E) (beta : E) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  own = [] ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000 ∧
    (regs .x10).toNat % 8 = 0 ∧ (regs .x2).toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 24 ≤ 0xc0000000 ∧
    (regs .x11).toNat % 8 = 0 ∧
    ((regs .x10).toNat + 24 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 24 ≤ (regs .x10).toNat) ∧
    (m.getMem (regs .x11)).toNat + 16 * fs.length = (m.getMem (regs .x11 + 8#64)).toNat ∧
    (fs = [] ∨ ReadAtH live (regs .x2) (m.getMem (regs .x11)) (16 * fs.length)) ∧
    (∀ k (h : k < fs.length), EAtH m (m.getMem (regs .x11) + BitVec.ofNat 64 (16 * k)) (Model.limbs fs[k])) ∧
    ReadAtH live (regs .x2) (m.getMem (regs .x11 + 16#64)) 16 ∧
    EAtH m (m.getMem (regs .x11 + 16#64)) (Model.limbs beta)

/-- **The postcondition**: the `Vec<E>` `fs.map (beta + ·)` at `a0`, owning `bs`, new, the live set `bs ++ live`. -/
def ShiftedPost (fs : List E) (beta : E) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bs, live' = bs ++ live ∧ (∀ b ∈ bs, b ∉ live) ∧
    EVecAtH m' (regs .x10) ((fs.map (beta + ·)).map Model.limbs) bs

/-- **What it writes besides its stack and the heap's free bytes**: the header. -/
def ShiftedOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24

/-- **The total contract of `from_iter` with closure 5** (owner B1; `Bus.Shifted.total_image`). -/
def ShiftedC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fs beta, ContractTH env p i need (ShiftedPre fs beta) (ShiftedPost fs beta) ShiftedOut shiftedP shiftedP

end Rv64mc.ProofF.Bus.Shifted
