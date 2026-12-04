/-
  Rv64mcFaithful.ProofF.Bus.ClaimsFrom.Defs

  **The contract of `<Vec<ColumnClaim> as From<[ColumnClaim; 2]>>::from`** (wave B1), the Model's two-claim list
  (`verifyBusBalanceRust`'s `claims` before the pushes). Its arguments: the result's `Vec` header (`a0`, 24 bytes on
  the caller's stack) and the array (`a1`, 96 bytes on the caller's stack), whose claims own their points' buffers,
  in use. It allocates the `Vec`'s buffer (96 bytes), moves the array into it with `memcpy`, and writes the header;
  it halts only where the allocation fails, so only without `Room`.

  ## Main definitions

  * `ClaimsFromPre`, `ClaimsFromPost`, `ClaimsFromOut`, `ClaimsFromC`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Bus
import Rv64mc.CoreH.Contract

namespace Rv64mc.ProofF.Bus.ClaimsFrom

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- **The precondition**: nothing owned; the header's slot and the array 8-aligned on the caller's stack, apart; the
array's claims `c0`, `c1` owning `b0`, `b1`, in use. -/
def ClaimsFromPre (c0 c1 : ColumnClaim) (b0 b1 : List Hole) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000 ∧
    (regs .x10).toNat % 8 = 0 ∧ (regs .x2).toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 96 ≤ 0xc0000000 ∧
    (regs .x11).toNat % 8 = 0 ∧
    ((regs .x10).toNat + 24 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 96 ≤ (regs .x10).toNat) ∧
    ColumnClaimAtH m (regs .x11) c0 b0 ∧ ColumnClaimAtH m (regs .x11 + 48#64) c1 b1 ∧ ∀ b ∈ b0 ++ b1, b ∈ live

/-- **The postcondition**: the `Vec` `[c0, c1]` at `a0`, owning its new buffer `bf` and the claims' blocks, the live
set `bf :: live`, its capacity `2` (what the caller's pushes grow from). -/
def ClaimsFromPost (c0 c1 : ColumnClaim) (b0 b1 : List Hole) (live _own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bf : Hole, live' = bf :: live ∧ bf ∉ live ∧
    m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 2#64 ∧
    ColumnClaimsAtH m' (regs .x10) [c0, c1] (bf :: (b0 ++ b1))

/-- **What it writes besides its stack and the heap's free bytes**: the header. -/
def ClaimsFromOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24

/-- **The total contract of `Vec<ColumnClaim>::from([_; 2])`** (owner B1; `Bus.ClaimsFrom.total_image`): peak and
drift the buffer's 96 bytes. -/
def ClaimsFromC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ c0 c1 b0 b1, ContractTH env p i need (ClaimsFromPre c0 c1 b0 b1) (ClaimsFromPost c0 c1 b0 b1) ClaimsFromOut
    (fun _ _ => alignSize 96) (fun _ _ => alignSize 96)

end Rv64mc.ProofF.Bus.ClaimsFrom
