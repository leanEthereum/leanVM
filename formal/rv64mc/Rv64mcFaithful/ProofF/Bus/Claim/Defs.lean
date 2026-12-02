/-
  Rv64mcFaithful.ProofF.Bus.Claim.Defs

  **The contract of `verify_bus_balance`'s closure 0** (wave B1), `|column, point, value| ColumnClaim { column,
  point: point.to_vec(), value }`, the Model's `⟨column, point, value⟩` (`verifyBusBalanceRust`'s claims). Its
  arguments: the result's slot (`a0`, 48 bytes on the caller's stack), the column (`a1`), the point's pointer and
  length (`a2`, `a3`) and the value's limbs (`a4`, `a5`). It allocates the point's copy (none when empty), copies it
  with `memcpy` and writes the claim; it halts only where the allocation fails, so only without `Room` for the copy.

  The point is given as the Model's list `pt`, read from a block in use at entry (in `verify_bus_balance`, a prefix of
  the GKR point's `Vec<E>`), so the copy's fresh block is apart from it. The post is the Model's claim in memory,
  owning the copy's block (`ColumnClaimAtH`), which is new (`b ∉ live`), the live set `bs ++ live`.

  ## Main definitions

  * `claimP`, `SliceAt`, `PointAt`, `ClaimPre`, `ClaimPost`, `ClaimOut`, `ClaimC`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Bus
import Rv64mc.CoreH.Contract

namespace Rv64mc.ProofF.Bus.Claim

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- **The peak and drift**: the copy's aligned size, none for an empty point. -/
def claimP (regs : Reg → Word) (_m : MachineState) : Nat :=
  if (regs .x13).toNat = 0 then 0 else alignSize (16 * (regs .x13).toNat)

/-- **A slice of `n` `E`s from `ptr` holding `pt`**, inside a block in use (8-aligned), or empty (any pointer). -/
def SliceAt (live : List Hole) (pt : List E) (ptr : Word) (n : Nat) (m : MachineState) : Prop :=
  pt.length = n ∧
    (n = 0 ∨ ptr.toNat % 8 = 0 ∧ ∃ b ∈ live, b.addr ≤ ptr.toNat ∧ ptr.toNat + 16 * n ≤ b.addr + b.size) ∧
    ∀ k (h : k < pt.length), EAtH m (ptr + BitVec.ofNat 64 (16 * k)) (Model.limbs pt[k])

/-- **The point `pt`**: `a3` elements from `a2` (`SliceAt`). -/
def PointAt (live : List Hole) (pt : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  SliceAt live pt (regs .x12) (regs .x13).toNat m

/-- **The precondition**: nothing owned; the slot 8-aligned on the caller's stack; the point `pt` (`PointAt`); the
value `v` in `a4`, `a5`. -/
def ClaimPre (pt : List E) (v : E) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  own = [] ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 48 ≤ 0xc0000000 ∧
    (regs .x10).toNat % 8 = 0 ∧ PointAt live pt regs m ∧ Model.limbs v = (regs .x14, regs .x15)

/-- **The postcondition**: the Model's claim `⟨a1, pt, v⟩` in the slot, owning `bs`, new, the live set
`bs ++ live`. -/
def ClaimPost (pt : List E) (v : E) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bs, live' = bs ++ live ∧ (∀ b ∈ bs, b ∉ live) ∧
    ColumnClaimAtH m' (regs .x10) ⟨(regs .x11).toNat, pt, v⟩ bs

/-- **What it writes besides its stack and the heap's free bytes**: the slot. -/
def ClaimOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 48

/-- **The total contract of `verify_bus_balance::{closure#0}`** (owner B1; `Bus.Claim.total_image`). -/
def ClaimC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pt v, ContractTH env p i need (ClaimPre pt v) (ClaimPost pt v) ClaimOut claimP claimP

end Rv64mc.ProofF.Bus.Claim
