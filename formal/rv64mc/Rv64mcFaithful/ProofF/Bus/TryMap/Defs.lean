/-
  Rv64mcFaithful.ProofF.Bus.TryMap.Defs

  **The contract of `[usize; 2]::try_map` with `verify_bus_balance`'s closure 1** (wave B1),
  `[c0, c1].map(|column| claim(column, memory_low, memory[column]))`: the Model's `[0, 1].map fun column ↦
  ⟨column, memoryLow, memory.getD column 0⟩`, for any two columns. Its arguments: the result array (`a0`, 96 bytes
  on the caller's stack), the columns (`a1`, `a2`), and the closure's captures (`a3`, on the caller's stack):
  `memory_low`'s pointer and length at 8 and 16, `&memory` (a `Vec<E>` header on the caller's stack) at 24. It
  inlines closure 0 twice; each index is bounds-checked, so it panics where a column is past `memory`'s length
  (`TryMapFail`, the Model's `getD` falling back), after the first claim's allocation for the second column; and it
  halts where an allocation fails, so only without `Room`. The exact stop is `ContractXTH`'s.

  ## Main definitions

  * `tryMapP`, `CapturesAt`, `TryMapPre`, `TryMapPost`, `TryMapOut`, `TryMapFail`, `TryMapC`
-/

import Rv64mcFaithful.ProofF.Bus.Claim.Defs

namespace Rv64mc.ProofF.Bus.TryMap

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Claim (SliceAt)
open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- `memory_low`'s length, read from the captures. -/
def lowLen (regs : Reg → Word) (m : MachineState) : Nat := (m.getMem (regs .x13 + 16#64)).toNat

/-- **The peak and drift**: two copies of `memory_low`, none when it is empty. -/
def tryMapP (regs : Reg → Word) (m : MachineState) : Nat :=
  if lowLen regs m = 0 then 0 else 2 * alignSize (16 * lowLen regs m)

/-- **The captures at `a3`**: 8-aligned on the caller's stack, apart from the result; `memory_low` the slice `low`
(`SliceAt`); `&memory` 8-aligned on the caller's stack, apart from the result, a `Vec<E>` holding `mem` owning `bm`,
in use. -/
def CapturesAt (live : List Hole) (low mem : List E) (bm : List Hole) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  (regs .x2).toNat ≤ (regs .x13).toNat ∧ (regs .x13).toNat + 32 ≤ 0xc0000000 ∧ (regs .x13).toNat % 8 = 0 ∧
    ((regs .x10).toNat + 96 ≤ (regs .x13).toNat ∨ (regs .x13).toNat + 32 ≤ (regs .x10).toNat) ∧
    SliceAt live low (m.getMem (regs .x13 + 8#64)) (lowLen regs m) m ∧
    (regs .x2).toNat ≤ (m.getMem (regs .x13 + 24#64)).toNat ∧
    (m.getMem (regs .x13 + 24#64)).toNat + 24 ≤ 0xc0000000 ∧
    (m.getMem (regs .x13 + 24#64)).toNat % 8 = 0 ∧
    ((regs .x10).toNat + 96 ≤ (m.getMem (regs .x13 + 24#64)).toNat ∨
      (m.getMem (regs .x13 + 24#64)).toNat + 24 ≤ (regs .x10).toNat) ∧
    EVecAtH m (m.getMem (regs .x13 + 24#64)) (mem.map Model.limbs) bm ∧ ∀ b ∈ bm, b ∈ live

/-- **The precondition**: nothing owned; the result 8-aligned on the caller's stack; the captures (`CapturesAt`). -/
def TryMapPre (low mem : List E) (bm : List Hole) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 96 ≤ 0xc0000000 ∧
    (regs .x10).toNat % 8 = 0 ∧ CapturesAt live low mem bm regs m

/-- **The Model's failure**: a column past `memory`'s length, where `memory[column]` panics. -/
def TryMapFail (mem : List E) (_live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) : Prop :=
  ¬ ((regs .x11).toNat < mem.length ∧ (regs .x12).toNat < mem.length)

/-- **The postcondition**: both columns in range; the Model's two claims at `a0` and `a0 + 48`, owning `b0` and `b1`,
new, the live set `b1 ++ b0 ++ live`. -/
def TryMapPost (low mem : List E) (_bm : List Hole) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  (regs .x11).toNat < mem.length ∧ (regs .x12).toNat < mem.length ∧
    ∃ b0 b1, live' = b1 ++ b0 ++ live ∧ (∀ b ∈ b0 ++ b1, b ∉ live) ∧
      ColumnClaimAtH m' (regs .x10) ⟨(regs .x11).toNat, low, mem.getD (regs .x11).toNat 0⟩ b0 ∧
      ColumnClaimAtH m' (regs .x10 + 48#64) ⟨(regs .x12).toNat, low, mem.getD (regs .x12).toNat 0⟩ b1

/-- **What it writes besides its stack and the heap's free bytes**: the result array. -/
def TryMapOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 96

/-- **The exact-stop contract of `try_map` with closure 1** (owner B1; `Bus.TryMap.total_image`). -/
def TryMapC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ low mem bm, ContractXTH env p i need (TryMapPre low mem bm) (TryMapPost low mem bm) TryMapOut tryMapP tryMapP
    (TryMapFail mem)

end Rv64mc.ProofF.Bus.TryMap
