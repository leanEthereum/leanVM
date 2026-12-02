/-
  Rv64mcFaithful.ProofF.Layout.TableConstraints.Defs

  **The contract of `Table::constraints(&self, columns)`** (wave B1), the Model's `TableRust.constraints t columns`
  (`JUMP`'s two, `[flag + condition * inverse, condition * (flag + 1)]`, and none elsewhere). Its arguments: the
  result's `Vec<E>` header (`a0`, 24 bytes on the caller's stack), `self` (`a1`, its opcode word at
  `GenF.Layouts.Table.opcode`), the columns' pointer and length (`a2`, `a3`). For `JUMP` it reads three columns by
  index, each bounds-checked: it panics where the columns stop before index 13 (`ConstraintsFail`, where the Model's
  `getD` falls back); it allocates the result's 32 bytes, halting where that fails. The stop is `ContractXTH`'s.

  ## Main definitions

  * `constraintsP`, `ConstraintsPre`, `ConstraintsPost`, `ConstraintsOut`, `ConstraintsFail`, `ConstraintsC`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Bus
import Rv64mc.CoreH.Contract
import Rv64mc.Model.Layout

namespace Rv64mc.ProofF.Layout.TableConstraints

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Model

/-- **The peak and drift**: `JUMP`'s two `E`s, none elsewhere. -/
def constraintsP (t : TableRust) (_regs : Reg → Word) (_m : MachineState) : Nat :=
  if t.opcode = 4 then alignSize 32 else 0

/-- **The precondition**: nothing owned; the result's slot 8-aligned on the caller's stack; `self`'s opcode word
`t.opcode` (`ReadAtH`); the columns `cols`, `a3` of them from `a2`, empty or `ReadAtH`. -/
def ConstraintsPre (t : TableRust) (cols : List E) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000 ∧
    (regs .x10).toNat % 8 = 0 ∧
    ReadAtH live (regs .x2) (regs .x11 + BitVec.ofNat 64 GenF.Layouts.Table.opcode) 8 ∧ t.opcode < 2 ^ 64 ∧
    m.getMem (regs .x11 + BitVec.ofNat 64 GenF.Layouts.Table.opcode) = BitVec.ofNat 64 t.opcode ∧
    cols.length = (regs .x13).toNat ∧ (cols = [] ∨ ReadAtH live (regs .x2) (regs .x12) (16 * cols.length)) ∧
    ∀ k (h : k < cols.length), EAtH m (regs .x12 + BitVec.ofNat 64 (16 * k)) (Model.limbs cols[k])

/-- **The Model's failure**: `JUMP` with the columns stopping before index 13, where `columns[index]` panics. -/
def ConstraintsFail (t : TableRust) (cols : List E) (_live _own : List Hole) (_τ : Nat) (_regs : Reg → Word)
    (_m : MachineState) : Prop :=
  t.opcode = 4 ∧ cols.length ≤ 13

/-- **The postcondition**: no failure; the `Vec<E>` of `t.constraints cols` at `a0`, owning `bs`, new, the live set
`bs ++ live`. -/
def ConstraintsPost (t : TableRust) (cols : List E) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ¬ (t.opcode = 4 ∧ cols.length ≤ 13) ∧ ∃ bs, live' = bs ++ live ∧ (∀ b ∈ bs, b ∉ live) ∧
    EVecAtH m' (regs .x10) ((t.constraints cols).map Model.limbs) bs

/-- **What it writes besides its stack and the heap's free bytes**: the header. -/
def ConstraintsOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24

/-- **The exact-stop contract of `Table::constraints`** (owner B1; `Layout.TableConstraints.total_image`). -/
def ConstraintsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t cols, ContractXTH env p i need (ConstraintsPre t cols) (ConstraintsPost t cols) ConstraintsOut
    (constraintsP t) (constraintsP t) (ConstraintsFail t cols)

end Rv64mc.ProofF.Layout.TableConstraints
