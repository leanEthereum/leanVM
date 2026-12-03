/-
  Rv64mcFaithful.ProofF.Bus.Framework.Defs

  **The contract of `verify_bus_balance`'s closure 2** (wave B2), the `framework` closure
  `|pc, memory_count, bytecode_count| vec![dot(&weights[..3], ..), dot(&weights[..5], ..), dot(&weights[..3], ..) +
  bytecode_share]`: the Model's `frameworkRust`. Its arguments: the result's `Vec<E>` header (`a0`, 24 bytes), the
  captures (`a1`: `&weights`, `&memory_index`, `&memory`, `&bytecode_index`, `&bytecode_share`, five words), and the
  limbs of `pc`, `memory_count`, `bytecode_count` (`a2` to `a7`). It allocates the result's 48 bytes first, then reads
  the captures; it panics (`slice_index_fail`) where `weights` has fewer than three, then fewer than five elements,
  exactly where `frameworkRust`'s `dot` of `weights.take 3` or `weights.take 5` fails (`FrameworkFail`); and
  (`panic_bounds_check`) where `memory` has fewer than two, where the Model's `getD` falls back, which `Pre` excludes
  (the caller's `memory` is `next_scalars(2)`'s). The `dot`s are F's `DotC`, their lengths equal. The stop is
  `ContractXTH`'s.

  **`Pre`.** Nothing owned. The slot 8-aligned on the caller's stack (written last). The captures 8-aligned on the
  caller's stack (`verify_bus_balance` passes `sp + 0x368`), and each `E` they point to and the `weights` and `memory`
  headers readable across the allocation (`ReadAtH`: the caller's stack, or inside a block in use); `weights` and
  `memory` `Vec<E>`s whose blocks are in use, 8-aligned.

  ## Main definitions

  * `cap`, `frameworkP`, `FrameworkPre`, `FrameworkFail`, `FrameworkPost`, `FrameworkOut`, `FrameworkC`
-/

import Rv64mcFaithful.ProofF.Bus.Pending
import Rv64mcFaithful.ProofF.Shared.Repr.Bus
import Rv64mc.Model.Bus

namespace Rv64mc.ProofF.Bus.Framework

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Bus.Pending
open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- The capture word `k` at `a1`. -/
def cap (regs : Reg → Word) (m : MachineState) (k : Nat) : Word := m.getMem (regs .x11 + BitVec.ofNat 64 (8 * k))

/-- **The peak and drift**: the result's three `E`s. -/
def frameworkP (_regs : Reg → Word) (_m : MachineState) : Nat := alignSize (3 * GenF.Layouts.E.byteSize)

/-- **A `Vec<E>` of `xs` at `a` owning `bs`, read by a callee at `sp`**: the header readable (`ReadAtH`), each block
in use and 8-aligned. -/
def EVecRd (live : List Hole) (sp a : Word) (xs : List E) (bs : List Hole) (m : MachineState) : Prop :=
  ReadAtH live sp a GenF.Layouts.Vec.byteSize ∧ EVecAtH m a (xs.map Model.limbs) bs ∧
    ∀ b ∈ bs, b ∈ live ∧ b.addr % 8 = 0

/-- **An `E` `x` at `a`, read by a callee at `sp`** (`ReadAtH`). -/
def ERd (live : List Hole) (sp a : Word) (x : E) (m : MachineState) : Prop :=
  ReadAtH live sp a GenF.Layouts.E.byteSize ∧ EAtH m a (Model.limbs x)

/-- **The precondition**: nothing owned; the slot and the captures 8-aligned on the caller's stack, apart;
`weights` and `memory` (`EVecRd`, `memory` of at least two elements); `memory_index`, `bytecode_index`,
`bytecode_share` (`ERd`); the three arguments' limbs. -/
def FrameworkPre (ws mem : List E) (bw bm : List Hole) (mi bi bs pc mc bcnt : E) (live own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  own = [] ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000 ∧
    (regs .x10).toNat % 8 = 0 ∧ (regs .x2).toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 40 ≤ 0xc0000000 ∧
    (regs .x11).toNat % 8 = 0 ∧
    ((regs .x10).toNat + 24 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 40 ≤ (regs .x10).toNat) ∧
    EVecRd live (regs .x2) (cap regs m 0) ws bw m ∧ ERd live (regs .x2) (cap regs m 1) mi m ∧
    EVecRd live (regs .x2) (cap regs m 2) mem bm m ∧ 2 ≤ mem.length ∧ ERd live (regs .x2) (cap regs m 3) bi m ∧
    ERd live (regs .x2) (cap regs m 4) bs m ∧
    (regs .x12, regs .x13) = Model.limbs pc ∧ (regs .x14, regs .x15) = Model.limbs mc ∧
    (regs .x16, regs .x17) = Model.limbs bcnt

/-- **The Model's failure**: `frameworkRust` fails (`weights` shorter than five, where `weights[..3]` or
`weights[..5]` panics). -/
def FrameworkFail (ws mem : List E) (mi bi bs pc mc bcnt : E) (_live _own : List Hole) (_τ : Nat)
    (_regs : Reg → Word) (_m : MachineState) : Prop :=
  Model.frameworkRust ws mem mi bi bs pc mc bcnt = none

/-- **The postcondition**: the Model succeeds with `v`; the `Vec<E>` of `v` at `a0`, owning `b`, new, the live set
`b ++ live`. -/
def FrameworkPost (ws mem : List E) (mi bi bs pc mc bcnt : E) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ v, Model.frameworkRust ws mem mi bi bs pc mc bcnt = some v ∧ ∃ b, live' = b ++ live ∧ (∀ x ∈ b, x ∉ live) ∧
    EVecAtH m' (regs .x10) (v.map Model.limbs) b ∧
    m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 3

/-- **What it writes besides its stack and the heap's free bytes**: the header. -/
def FrameworkOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24

/-- **The exact-stop contract of `verify_bus_balance::{closure#2}`** (owner B2). -/
def FrameworkC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws mem bw bm mi bi bs pc mc bcnt, ContractXTH env p i need (FrameworkPre ws mem bw bm mi bi bs pc mc bcnt)
    (FrameworkPost ws mem mi bi bs pc mc bcnt) FrameworkOut frameworkP frameworkP
    (FrameworkFail ws mem mi bi bs pc mc bcnt)

end Rv64mc.ProofF.Bus.Framework
