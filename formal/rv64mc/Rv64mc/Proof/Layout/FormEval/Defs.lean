/-
  Rv64mc.Proof.Layout.FormEval.Defs

  **The contract of `Form::evaluate(&self, column)`**, the Model's `formEvaluateRust f column`: the sum of
  the terms' values, each its coefficient times its monomial's columns, the `E` product inlined (three carry-less
  products and the reduction per factor). Its arguments: `self` (`a0`, the `Form`'s `Vec` header), the column's
  pointer and length (`a1`, `a2`); the value's limbs in `a0`, `a1`. It reaches no allocator, so it is a plain
  `HoldsTH` writing its stack only; each `column[index]` is bounds-checked, so it panics exactly where a monomial's
  index is past the column (`FormFail`, where the Model's `getD` falls back): the contract's exact stop.

  **Representation.** A `Form` is `Shared/Repr/Layout.lean`'s `FormAtH`: its terms' `Vec<(Vec<usize>, E)>`
  (`Gen.Layouts.VecUsizeE`).

  ## Main definitions

  * `RdH`, `FormFail`, `FormEvalPre`, `FormEvalPost`, `FormEvalC`
-/

import Rv64mc.Proof.Shared.Repr.Bus
import Rv64mc.Proof.Shared.Repr.Layout
import Rv64mc.CoreH.Contract
import Rv64mc.Model.Layout

namespace Rv64mc.Proof.Layout.FormEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Proof.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Model

/-- **`n` bytes from `a` readable by a callee at `sp`**: 8-aligned, on the caller's stack or inside the heap. -/
def RdH (env : EnvH) (sp a : Word) (n : Nat) : Prop :=
  a.toNat % 8 = 0 ∧ ((sp.toNat ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000) ∨
    (env.alloc.bottom ≤ a.toNat ∧ a.toNat + n ≤ env.alloc.top))

/-- **The Model's failure**: a monomial's index past the column. -/
def FormFail (f : Form) (cols : List E) : Prop := ∃ t ∈ f.terms, ∃ i ∈ t.1, cols.length ≤ i

/-- **The precondition**: the `Form` `f` at `a0` owning `bs` (header `RdH`, every block inside the heap and
8-aligned, as every block in use is); the column `cols`, `a2` of them from `a1`, empty or `RdH`. -/
def FormEvalPre (env : EnvH) (f : Form) (cols : List E) (bs : List Hole) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  RdH env (regs .x2) (regs .x10) 24 ∧ FormAtH m (regs .x10) f bs ∧
    (∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0) ∧
    cols.length = (regs .x12).toNat ∧ (cols = [] ∨ RdH env (regs .x2) (regs .x11) (16 * cols.length)) ∧
    ∀ k (h : k < cols.length), EAtH m (regs .x11 + BitVec.ofNat 64 (16 * k)) (Model.limbs cols[k])

/-- **The postcondition**: no failure, and the Model's value's limbs in `a0`, `a1`. -/
def FormEvalPost (f : Form) (cols : List E) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word)
    (_m' : MachineState) : Prop :=
  ¬ FormFail f cols ∧ r' .x10 = (Model.limbs (formEvaluateRust f cols)).1 ∧
    r' .x11 = (Model.limbs (formEvaluateRust f cols)).2

/-- **The contract of `Form::evaluate`** (proved by `Layout.FormEval.total_image`): it writes its stack only and
stops (`a0 = 2`) exactly where the Model fails. -/
def FormEvalC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f cols bs, HoldsTH env p i need (FormEvalPre env f cols bs) (FormEvalPost f cols)
    (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) (fun _ _ r' _ => r' .x10 = 2 ∧ FormFail f cols)

end Rv64mc.Proof.Layout.FormEval
