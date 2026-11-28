/-
  Rv64mc.Proof.Layout.FormSizeB

  A size measure for the heap the `Form` builders allocate (`MainSpecB`'s budgets for `clone`, `from_elem`,
  `spec_extend` and `concat` over `Form`s), read from memory as `FormReprT`'s predicates read a `Form`: a `Form`
  (`Vec<(Vec<usize>, E)>`) is a vector of 40-byte terms, each term's first 24 bytes a monomial `Vec<usize>`. Each
  allocation is charged its bytes and `alloc`'s rounding (`7`), so a clone's heap use is at most:

  * `monoBudget`: a monomial's clone, `8 len + 7` (`CloneB.cloneBudget 8`);
  * `formBudget`: a `Form`'s clone, its terms' block `40 len + 7` and each term's monomial;
  * `formsBudget`: `n` `Form`s from `q`, 24 bytes apart, as a `Vec<Form>`'s buffer holds them;
  * `cloneFormsBudget`: `<Vec<Form> as Clone>::clone` of `n = a2` `Form`s at `q = a1`, the result's block `24 n + 7`
    and each `Form`'s clone.

  The step lemmas (`termsBudget_succ`, `formsBudget_succ`) are what a clone loop's heap accounting takes one pass at
  a time.

  ## Main definitions

  * `monoBudget`, `termsBudget`, `formBudget`, `formsBudget`, `cloneFormsBudget`

  ## Main results

  * `termsBudget_succ`, `formsBudget_succ`
-/

import Rv64mc.Proof.Layout.FormReprT

namespace Rv64mc.Proof.Layout.FormSizeB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- A monomial's clone: its `8 len` bytes and `alloc`'s rounding. -/
def monoBudget (m : MachineState) (q : Word) : Nat := 8 * (vecLen m q).toNat + 7

/-- The monomials' clones of `n` terms from `q`, 40 bytes each. -/
def termsBudget (m : MachineState) (q : Word) (n : Nat) : Nat :=
  ((List.range n).map fun t => monoBudget m (q + BitVec.ofNat 64 (40 * t))).sum

/-- A `Form`'s clone: its terms' block and each term's monomial. -/
def formBudget (m : MachineState) (a : Word) : Nat :=
  40 * (vecLen m a).toNat + 7 + termsBudget m (vecPtr m a) (vecLen m a).toNat

/-- The clones of `n` `Form`s from `q`, 24 bytes each. -/
def formsBudget (m : MachineState) (q : Word) (n : Nat) : Nat :=
  ((List.range n).map fun i => formBudget m (q + BitVec.ofNat 64 (24 * i))).sum

/-- `<Vec<Form> as Clone>::clone`'s budget: the result's block of `n = a2` headers and each `Form`'s clone. -/
def cloneFormsBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  24 * (regs .x12).toNat + 7 + formsBudget m (regs .x11) (regs .x12).toNat

theorem termsBudget_succ (m : MachineState) (q : Word) (n : Nat) :
    termsBudget m q (n + 1) = termsBudget m q n + monoBudget m (q + BitVec.ofNat 64 (40 * n)) := by
  simp [termsBudget, List.range_succ]

theorem formsBudget_succ (m : MachineState) (q : Word) (n : Nat) :
    formsBudget m q (n + 1) = formsBudget m q n + formBudget m (q + BitVec.ofNat 64 (24 * n)) := by
  simp [formsBudget, List.range_succ]

end Rv64mc.Proof.Layout.FormSizeB
